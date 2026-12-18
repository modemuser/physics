"""The atom on the net (run 1933, CRY-1569): part 2 of the electron shells (data.nist has the measured shells and
the full account; observer.atoms.targets the targets).

A light walker with the walk's own dispersion, cos(omega) = cos(m) cos(phi), bound to a fixed heavy site by -g K(r), K the
net's own Green function (-> 1/(pi r), CRY-1204). PUT IN: the attraction and its strength g (it stands for alpha), the
heavy site, the mass angle m. What the net gives: the shells' multiplicities and the ladder's shape.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Callable

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache, freeze
from physics.observer.matter.thermo import information
from physics.modem import kind as particles
from physics.observer import pipeline
from physics.modem import screen
from physics.observer.spacetime.net import box, green_table
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = (
    "law_born_rule",
    "law_coulomb_1_over_r",
    "law_electric_charges",
    "law_reduced_mass",
    "law_the_thread",
)





# ---------------------------------------------------------------------------------------------------- 2. the atom on the net

def watson_g0() -> float:
    """G0 = Gamma(1/4)^4/(4 pi^3), pi the half turn: the BCC net's Green function at the origin is G0/2 (Watson)."""
    return math.gamma(0.25) ** 4 / (4 * alphabet.half_turn() ** 3)


@alphabet.turn_cache(maxsize=None)
def kernel_table(L2: int = 128, fit: tuple[float, float] = (10.0, 30.0)) -> tuple[NDArray[np.float64], int]:  # number: the fit window of the far field, r from 10 to 30 sites
    """The infinite net's K(dx, dy, dz), 0 <= d < L2/2, on the BCC sublattice: the Green function of 2(1 - cx cy cz) on a
    periodic box of side L2, with the constant and r^2 term of the periodic images removed by a fit to 1/(pi r) on `fit`
    (run 1933 did the same on a box of 256); pi the half turn."""
    g, n = green_table(L2, fit)
    return freeze((g / alphabet.half_turn(), n))


def kernel_strength(m: float, a_B: float) -> float:
    """g = pi/(tan m a_B): the strength of the kernel potential -g K(r) whose ground state has the Bohr length a_B
    (links) for a walker of mass angle m (slow mass tan m; K -> 1/(pi r)); pi the half turn."""
    return alphabet.half_turn() / (math.tan(m) * a_B)


def bohr_length(m: float, g: float) -> float:
    """a_B = pi/(tan m g): kernel_strength read the other way, the Bohr length (links) of the strength g."""
    return alphabet.half_turn() / (math.tan(m) * g)


def electron_and_proton_charges() -> tuple[Any, Any]:
    """(Q_e, Q_p), exact: the electron's charge and the proton's (u + u + d), each root read through the pipeline
    (Machine -> BitStream -> Modem -> View): -1 and +1."""
    q_e = pipeline.pipeline_charge(tuple(-x for x in screen.five_chi()[0]))
    u_q = [r_rt for r_rt in pipeline.e8.ROOTS if dictionary.name(particles.particle(r_rt)) == "u"]
    d_q = [r_rt for r_rt in pipeline.e8.ROOTS if dictionary.name(particles.particle(r_rt)) == "d"]
    return q_e, pipeline.pipeline_charge(u_q[0]) + pipeline.pipeline_charge(u_q[1]) + pipeline.pipeline_charge(d_q[0])


def electric_bohr_length(m: float | None = None, g_em: float | None = None) -> float:
    """a_B = pi/(tan m g_em): the Bohr length (links) at which the kernel potential IS the electric potential.

    The relation (run 2796, CRY-NEW-580; found by a scan of the ledger, not derived): the electric potential is
    g_em Q_e Q_p K(r) with Q_e Q_p = -1 (electron_and_proton_charges), the kernel potential -g K(r) with
    g = pi/(tan m a_B) (kernel_strength); they are one potential when g = g_em, that is

        a_B x tan(mass_angle) x electric_coupling = pi   (the half turn; 4 x 1 x pi/4 at the defaults),

    so the settings a_B and electric_coupling (and g, the same number as electric_coupling) are one constraint at a
    given mass angle, not independent dials. What breaks it: a_B, electric_coupling or mass_angle changed alone (the
    kernel atom and the electric atom are then two different atoms: at mass_angle a sixth of the turn the length is
    4/sqrt3 links, not 4).
    Tested: tests/observer/atoms/test_atom.test_the_electric_potential_is_the_kernel_potential_at_the_bohr_length_of_its_coupling.
    m, g_em: the mass angle and the electric coupling, the ledger's unless given."""
    m_val = float(config.get("mass_angle")) if m is None else float(m)
    return bohr_length(m_val, float(config.get("electric_coupling")) if g_em is None else float(g_em))


def electric_bohr_length_exact(mass_part: Any = None, coupling_part: Any = None) -> Any:
    """electric_bohr_length as an exact number (sympy): the settings as parts of the turn, m = mass_part x turn and
    g_em = coupling_part x turn (the ledger's OfTurn parts unless given), a_B = (turn/2)/(tan m g_em), so
    a_B x tan m x coupling_part = 1/2: 4 at an eighth and an eighth, 4 sqrt3 and 4/sqrt3 at a mass angle of a twelfth
    and a sixth (CRY-NEW-580)."""
    import sympy as sp
    turn = alphabet.turn_exact()

    def part(name: str, given: Any) -> Any:
        if given is not None:
            return sp.Rational(given)
        value = config.setting(name).value                # an OfTurn, or its float once an override has been undone
        return sp.Rational(value.part) if hasattr(value, "part") else sp.nsimplify(float(value) / alphabet.turn(),
                                                                                  rational=True)

    part_m, part_g = part("mass_angle", mass_part), part("electric_coupling", coupling_part)
    return sp.nsimplify(alphabet.half_turn_exact() / (sp.tan(part_m * turn) * part_g * turn))


def _build_net_operator(
    L: int,
    m: float,
    potential: str,
    g_val: float,
    eps: float,
    constraint: str,
    Z: int,
    source_strength: float = 0.2,
) -> tuple[
    NDArray[np.intp],
    NDArray[np.intp],
    NDArray[np.intp],
    NDArray[np.intp],
    NDArray[np.intp],
    NDArray[np.intp],
    NDArray[np.float64],
    float,
    Callable[[NDArray[np.float64]], NDArray[np.float64]],
]:
    """Build BCC lattice coordinates, potential array, and Hamiltonian matvec."""
    kinf, n = kernel_table()
    places = box(L)
    xs, ys, zs, sx, sy, sz = places.xs, places.ys, places.zs, places.sx, places.sy, places.sz
    dx, dy, dz = np.abs(sx), np.abs(sy), np.abs(sz)
    r = np.sqrt(dx ** 2.0 + dy ** 2 + dz ** 2)
    inside = (dx < n) & (dy < n) & (dz < n)
    kv_arr: NDArray[np.float64] = 1.0 / (alphabet.half_turn() * np.maximum(r, 1.0))     # 1/(pi r), pi the half turn
    kv_arr[inside] = kinf[dx[inside], dy[inside], dz[inside]]
    if potential in ("kernel", "coulomb"):
        v_pot: NDArray[np.float64] = -float(Z) * g_val * kv_arr
        g_eff = abs(float(Z) * g_val)
    elif potential == "entropic":
        res = information.joint_phase_entropy(kv_arr, Z=Z, constraint=constraint, eps=eps)
        v_pot = np.asarray(res["V_eff"], dtype=np.float64)
        g_eff = float(res["leading_g_eff"])
    elif potential in ("gravity", "base_layer"):
        res = information.base_layer_potential(
            K_val=kv_arr,
            particle="electron",
            eps=eps,
            profile="harmonic_bcc",
            source_strength=float(Z) * source_strength,
        )
        v_pot = np.asarray(res["V_free"], dtype=np.float64)
        g_eff = 2.0 * float(res["H_bits"]) * eps * float(Z) * source_strength
    elif potential == "electric":
        q_e, q_p = electron_and_proton_charges()
        res = information.electric_potential(kv_arr, q1=q_e, q2=Z * q_p, g_em=g_val)
        v_pot = np.asarray(res["V_em"], dtype=np.float64)
        g_eff = abs(float(res["g_em"]) * float(res["product"]))
    else:
        raise ValueError(
            f"Unknown net_potential: {potential!r} (expected 'kernel', 'entropic', 'gravity', 'base_layer', 'electric', or 'coulomb')"
        )

    eq_arr = places.dispersion(m)

    def mv(p: NDArray[np.float64]) -> NDArray[np.float64]:
        return places.apply(eq_arr, p) + v_pot * p

    return xs, ys, zs, sx, sy, sz, v_pot, g_eff, mv


@disk_cache(maxsize=32)
def _solve_net_atom(
    L: int,
    m: float,
    k: int,
    potential: str,
    g_val: float,
    eps: float,
    constraint: str,
    Z: int,
    source_strength: float = 0.2,
) -> tuple[tuple[tuple[float, int], ...], float]:
    """Cached raw eigensolver on the L x L x L BCC net; returns (grouped_levels, g_eff)."""
    import scipy.sparse.linalg as spla
    _xs, _ys, _zs, _sx, _sy, _sz, v_pot, g_eff, mv = _build_net_operator(
        L, m, potential, g_val, eps, constraint, Z, source_strength
    )
    n_sites = len(v_pot)
    lin_op_cls: Any = getattr(spla, "LinearOperator")
    eigsh_fn: Any = getattr(spla, "eigsh")
    lin_op: Any = lin_op_cls((n_sites, n_sites), matvec=mv, dtype=np.float64)
    ev: NDArray[np.float64] = eigsh_fn(
        lin_op,
        k=k,
        which='SA',
        tol=1e-10,
        v0=np.random.default_rng(1).normal(size=n_sites),
        return_eigenvectors=False,
    )
    grouped: list[tuple[float, int]] = []
    for e_val in sorted(float(x) for x in ev):
        if grouped and abs(e_val - grouped[-1][0]) < 1e-7:
            grouped[-1] = (grouped[-1][0], grouped[-1][1] + 1)
        else:
            grouped.append((e_val, 1))
    return tuple(grouped), g_eff


_np_where: Any = getattr(np, "where")
_np_meshgrid: Any = getattr(np, "meshgrid")
_np_flatnonzero: Any = getattr(np, "flatnonzero")
_np_sort: Any = getattr(np, "sort")
_np_stack: Any = getattr(np, "stack")
_np_clip: Any = getattr(np, "clip")


def _orbits(L: int) -> tuple[NDArray[np.intp], NDArray[np.intp], NDArray[np.intp], NDArray[np.intp], NDArray[np.intp],
                             NDArray[np.float64]]:
    """The orbits of the cube's group O_h on the net's places about the origin, one place 0 <= x <= y <= z <= L/2 each:
    (rx, ry, rz) the orbits, `on_grid` the net's places on the half box (flat), `of_orbit` the orbit of each, and the
    sign flips' count w(x) w(y) w(z) of each, w(0) = w(L/2) = 1, w = 2 else."""
    half = L // 2
    x = np.arange(half + 1)
    w1 = _np_where((x == 0) | (x == half), 1.0, 2.0)
    shp = (half + 1,) * 3
    gx, gy, gz = _np_meshgrid(x, x, x, indexing="ij")
    net = (gx % 2 == gy % 2) & (gy % 2 == gz % 2)
    on_grid: NDArray[np.intp] = np.asarray(_np_flatnonzero(net.ravel()), dtype=np.intp)
    ax, ay, az = np.unravel_index(on_grid, shp)
    rx, ry, rz = np.nonzero(net & (gx <= gy) & (gy <= gz))
    orbit_at = np.full(shp, -1, dtype=np.intp)
    orbit_at[rx, ry, rz] = np.arange(rx.shape[0])
    srt = _np_sort(_np_stack([ax, ay, az]), axis=0)
    return rx, ry, rz, on_grid, orbit_at[srt[0], srt[1], srt[2]], w1[ax] * w1[ay] * w1[az]


def net_orbit_count(L: int) -> tuple[int, int]:
    """(the orbits of O_h on the net's places, the places they cover): sum over the orbits of
    |orbit| = w(x) w(y) w(z) s(x, y, z), s = 1, 3 or 6 distinct orders of the axes, is L^3/4, every place once"""
    rx, ry, rz, _g, _o, _w = _orbits(L)
    half = L // 2
    w = [_np_where((a == 0) | (a == half), 1, 2) for a in (rx, ry, rz)]
    orders = _np_where((rx == ry) & (ry == rz), 1, _np_where((rx == ry) | (ry == rz), 3, 6))
    return int(rx.shape[0]), int((w[0] * w[1] * w[2] * orders).sum())


@alphabet.turn_cache(maxsize=32)
def net_ground(L: int, a_B: float, m: float) -> float:
    """The 1s of net_atom (kernel potential, Z = 1) as E_1s/E1c, solved once per orbit of the cube's group (run 2587).

    The walk's dispersion and -g K(r) about the heavy place are both invariant under O_h, the cube's 48 symmetries: the
    eight sign flips of (x, y, z) and the six orders of the axes. The 1s lies in its trivial representation, so its
    amplitude is one number an orbit, and an orbit is one place 0 <= x <= y <= z <= L/2 (net_orbit_count: the orbits'
    sizes add up to the L^3/4 places). The flips turn the box's periodic Fourier transform into the cosine transform
    DCT-I on the half box; the orders leave one place in six. In the orthonormal basis of orbit sums,
    u = sqrt(|orbit|) psi, the operator is symmetric and its lowest eigenvalue is net_atom's: the same H restricted to
    the 1s's sector. The vector has about (L^3/4)/48 entries instead of L^3/4, and Lanczos need not resolve the 2s, 2p
    cluster that net_atom's k = 2 asks for: the next level of the sector is the 2s.
    """
    import scipy.fft as sfft_mod
    import scipy.sparse.linalg as spla
    sfft: Any = sfft_mod
    rx, ry, rz, on_grid, of_orbit, w_flips = _orbits(L)
    shp = (L // 2 + 1,) * 3
    n_orbits = int(rx.shape[0])
    sq = np.sqrt(np.bincount(of_orbit, minlength=n_orbits).astype(np.float64))   # the orders' count s, rooted
    sw = np.sqrt(w_flips)
    kinf, n = kernel_table()
    r = np.sqrt(rx ** 2.0 + ry ** 2 + rz ** 2)
    inside = (rx < n) & (ry < n) & (rz < n)
    T = alphabet.turn()
    half = T / 2                                                     # pi, the half turn
    kv = 1.0 / (half * np.maximum(r, 1.0))
    kv[inside] = kinf[rx[inside], ry[inside], rz[inside]]
    g_val = half / (math.tan(m) * a_B)
    v_pot = -g_val * kv
    c = np.cos(T * np.arange(L // 2 + 1) / L)
    t_kin = np.arccos(_np_clip(math.cos(m) * c[:, None, None] * c[None, :, None] * c[None, None, :], -1.0, 1.0)) - m

    def mv(u: NDArray[np.float64]) -> NDArray[np.float64]:
        grid = np.zeros(shp)
        grid.ravel()[on_grid] = (u / sq)[of_orbit] / sw
        out: NDArray[np.float64] = sfft.idctn(t_kin * sfft.dctn(grid, type=1), type=1).ravel()[on_grid] * sw
        return np.asarray(np.bincount(of_orbit, weights=out, minlength=n_orbits) / sq + v_pot * u, dtype=np.float64)

    lin_op: Any = getattr(spla, "LinearOperator")((n_orbits, n_orbits), matvec=mv, dtype=np.float64)
    ev = getattr(spla, "eigsh")(lin_op, k=1, which="SA", tol=1e-10, v0=np.random.default_rng(1).normal(size=n_orbits),
                                return_eigenvectors=False)
    return float(ev[0]) / (-math.tan(m) * (g_val / half) ** 2 / 2.0)


def _resolve_net_params(
    L: int | None,
    a_B: float | None,
    m: float | None,
    k: int | None,
    g: float | None,
    potential: str | None,
) -> tuple[int, float, int, str, float, float, str, float]:
    L_val = int(config.get("net_box_L")) if L is None else int(L)
    m_val = float(config.get("mass_angle")) if m is None else float(m)
    k_val = int(config.get("net_levels_k")) if k is None else int(k)
    pot = str(config.get("net_potential")) if potential is None else str(potential)
    eps = float(config.get("eps"))
    constraint = str(config.get("entropic_constraint"))
    src_strength = float(config.get("gravity_base_field").get("source_strength", 0.2))
    if g is not None:
        g_val = float(g)
    elif pot == "electric":
        g_val = float(config.get("electric_coupling"))
    elif pot == "coulomb":
        ab_val = float(config.get("a_B")) if a_B is None else float(a_B)
        coul = config.get("coulomb_attraction")
        if bool(coul.get("reduced_mass", True)):
            mp_me = float(config.get("mass_ratio_mp_me"))
            from physics.observer.atoms import recoil as twobody  # the recoil from the two-body walk (run 2325)

            ab_val = ab_val * twobody.recoil_factor(mp_me)
        g_val = kernel_strength(m_val, ab_val)
    elif a_B is not None:
        g_val = kernel_strength(m_val, float(a_B))
    elif abs(float(config.setting("g").value) - float(config.DEFAULTS["g"].value)) > 1e-15:     # g itself set, not the turn
        g_val = float(config.get("g"))
    else:
        g_val = kernel_strength(m_val, float(config.get("a_B")))
    return L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength


def net_atom_raw(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    k: int | None = None,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> list[tuple[float, int]]:
    """Unnormalized lowest energy levels [(E, multiplicity)] on the BCC net (reading defaults from config)."""
    L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, k, g, potential)
    levels, _ = _solve_net_atom(L_val, m_val, k_val, pot, g_val, eps, constraint, int(Z), src_strength)
    return list(levels)


def net_atom(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    k: int | None = None,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> list[tuple[float, int]]:
    """The lowest levels of a walker of mass angle m bound to the origin on the BCC sites of a periodic box of side L.

    Potential switches via `config.get('net_potential')` (or `potential`): 'kernel' uses -g K(r) (run 1933, CRY-1569),
    'entropic' uses -eps H(r), 'gravity' (alias 'base_layer') uses -H_e (eps_loc - eps),
    'electric' uses g_em Q_e (Z Q_p) K(r) with charges from BitStream carrier modes.
    Returns [(E / E1c, multiplicity)] in order, E1c = -tan(m) (g_eff / pi)^2 / 2.
    """
    L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, k, g, potential)
    levels, g_eff = _solve_net_atom(L_val, m_val, k_val, pot, g_val, eps, constraint, int(Z), src_strength)
    E1c = -math.tan(m_val) * (g_eff / alphabet.half_turn()) ** 2 / 2.0 if g_eff > 0.0 else -1.0
    return [(float(e / E1c), c) for e, c in levels]


def net_atom_states(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    k: int = 5,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> dict[str, Any]:
    """Normalized 1s, 2s, and three 2p eigenstates on the BCC net links [CRY-NEW-22]."""
    import scipy.sparse.linalg as spla
    k_use = max(int(k), 5)
    L_val, m_val, _k, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, k_use, g, potential)
    _xs, _ys, _zs, sx, sy, sz, v_pot, g_eff, mv = _build_net_operator(
        L_val, m_val, pot, g_val, eps, constraint, int(Z), src_strength
    )
    n_sites = len(v_pot)
    lin_op_cls: Any = getattr(spla, "LinearOperator")
    eigsh_fn: Any = getattr(spla, "eigsh")
    lin_op: Any = lin_op_cls((n_sites, n_sites), matvec=mv, dtype=np.float64)
    # three states beyond those kept: Lanczos asked for exactly k can drop a copy of a degenerate level (the 2p triplet)
    evals_raw, evecs_raw = eigsh_fn(
        lin_op,
        k=k_use + 3,
        which="SA",
        tol=1e-10,
        v0=np.random.default_rng(1).normal(size=n_sites),
        return_eigenvectors=True,
    )
    evals = np.asarray(evals_raw, dtype=np.float64)
    evecs = np.asarray(evecs_raw, dtype=np.float64)
    order = sorted(range(len(evals)), key=lambda idx: float(evals[idx]))[:k_use]
    evals = evals[order]
    evecs = evecs[:, order]

    # Normalize columns to exact unit L2 norm
    for col in range(evecs.shape[1]):
        nrm = math.sqrt(float((evecs[:, col] * evecs[:, col]).sum()))
        evecs[:, col] /= nrm

    coords = np.empty((n_sites, 3), dtype=np.intp)
    coords[:, 0] = sx
    coords[:, 1] = sy
    coords[:, 2] = sz
    origin_matches = np.nonzero((sx == 0) & (sy == 0) & (sz == 0))[0]
    origin_idx = int(origin_matches[0])

    psi_1s = evecs[:, 0].copy()
    if psi_1s[origin_idx] < 0.0:
        psi_1s = -psi_1s
    psi_2s = evecs[:, 1].copy()
    if psi_2s[origin_idx] < 0.0:
        psi_2s = -psi_2s
    psi_2p = evecs[:, 2:5].T.copy()

    E1c = -math.tan(m_val) * (g_eff / alphabet.half_turn()) ** 2 / 2.0 if g_eff > 0.0 else -1.0
    ab_eff = float(config.get("a_B")) if a_B is None else float(a_B)
    return {
        "L": L_val,
        "a_B": ab_eff,
        "m": m_val,
        "potential": pot,
        "g_eff": g_eff,
        "E1c": E1c,
        "coords": coords,
        "origin_idx": origin_idx,
        "energies_raw": [float(x) for x in evals],
        "energies_E1c": [float(x / E1c) for x in evals],
        "psi_1s": psi_1s,
        "psi_2s": psi_2s,
        "psi_2p": psi_2p,
        "evecs": evecs,
        "v_pot": v_pot,
    }


@dataclass
class NetHamiltonian:
    """H on the BCC sites of the four links in a periodic box: the walk's own dispersion plus the potential V."""
    L: int
    matvec: Callable[[NDArray[np.float64]], NDArray[np.float64]]
    coords: NDArray[np.intp]   # signed site coordinates, shape (n, 3)
    origin_idx: int
    v_pot: NDArray[np.float64]


def net_hamiltonian(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> NetHamiltonian:
    """The same H that net_atom and net_atom_states diagonalize, as a real symmetric matvec (used by physics.observer.quantum.thread)."""
    L_val, m_val, _k, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, 5, g, potential)
    _xs, _ys, _zs, sx, sy, sz, v_pot, _g_eff, mv = _build_net_operator(
        L_val, m_val, pot, g_val, eps, constraint, int(Z), src_strength
    )
    coords = np.empty((len(sx), 3), dtype=np.intp)
    coords[:, 0], coords[:, 1], coords[:, 2] = sx, sy, sz
    origin_idx = int(np.nonzero((sx == 0) & (sy == 0) & (sz == 0))[0][0])
    return NetHamiltonian(L_val, mv, coords, origin_idx, v_pot)
