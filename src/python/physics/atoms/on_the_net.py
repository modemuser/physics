"""The atom on the net (run 1933, CRY-1569): part 2 of the electron shells (atoms.measured has the measured shells and
the full account; atoms.targets the targets).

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

from physics import config
from physics.thermo import information
from physics import particles
from physics import pipeline
from physics.modem import screen
from physics.spacetime.net import box, green_table

BORROWED_LAWS: tuple[str, ...] = (
    "law_born_rule",
    "law_coulomb_1_over_r",
    "law_electric_charges",
    "law_reduced_mass",
    "law_the_thread",
)





# ---------------------------------------------------------------------------------------------------- 2. the atom on the net

G0 = math.gamma(0.25) ** 4 / (4 * math.pi ** 3)     # the BCC net's Green function at the origin is G0/2 (Watson)
_K: dict[int, tuple[NDArray[np.float64], int]] = {}


def kernel_table(L2: int = 128, fit: tuple[float, float] = (10.0, 30.0)) -> tuple[NDArray[np.float64], int]:
    """The infinite net's K(dx, dy, dz), 0 <= d < L2/2, on the BCC sublattice: the Green function of 2(1 - cx cy cz) on a
    periodic box of side L2, with the constant and r^2 term of the periodic images removed by a fit to 1/(pi r) on `fit`
    (run 1933 did the same on a box of 256)."""
    if L2 not in _K:
        g, n = green_table(L2, fit)
        _K[L2] = (g / np.pi, n)
    return _K[L2]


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
    kv_arr: NDArray[np.float64] = 1.0 / (np.pi * np.maximum(r, 1.0))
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
        q_e = pipeline.pipeline_charge(tuple(-x for x in screen.five_chi()[0]))
        u_q = [r_rt for r_rt in pipeline.e8.ROOTS if particles.particle(r_rt).name == "u"]
        d_q = [r_rt for r_rt in pipeline.e8.ROOTS if particles.particle(r_rt).name == "d"]
        q_p = pipeline.pipeline_charge(u_q[0]) + pipeline.pipeline_charge(u_q[1]) + pipeline.pipeline_charge(d_q[0])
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


@lru_cache(maxsize=32)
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
            from physics.atoms import recoil as twobody  # the recoil from the two-body walk (run 2325)

            ab_val = ab_val * twobody.recoil_factor(mp_me)
        g_val = math.pi / (math.tan(m_val) * ab_val)
    elif a_B is not None:
        g_val = math.pi / (math.tan(m_val) * float(a_B))
    elif abs(float(config.get("g")) - float(config.DEFAULTS["g"].value)) > 1e-15:
        g_val = float(config.get("g"))
    else:
        g_val = math.pi / (math.tan(m_val) * float(config.get("a_B")))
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
    E1c = -math.tan(m_val) * (g_eff / math.pi) ** 2 / 2.0 if g_eff > 0.0 else -1.0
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

    E1c = -math.tan(m_val) * (g_eff / math.pi) ** 2 / 2.0 if g_eff > 0.0 else -1.0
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
    """The same H that net_atom and net_atom_states diagonalize, as a real symmetric matvec (used by physics.quantum.thread)."""
    L_val, m_val, _k, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, 5, g, potential)
    _xs, _ys, _zs, sx, sy, sz, v_pot, _g_eff, mv = _build_net_operator(
        L_val, m_val, pot, g_val, eps, constraint, int(Z), src_strength
    )
    coords = np.empty((len(sx), 3), dtype=np.intp)
    coords[:, 0], coords[:, 1], coords[:, 2] = sx, sy, sz
    origin_idx = int(np.nonzero((sx == 0) & (sy == 0) & (sz == 0))[0][0])
    return NetHamiltonian(L_val, mv, coords, origin_idx, v_pot)
