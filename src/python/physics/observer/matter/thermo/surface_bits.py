"""Area, surface-bit counting against S = A/4, reduced-state quantum information, c = 1 and k_B = 1 (run 2700).

Surface counts on the four-link BCC screen compared with Bekenstein-Hawking S = A/4:
  - Chebyshev r-step shell: N_shell(r) = 6 r^2 + 2 (r >= 1) and L_cut(r) = 8 ((r + 1)^3 - r^3) = 24 r^2 + 24 r + 8
    directed crossing links, so N_shell / L_cut -> 1/4 exactly (1 bit per boundary place gives (ln 2)/4 nat/link;
    1 bit per crossing link gives ln 2 nat/link).
  - Euclidean sphere of radius R on the BCC net: crossing links L_sph(R) / (4 pi R^2) -> sqrt(3)/2 per coordinate
    area, and 3 sqrt(3)/2 per link-squared area ell^2 = 3. At 1 bit (ln 2 nats) per crossing link, S / A_link ->
    (3 sqrt(3)/2) ln 2 (not 1/4; factor 6 sqrt(3) ln 2 above 1/4).
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics import config
from physics.math.alphabet import DALETH, turn
from physics.modem.screen import reflect as F
from physics.modem.translation import momentum as Mm
from physics.observer.quantum import gravity_entangles as GE
from physics.observer.spacetime import gravity, higher, horizons, net
from physics.observer.matter.thermo import information, modem_information as MI

BORROWED_LAWS: tuple[str, ...] = ()


# ---- area ------------------------------------------------------------------------------------------------------------

def holon_area_obstruction() -> dict[str, Any]:
    """Why one holon (one E8 root) cannot hold an area: Cartan signature (8, 0), 1D root span, 2-sphere requires
    d = n - 9 >= 3 (first at E12), and N = E_o/E_e >= 1/2 on all 240 roots (no horizon)."""
    eigs = np.linalg.eigvalsh(np.asarray(e8.CARTAN, dtype=np.float64))
    pos = int((eigs > 0.0).sum())
    neg = int((eigs < 0.0).sum())
    roots = [e8.Root(r) for r in e8.ROOTS]
    ranks = {int(np.linalg.matrix_rank(np.asarray([list(a)], dtype=np.float64))) for a in roots}
    min_n = min(Fraction(od, ev) for ev, od in (F.sides(a) for a in roots))
    first_sphere_storey = next(n for n in itertools.count(10) if higher.space_dim(n) >= 3)
    return {
        "e8_signature": (pos, neg),
        "e8_root_span_dim": next(iter(ranks)) if len(ranks) == 1 else max(ranks),
        "first_sphere_storey": first_sphere_storey,
        "min_clock": min_n,
        "has_horizon": bool(min_n <= 0),
    }


def wave_ruler_squared(a: e8.Root) -> Fraction:
    """psi^2 = (1 + u)^2 computed from the wave velocity u = f s_2 / (15 E)."""
    u = Mm.wave_velocity(a)
    return (1 + u) ** 2


def shell_crossing_links_exact(r: int) -> int:
    """Directed links of the four-link BCC net leaving the Chebyshev ball of r steps: 8((r + 1)^3 - r^3)."""
    if r < 0:
        raise ValueError(f"r must be non-negative, got {r}")
    return 8 * ((r + 1) ** 3 - r ** 3)


def shell_crossing_links(r: int, box_size: int | None = None) -> int:
    """Count directed links from dist <= r to dist == r + 1 by BFS on net.box(box_size)."""
    side = 2 ** 5 if box_size is None else int(box_size)
    if r < 0 or 2 * (r + 1) >= side:
        raise ValueError(f"r={r} does not fit inside periodic box of side {side}")
    lat = net.box(side)
    dist = MI.step_distances(lat)
    inside = np.flatnonzero(dist <= r)
    nbrs = lat.links[inside]
    return int((dist[nbrs] == r + 1).sum())


def sphere_crossing_links(radius: float) -> tuple[int, int]:
    """(crossing_links, inside_places) for a Euclidean sphere of the given radius on the BCC four-link net."""
    R = float(radius)
    if R < 0.0:
        raise ValueError(f"radius must be non-negative, got {radius}")
    R2 = R * R
    lim = int(math.ceil(R)) + 2
    ev = np.arange(-(lim // 2) * 2, (lim // 2) * 2 + 1, 2, dtype=np.int64)
    od = np.arange(-(lim // 2) * 2 - 1, (lim // 2) * 2 + 2, 2, dtype=np.int64)
    links_arr = np.asarray(net.LINKS, dtype=np.int64)
    cross = 0
    inside_count = 0
    for axis in (ev, od):
        gx, gy, gz = np.meshgrid(axis, axis, axis, indexing="ij")
        r2 = gx * gx + gy * gy + gz * gz
        mask = r2 <= R2
        pts = np.stack((gx[mask], gy[mask], gz[mask]), axis=1)
        inside_count += int(pts.shape[0])
        if pts.shape[0] == 0:
            continue
        nbrs = pts[:, None, :] + links_arr[None, :, :]
        nr2 = (nbrs * nbrs).sum(axis=2)
        cross += int((nr2 > R2).sum())
    return cross, inside_count


def sphere_link_density_limit() -> float:
    """Continuum limit L_sph(R)/(4 pi R^2) of BCC crossing links per unit coordinate area, via Cauchy-Crofton:
    site density n_sites = 1/4 (two sublattices of Z^3, spacing 2) times sum_{v in net.LINKS} <|v| cos+ theta> = |v|/4."""
    bcc_sublattices = 2
    site_density = bcc_sublattices / (2 ** higher.space_dim(12))
    return site_density * sum(math.sqrt(sum(c * c for c in v)) / 4.0 for v in net.LINKS)


def sphere_link_density_per_link_area() -> float:
    """Continuum limit L_sph(R)/(4 pi R^2 / ell^2) per link-squared area ell^2 = |v|^2 of net.LINKS."""
    link_sq = sum(c * c for c in net.LINKS[0])
    return link_sq * sphere_link_density_limit()


def surface_entropy_ratios() -> dict[str, float]:
    """Ratios of surface bit/nat counts to Chebyshev link count and Euclidean sphere area against S = A/4."""
    quarter = float(Fraction(1, 2) ** 2)
    ln2 = math.log(2.0)
    ln_roots = math.log(len(e8.ROOTS))
    rho_coord = sphere_link_density_limit()
    rho_link_area = sphere_link_density_per_link_area()
    s_per_link_area = rho_link_area * ln2
    ratio_to_quarter = s_per_link_area / quarter
    return {
        "eta_first_law": float(horizons.area_coefficient(Fraction(1))),
        "cheb_places_per_link_limit": quarter,
        "cheb_nats_per_link_at_1bit_per_place": quarter * ln2,
        "cheb_nats_per_link_at_1nat_per_place": quarter,
        "cheb_nats_per_link_at_1bit_per_link": ln2,
        "cheb_nats_per_link_at_1chronon_per_place": quarter * ln_roots,
        "sphere_links_per_coord_area": rho_coord,
        "sphere_links_per_link_area": rho_link_area,
        "sphere_nats_per_coord_area_at_1bit_per_link": rho_coord * ln2,
        "sphere_nats_per_link_area_at_1bit_per_link": s_per_link_area,
        "sphere_ratio_to_quarter": ratio_to_quarter,
        "link_over_planck_length_for_quarter": math.sqrt(ratio_to_quarter),
    }


# ---- information -----------------------------------------------------------------------------------------------------

def frame_bits_from_shares(alpha: Fraction | float, omega: Fraction | float, unit: str = "bit") -> float:
    """Information of a DALETH-tick frame from binary shares (alpha, omega): DALETH * H(omega)."""
    if abs(float(alpha) + float(omega) - 1.0) > 1e-12:
        raise ValueError(f"shares must sum to 1, got {alpha} + {omega}")
    return float(DALETH) * information.binary_entropy(float(omega), unit=unit)


def reduced_density_matrix(psi_table: NDArray[np.complex128]) -> NDArray[np.complex128]:
    """Reduced state rho_A = Tr_B(|psi><psi|) for a pure state on a 2 x 2 grid of joint possibilities."""
    psi = np.asarray(psi_table, dtype=np.complex128)
    norm = float(np.vdot(psi, psi).real)
    if norm <= 0.0:
        raise ValueError("state has zero norm")
    psi_n = psi / math.sqrt(norm)
    return psi_n @ psi_n.conj().T


def von_neumann_entropy(rho: NDArray[np.complex128], unit: str = "bit") -> float:
    """Von Neumann entropy S_vN(rho) = -Tr(rho log rho) in bits or nats."""
    mat = 0.5 * (np.asarray(rho, dtype=np.complex128) + np.asarray(rho, dtype=np.complex128).conj().T)
    evals = np.linalg.eigvalsh(mat).real
    nz = evals[evals > 1e-15]
    s_nat = float(-np.sum(nz * np.log(nz)))
    if unit == "nat":
        return s_nat
    if unit == "bit":
        return s_nat / math.log(2.0)
    raise ValueError(f"unit must be 'bit' or 'nat', got {unit!r}")


def two_body_reduced_entropy(phi: dict[tuple[int, int], Fraction], unit: str = "bit") -> float:
    """Reduced von Neumann entropy of one body's two possibilities from gravity_entangles phase table phi_ij."""
    phases = np.array([[float(phi[i, j]) for j in range(2)] for i in range(2)])
    table = 0.5 * alphabet.spiral(phases / turn())             # e^(i phi): phi as a fraction of the turn
    rho_a = reduced_density_matrix(table)
    return von_neumann_entropy(rho_a, unit=unit)


def classical_hartley_bits(ways: int) -> float:
    """Classical Hartley/Shannon count H = log2(W) bits for W equally weighted states."""
    if ways < 1:
        raise ValueError(f"ways must be >= 1, got {ways}")
    return math.log2(ways)


def slow_limit_bits(u: float) -> float:
    """Newtonian slow-limit expansion of H_2((1 + u)/2) in bits: 1 - u^2 / (2 ln 2)."""
    return 1.0 - (u * u) / (2.0 * math.log(2.0))


# ---- c and k_B -------------------------------------------------------------------------------------------------------

def lens_coord_light_speed(y: float) -> float:
    """Coordinate light speed N/psi^2 at lens depth y: e^{-4y} cosh^2 y."""
    return math.exp(-4.0 * y) * math.cosh(y) ** 2


def lens_proper_light_speed(y: float) -> float:
    """Local proper light speed d ell / d tau = (psi^2 * c_coord) / N = 1 at any lens depth y."""
    n_clock = math.exp(-2.0 * y)
    psi2 = math.exp(2.0 * y) / (math.cosh(y) ** 2)
    return (psi2 * lens_coord_light_speed(y)) / n_clock


def boltzmann_unit() -> float:
    """Boltzmann constant k_B read from config (1 in machine/modem units)."""
    return float(config.get("k_B"))


def bits_to_nats(bits: float) -> float:
    """Convert bits to nats: ln(2) per bit."""
    return math.log(2.0) * float(bits)


def bekenstein_bound_nats(radius: float, energy: float, hbar: float, c_speed: float = 1.0) -> float:
    """Bekenstein bound S/k_B <= turn() * R * E / (hbar * c) using the shared full turn."""
    return turn() * float(radius) * float(energy) / (float(hbar) * float(c_speed))
