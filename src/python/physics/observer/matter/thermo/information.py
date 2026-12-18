"""Shannon entropy, Jaynes max-entropy distributions, entropic force, and exchange-rate consistency.

All entropies are in Shannon bits (log2). Temperature appears only via the single given
exchange rate eps = k_B T ln 2 (energy per bit, from `config.get('eps')`):
  heat = eps * bits,     dE = eps * dH.

No Boltzmann rule is assumed: where a phase distribution is needed, `maxent_from_mean` / `maxent_at_eps`
derives it by maximizing Shannon entropy H(p) = -sum p log2 p under the stated mean constraint (Jaynes),
so p_i propto 2^(-E_i / eps) = exp(-E_i / (k_B T)) emerges as the unique stationary point.
"""
from __future__ import annotations

import collections
import math
from collections.abc import Mapping
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import freeze, tick_cache
from physics.observer.light import exchange
from physics import config
from physics.math.alphabet import DALETH
from physics.modem import translation
from physics.math import e8
from physics.modem import kind as particles
from physics.modem import screen
from physics.math.counts import RANK
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = (
    "law_electric_charges",
    "law_maxent_boltzmann",
    "law_landauer_heat",
)


# ---- 1. Shannon entropy in bits, heat, and first law -------------------------------------------

def shannon_entropy(probs: Sequence[float] | NDArray[Any]) -> float:
    """Shannon entropy H(p) = -sum_{p > 0} p log2(p) in bits."""
    p_arr = np.asarray(probs, dtype=np.float64)
    if p_arr.size == 0:
        return 0.0
    total = float(np.sum(p_arr))
    if abs(total - 1.0) > 1e-9:
        raise ValueError(f"Probabilities must sum to 1, got {total}")
    if bool((p_arr < -1e-12).any()):
        raise ValueError("Probabilities cannot be negative")
    nz = p_arr[p_arr > 0.0]
    return float(-np.sum(nz * np.log2(nz)))


def phase_bits(m: Sequence[int], radius_sq: Fraction | int | float | None = None) -> float:
    """Missing phase bits log2(fibre_size) at spacetime point m [BOT-269, CRY-NEW-15]."""
    r2_val: Fraction | int | float = int(config.get("phase_window_radius_sq")) if radius_sq is None else radius_sq
    k = screen.glue_class_m(m)
    n = screen.a4_coset_ball_count(k, r2_val)
    if n <= 0:
        raise ValueError(f"Empty phase fibre for m={tuple(m)} at radius_sq={r2_val}")
    return math.log2(n)


def fibre_bits(radius_sq: int | None = None) -> dict[tuple[int, int, int, int], float]:
    """Map {m: log2(fibre_size)} over the E8 ball |x|^2 <= radius_sq [CRY-NEW-15]."""
    if radius_sq is None:
        radius_sq = int(config.get("phase_window_radius_sq"))
    return {m: math.log2(cnt) for m, cnt in screen.fibre_counts(radius_sq).items()}


def heat(bits: float, eps: float | None = None) -> float:
    """Energy per bit exchange: Q = eps * bits (where eps = k_B T ln 2 is given in config)."""
    rate = float(config.get("eps")) if eps is None else float(eps)
    return rate * float(bits)


def first_law(dH: float, eps: float | None = None) -> float:
    """First law in bit units: dE = eps * dH."""
    return heat(dH, eps=eps)


def implied_temperature(eps: float | None = None, k_B: float | None = None) -> float:
    """Temperature T = eps / (k_B ln 2) implied by the given exchange rate eps and k_B."""
    rate = float(config.get("eps")) if eps is None else float(eps)
    kb = float(config.get("k_B")) if k_B is None else float(k_B)
    return rate / (kb * math.log(2.0))


# ---- 2. Jaynes maximum-entropy distributions ---------------------------------------------------

def maxent_at_eps(energies: Sequence[float], eps: float | None = None) -> dict[str, Any]:
    """Maximum-entropy distribution at fixed exchange rate eps = dE/dH (Lagrange multiplier ln(2)/eps).

    Solves max_p [H(p) - (1/eps) <E>_p], giving p_i = 2^(-E_i / eps) / Z and F = <E> - eps H = -eps log2 Z.
    """
    rate = float(config.get("eps")) if eps is None else float(eps)
    if rate <= 0.0:
        raise ValueError(f"eps must be positive, got {rate}")
    e_arr = np.asarray(energies, dtype=np.float64)
    if e_arr.size == 0:
        raise ValueError("energies must be non-empty")
    x = -math.log(2.0) * e_arr / rate
    mx = float(np.max(x))
    w = np.exp(x - mx)
    z_shifted = float(np.sum(w))
    probs = w / z_shifted
    log2_z = (mx + math.log(z_shifted)) / math.log(2.0)
    h_bits = shannon_entropy(probs)
    mean_e = float((probs * e_arr).sum())
    free_e = mean_e - rate * h_bits
    return {
        "probs": tuple(float(p) for p in probs),
        "H_bits": h_bits,
        "mean_E": mean_e,
        "eps": rate,
        "log2_Z": log2_z,
        "free_energy": free_e,
    }


def maxent_from_mean(energies: Sequence[float], mean_energy: float, tol: float = 1e-12) -> dict[str, Any]:
    """Derive the unique maximum-entropy distribution max_p H(p) subject to sum p_i E_i = mean_energy (Jaynes).

    Solves dH/d<E> = 1/eps by bisection on the inverse bit-temperature eta = 1/eps, without assuming
    Boltzmann weights beforehand.
    """
    e_arr = np.asarray(energies, dtype=np.float64)
    if e_arr.size == 0:
        raise ValueError("energies must be non-empty")
    e_min = float(np.min(e_arr))
    e_max = float(np.max(e_arr))
    target = float(mean_energy)
    if target < e_min - 1e-12 or target > e_max + 1e-12:
        raise ValueError(f"mean_energy={target} outside [{e_min}, {e_max}]")
    if abs(e_max - e_min) < 1e-14:
        probs = np.full(len(e_arr), 1.0 / len(e_arr))
        return {
            "probs": tuple(float(p) for p in probs),
            "H_bits": math.log2(len(e_arr)),
            "mean_E": e_min,
            "eps_implied": math.inf,
            "free_energy": math.nan,
        }

    e_unif = float(np.mean(e_arr))
    if abs(target - e_unif) < tol:
        probs = np.full(len(e_arr), 1.0 / len(e_arr))
        return {
            "probs": tuple(float(p) for p in probs),
            "H_bits": math.log2(len(e_arr)),
            "mean_E": e_unif,
            "eps_implied": math.inf,
            "free_energy": math.nan,
        }

    def eval_mean(eta: float) -> tuple[float, NDArray[np.float64]]:
        # p_i propto 2^(-eta * E_i)
        x = -eta * math.log(2.0) * (e_arr - e_min)
        mx = float(np.max(x))
        w = np.exp(x - mx)
        p = w / float(np.sum(w))
        return float((p * e_arr).sum()), p

    # Note: E(eta) decreases monotonically as eta increases.
    lo, hi = -1.0, 1.0
    if target < e_unif:
        lo = 0.0
        while eval_mean(hi)[0] > target:
            hi *= 2.0
            if hi > 1e8:
                break
    else:
        hi = 0.0
        while eval_mean(lo)[0] < target:
            lo *= 2.0
            if lo < -1e8:
                break

    for _ in range(120):  # number: 120 halvings of a bisection
        mid = 0.5 * (lo + hi)
        em, _ = eval_mean(mid)
        if em > target:
            lo = mid
        else:
            hi = mid
        if abs(hi - lo) <= tol * (1.0 + abs(mid)):
            break

    eta = 0.5 * (lo + hi)
    em, probs = eval_mean(eta)
    h_bits = shannon_entropy(probs)
    eps_imp = (1.0 / eta) if abs(eta) > 1e-15 else math.inf
    free_e = (em - eps_imp * h_bits) if math.isfinite(eps_imp) else math.nan
    return {
        "probs": tuple(float(p) for p in probs),
        "H_bits": h_bits,
        "mean_E": em,
        "eps_implied": eps_imp,
        "free_energy": free_e,
    }


# ---- 3. Screen particles and entropic attraction F(r) = eps dH/dr ------------------------------

@tick_cache(maxsize=8)     # by the tick in use too: the screen's projectors below are the tick's, whatever order is named
def _particle_data_cached(order: tuple[int, ...], reading: str, proton_shell: str) -> Mapping[str, Any]:
    """Build exact screen/V4 data for electron, proton, neutrino, photon."""
    P3, P5, PV4 = screen.P3(), screen.P5(), screen.PV4()
    C8 = e8.CARTAN

    def ip_f(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
        tot = Fraction(0)
        for i in range(RANK):
            ai = a[i]
            if ai != 0:
                tot += ai * sum((int(C8[i, j]) * b[j] for j in range(RANK)), Fraction(0))
        return tot

    chi = screen.five_chi()
    e_roots = [e8.neg(r) for r in chi]
    e_v4 = screen.mat_vec(PV4, [Fraction(v) for v in e_roots[0]])
    e_phases = tuple(screen.mat_vec(P5, [Fraction(v) for v in r]) for r in e_roots)

    # Proton: colour-singlet ubar + ubar + dbar (charge +1, off axis at s_perp = sqrt(8/3))
    if reading != "A":
        raise ValueError(f"Unknown label_reading: {reading!r} (only 'A', physics.math.kind, remains)")
    us = [p.root for p in dictionary.of("u") if p.charge == Fraction(2, 3)]
    ds = [p.root for p in dictionary.of("d") if p.charge == Fraction(-1, 3)]
    nu_roots = tuple(p.root for p in dictionary.of("ring"))

    u_by_c: dict[tuple[Fraction, ...], list[e8.Root]] = collections.defaultdict(list)
    for r in us:
        u_by_c[screen.mat_vec(P3, [Fraction(v) for v in r])].append(r)
    d_by_c: dict[tuple[Fraction, ...], list[e8.Root]] = collections.defaultdict(list)
    for r in ds:
        d_by_c[screen.mat_vec(P3, [Fraction(v) for v in r])].append(r)

    triples_sp: list[tuple[tuple[Fraction, ...], Fraction]] = []
    p_v4: tuple[Fraction, ...] | None = None
    p_m: tuple[Any, ...] | None = None
    # Search triples whose P3 sum == 0 (colour singlet)
    c_u = sorted(u_by_c.keys())
    _c_d = sorted(d_by_c.keys())
    for c1 in c_u:
        for c2 in c_u:
            c3 = tuple(-(c1[i] + c2[i]) for i in range(RANK))
            if c3 not in d_by_c:
                continue
            if c1 > c2:
                continue
            for r1 in u_by_c[c1]:
                for r2 in u_by_c[c2]:
                    for r3 in d_by_c[c3]:
                        xp = tuple(r1[i] + r2[i] + r3[i] for i in range(RANK))
                        sp = screen.mat_vec(P5, [Fraction(v) for v in xp])
                        triples_sp.append((sp, ip_f(sp, sp)))
                        if p_v4 is None:
                            p_v4 = screen.mat_vec(PV4, [Fraction(v) for v in xp])
                            p_m = screen.pi5(xp)

    assert p_v4 is not None and p_m is not None
    if proton_shell == "ground_5":
        min_norm = min(n2 for _, n2 in triples_sp)
        p_phases = tuple(sorted({sp for sp, n2 in triples_sp if n2 == min_norm}))
    elif proton_shell == "all":
        p_phases = tuple(sp for sp, _ in triples_sp)
    else:
        raise ValueError(f"Unknown proton phase_shell: {proton_shell!r}")

    v4_ip = ip_f(e_v4, p_v4)
    s_ip = tuple(
        float(ip_f(se, sp))
        for se in e_phases
        for sp in p_phases
    )
    return freeze({
        "electron": {
            "m": screen.pi5(e_roots[0]),
            "v4": e_v4,
            "phases": e_phases,
            "roots": tuple(e_roots),
        },
        "proton": {
            "m": p_m,
            "v4": p_v4,
            "phases": p_phases,
            "triples_count": len(triples_sp),
        },
        "neutrino": {
            "m": (0, 0, 0, 0),
            "roots": nu_roots,
            "phases": tuple(screen.mat_vec(P5, [Fraction(v) for v in r]) for r in nu_roots),
        },
        "photon": {
            "links": tuple(tuple(s * x for x in lk) for lk in screen.LINKS for s in (1, -1)),
        },
        "v4_inner": float(v4_ip),
        "v4_inner_exact": v4_ip,
        "phase_inners": np.array(s_ip, dtype=np.float64),
    })


def particle_phases(particle: str) -> dict[str, Any]:
    """Return screen & V4 coordinates for 'electron', 'proton', 'neutrino', or 'photon' per config."""
    order = tuple(int(x) for x in config.get("reflection_order"))
    reading = str(config.get("label_reading"))
    p_cfg = config.get("proton_screen")
    e_cfg = config.get("electron_screen")
    n_cfg = config.get("neutrino_screen")
    ph_cfg = config.get("photon_screen")
    shell = str(p_cfg.get("phase_shell", "ground_5"))
    data = _particle_data_cached(order, reading, shell)
    if particle == "electron":
        return {**data["electron"], "config": dict(e_cfg)}
    if particle == "proton":
        return {**data["proton"], "config": dict(p_cfg)}
    if particle == "neutrino":
        return {**data["neutrino"], "config": dict(n_cfg)}
    if particle == "photon":
        return {**data["photon"], "config": dict(ph_cfg)}
    raise ValueError(f"Unknown particle: {particle!r}")


def joint_phase_entropy(
    K_values: Sequence[float] | NDArray[Any],
    Z: int = 1,
    constraint: str | None = None,
    eps: float | None = None,
) -> dict[str, Any]:
    """Joint unknown-phase Shannon entropy H(r) and Jaynes entropic potential V_eff(r) = -eps H_tot(r).

    Given electron at m1 and proton (charge Z) at m2 connected by net Green function K(r):
      - 'e8_inner_K': Jaynes constraint bit-shift b(s_e, s_p; r) = Z * (<v4_e, v4_p> + <s_e, s_p>) * K(r),
        giving H_tot(r) = (H_pair(r) - H_pair(inf)) + H_bath(r) = log2(mean(2^(-b))) and
        V_eff(r) = -eps H_tot(r) ~ -((6/5) Z eps) K(r) (falls as 1/r with g_eff = (6/5) Z eps).
      - 'phase_only_K': omits <v4_e, v4_p>, constraining only <s_e, s_p> * K(r) -> H_tot ~ K(r)^2 (falls as 1/r^2).
      - 'local_fibre': constant shifted-A4 fibre count log2(|fibre(m_e)| * |fibre(m_p)|), no r-dependence (F = 0).
    """
    mode = str(config.get("entropic_constraint")) if constraint is None else str(constraint)
    rate = float(config.get("eps")) if eps is None else float(eps)
    k_arr = np.asarray(K_values, dtype=np.float64)
    shape = k_arr.shape
    k_flat = k_arr.ravel()

    order = tuple(int(x) for x in config.get("reflection_order"))
    reading = str(config.get("label_reading"))
    shell = str(config.get("proton_screen").get("phase_shell", "ground_5"))
    pdata = _particle_data_cached(order, reading, shell)
    n_pairs = len(pdata["phase_inners"])

    if mode == "local_fibre":
        r2 = int(config.get("phase_window_radius_sq"))
        h_const = phase_bits(pdata["electron"]["m"], r2) + phase_bits(pdata["proton"]["m"], r2)
        h_tot = np.zeros_like(k_flat)
        h_pair = np.full_like(k_flat, h_const)
        h_bath = np.zeros_like(k_flat)
        v_eff = np.zeros_like(k_flat)
        g_eff = 0.0
    elif mode in ("e8_inner_K", "phase_only_K"):
        v4_term = float(pdata["v4_inner"]) if mode == "e8_inner_K" else 0.0
        # Bit shifts b_{i}(r) = Z * (v4_term + <s_e, s_p>) * K(r)
        s_ip: NDArray[np.float64] = pdata["phase_inners"]
        b_s = float(Z) * k_flat[:, None] * s_ip[None, :]
        # p_i propto 2^(-b_{i}) (independent of constant Z*v4_term*K in numerator and denominator)
        x = -math.log(2.0) * b_s
        mx = np.max(x, axis=1, keepdims=True)
        w = np.exp(x - mx)
        z_mean = np.mean(w, axis=1)
        probs = w / (n_pairs * z_mean[:, None])
        # Safe Shannon entropy per r
        p_pos = np.maximum(probs, 1e-300)
        term = np.zeros_like(probs)
        pos_mask = probs > 0.0
        term[pos_mask] = probs[pos_mask] * np.log2(p_pos[pos_mask])
        h_pair = -np.sum(term, axis=1)
        b_full = float(Z) * v4_term * k_flat[:, None] + b_s
        h_bath = -np.sum(probs * b_full, axis=1)
        # Identity check: (H_pair - log2(n_pairs)) + H_bath == log2(mean(2^(-b_full)))
        log2_mean_exp = (mx[:, 0] + np.log(z_mean)) / math.log(2.0) - float(Z) * v4_term * k_flat
        h_tot = log2_mean_exp
        v_eff = -rate * h_tot
        g_eff = (-float(Z) * v4_term * rate) if mode == "e8_inner_K" else 0.0
    else:
        raise ValueError(f"Unknown entropic_constraint: {mode!r}")

    return {
        "constraint": mode,
        "eps": rate,
        "Z": int(Z),
        "n_phase_pairs": n_pairs,
        "v4_inner": pdata["v4_inner"],
        "leading_g_eff": g_eff,
        "H_pair_bits": h_pair.reshape(shape),
        "H_bath_bits": h_bath.reshape(shape),
        "H_tot_bits": h_tot.reshape(shape),
        "V_eff": v_eff.reshape(shape),
    }


def entropic_potential_on_kernel(
    Kv: NDArray[np.float64],
    Z: int = 1,
    constraint: str | None = None,
    eps: float | None = None,
) -> NDArray[np.float64]:
    """Effective entropic potential V_eff(r) = -eps H_tot(r) on the BCC net Green function array Kv."""
    res_arr: NDArray[np.float64] = joint_phase_entropy(Kv, Z=Z, constraint=constraint, eps=eps)["V_eff"]
    return res_arr


def entropic_force_radial(
    radii: Sequence[float],
    K_values: Sequence[float] | NDArray[Any],
    Z: int = 1,
    constraint: str | None = None,
    eps: float | None = None,
) -> NDArray[np.float64]:
    """Entropic force F(r) = eps dH_tot/dr = -dV_eff/dr evaluated along a radial grid."""
    r_arr = np.asarray(radii, dtype=np.float64)
    res = joint_phase_entropy(K_values, Z=Z, constraint=constraint, eps=eps)
    grad_fn: Any = getattr(np, "gradient")
    grad: NDArray[np.float64] = grad_fn(res["H_tot_bits"], r_arr)
    return float(res["eps"]) * grad


# ---- 4. Exchange-rate consistency check across the map -----------------------------------------

def consistency_table(
    eps: float | None = None,
    M_horizon: float = 1.0,
    alpha: Fraction | int = Fraction(2, 3),
    omega: Fraction | int = Fraction(1, 3),
    E_in_mark: float | None = None,
) -> list[dict[str, Any]]:
    """Audit every place an energy-per-bit exchange rate eps = dE/dH appears in the repository.

    Compares against the single given `eps` from config (`eps = config.get('eps')` if None):
      1. H-027 Landauer (BOT-269, CRY-1376)
      2. info.py screen Jaynes phase bath (CRY-NEW-16)
      3. WAL-015 / CRY-858 Weight 2: walker crowd e^(-f N / T_inf) under Tolman redshift (H-100, CRY-111)
      4. Hinge clock ratio T_loc / T_inf = omega / alpha = 1 / N (WAL-013, CRY-858)
      5. H-028 Horizon first law T_H = kappa / (2 pi) = 1 / (8 pi M) (CRY-791, CRY-739, CRY-858)
      6. WAL-015 / CRY-858 Weight 1: tick crowd 1 / T_c = ln(alpha / omega) = ln N (CRY-870, CRY-1326, CRY-1397)
      7. CRY-1370 / CRY-1376 mark heat per bit E_in / ln 2 (for fixed mark input E_in)

    Returns a list of dicts indicating `eps_formula`, `eps_value`, `serves_single_eps` (bool), and `note`.
    """
    rate = float(config.get("eps")) if eps is None else float(eps)
    N = Fraction(alpha) / Fraction(omega)  # > 1 near mass (alpha > omega), = 1 in flat space (alpha = omega)
    n_f = float(N)
    m_h = float(M_horizon)
    k_h = float(translation.surface_gravity(Fraction(M_horizon)))  # 1/(4M)
    eps_hawking = (k_h / alphabet.turn()) * math.log(2.0)  # ln(2) kappa/TURN = ln(2) / (8 pi M)
    eps_tick = (math.log(2.0) / math.log(n_f)) if n_f != 1.0 else math.inf
    e_mark = rate if E_in_mark is None else float(E_in_mark)

    rows = [
        {
            "id": "H-027",
            "side": "observer",
            "name": "Landauer erasure bound (BOT-269, CRY-1376)",
            "eps_formula": "eps = k_B T ln 2 (given)",
            "eps_value": rate,
            "serves_single_eps": True,
            "note": "Counting half proven (BOT-269); heat scale k_B T ln 2 = eps is taken as given here.",
        },
        {
            "id": "CRY-NEW-16",
            "side": "observer",
            "name": "Screen Jaynes phase bath (info.py)",
            "eps_formula": "eps (given in config)",
            "eps_value": rate,
            "serves_single_eps": True,
            "note": "Identifies dE = eps dH on the unknown screen phases.",
        },
        {
            "id": "WAL-015/H-100",
            "side": "observer",
            "name": "Weight 2: Tolman walker crowd e^(-E N / T_inf) (CRY-858, CRY-111)",
            "eps_formula": "eps_inf = eps; eps_loc = eps * (omega/alpha) = eps / N",
            "eps_value": rate / n_f,
            "serves_single_eps": True,
            "note": "Compatible with a single far eps: redshifted locally by Tolman's 1/N = omega/alpha (T_loc N = T_inf).",
        },
        {
            "id": "WAL-013/Hinge",
            "side": "observer",
            "name": "Hinge clock ratio omega/alpha = 1/N (CRY-640, CRY-858)",
            "eps_formula": "dimensionless multiplier omega/alpha = 1/N",
            "eps_value": 1.0 / n_f,
            "serves_single_eps": True,
            "note": "Dimensionless Tolman ratio Theta/Theta_inf, not an independent exchange rate; multiplies eps.",
        },
        {
            "id": "H-028",
            "side": "observer",
            "name": "Horizon first law T_H = 1/(8 pi M) (CRY-791, CRY-739, CRY-858)",
            "eps_formula": "ln(2) / (8 pi M)",
            "eps_value": eps_hawking,
            "serves_single_eps": abs(eps_hawking - rate) < 1e-12,
            "note": f"Needs its own eps = ln(2)/(8 pi M) fixed by mass M (at M={m_h}, gives {eps_hawking:.6f}; matches eps={rate} only at M={math.log(2)/(4*alphabet.turn()*rate):.6f}).",
        },
        {
            "id": "WAL-015/CRY-870",
            "side": "machine",
            "name": "Weight 1: Tick crowd 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi (CRY-858, CRY-1326, CRY-1397)",
            "eps_formula": "1/T_stream = ln(alpha/omega) = ln N = -2 phi (machine side)",
            "eps_value": eps_tick,
            "serves_single_eps": False,
            "note": "Machine base-layer Shannon slope temperature (NOT discarded): infinite in flat space (alpha=omega); negative near a body where N < 1 (omega > alpha, inverted population; lead, not a result). Distinct from observer-side bit price eps_loc = eps * omega/alpha.",
        },
        {
            "id": "CRY-1370/1376",
            "side": "observer",
            "name": "Mark heat per bit (E_in / ln 2 vs eps)",
            "eps_formula": "E_in (if set equal to eps, matches)",
            "eps_value": e_mark,
            "serves_single_eps": abs(e_mark - rate) < 1e-12,
            "note": "CRY-1370 showed dS_bits/(dQ/T_1) = T_1 ln 2 / E_in != 1 unless E_in is tuned to eps = T_1 ln 2.",
        },
    ]
    return rows


# ---- 5. Base layer: (alpha, omega) at every place and local bit price eps_loc -----------------

def base_shares(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> tuple[Any, Any]:
    """Return (alpha, omega) with alpha + omega = 1 from config.get('gravity_base_field').

    Profiles:
      - 'flat': uniform (alpha, omega) from gravity_base_field.
      - 'harmonic_continuum': u = source_strength / (2 * r), alpha = (1 - u)/2, omega = (1 + u)/2.
      - 'harmonic_bcc': u = source_strength * K_val on the BCC net.
    """
    bf = config.get("gravity_base_field")
    prof = str(bf.get("profile", "flat")) if profile is None else str(profile)
    if prof == "flat":
        alpha = float(bf["alpha"])
        omega = float(bf["omega"])
        if abs(alpha + omega - 1.0) > 1e-12:
            raise ValueError(f"base_field requires alpha + omega = 1, got {alpha} + {omega}")
        if r is not None:
            r_arr = np.asarray(r, dtype=np.float64)
            return np.full_like(r_arr, alpha), np.full_like(r_arr, omega)
        if K_val is not None:
            k_arr = np.asarray(K_val, dtype=np.float64)
            return np.full_like(k_arr, alpha), np.full_like(k_arr, omega)
        return alpha, omega

    q = float(bf.get("source_strength", 0.2)) if source_strength is None else float(source_strength)
    if prof == "harmonic_continuum":
        if r is None:
            raise ValueError("harmonic_continuum profile requires radial distance r")
        r_arr = np.asarray(r, dtype=np.float64)
        u = q / (2.0 * r_arr)
    elif prof == "harmonic_bcc":
        if K_val is None:
            raise ValueError("harmonic_bcc profile requires kernel values K_val")
        u = q * np.asarray(K_val, dtype=np.float64)
    else:
        raise ValueError(f"Unknown base_field profile: {prof!r}")

    if bool((np.abs(u) >= 1.0).any()):
        raise ValueError("Base-layer excess |u| must remain < 1 (outside horizon alpha = 0)")
    alpha_arr = 0.5 * (1.0 - u)
    omega_arr = 0.5 * (1.0 + u)
    if alpha_arr.ndim == 0:
        return float(alpha_arr), float(omega_arr)
    return alpha_arr, omega_arr


def base_clock(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Clock rate N = alpha / omega of the base-layer field (identical to hinge.clock / gravity.clock)."""
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    return alpha / omega


def local_eps(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    eps: float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Local price of a bit eps_loc = eps * (omega / alpha) = eps / N from the base-layer field."""
    rate = float(config.get("eps")) if eps is None else float(eps)
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    return rate * (omega / alpha)


def base_layer_potential(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    particle: str = "electron",
    eps: float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> dict[str, Any]:
    """Gradient potential from the local bit price eps_loc(r) = eps * omega(r) / alpha(r).

    At a particle with unknown phase entropy H_p bits ('electron': log2(5), 'proton': log2(5),
    'neutrino': log2(20), 'W': 0.0):
      - delta_eps_loc = eps_loc - eps = eps * 2 u / (1 - u)
      - V_free = -H_p * delta_eps_loc  (entropic free energy F(r) - F(inf), attractive -1/r for u > 0)
      - V_write = +H_p * delta_eps_loc (direct bit-writing energy, repulsive +1/r for u > 0)
      - V_gravity_unit = N - 1 = -2 u / (1 + u) (gravity.py clock potential for unit mass).
    """
    rate = float(config.get("eps")) if eps is None else float(eps)
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    u = omega - alpha
    N = alpha / omega
    eps_loc = rate * (omega / alpha)
    delta_eps = eps_loc - rate

    if particle in ("electron", "proton"):
        h_bits = math.log2(len(particle_phases(particle)["phases"]))
    elif particle == "neutrino":
        h_bits = math.log2(len(particle_phases("neutrino")["phases"]))
    elif particle == "W":
        h_bits = 0.0
    else:
        raise ValueError(f"Unknown particle for base_layer_potential: {particle!r}")

    return {
        "particle": particle,
        "eps": rate,
        "H_bits": h_bits,
        "alpha": alpha,
        "omega": omega,
        "u": u,
        "N": N,
        "eps_loc": eps_loc,
        "delta_eps_loc": delta_eps,
        "V_free": -h_bits * delta_eps,
        "V_write": h_bits * delta_eps,
        "V_gravity_unit": N - 1.0,
    }


# ---- 6. Machine base layer (sharp 0/1 stream) vs observer statistics --------------------------

def _format_scalar_or_array(x: Any, ref: Any) -> Any:
    return float(x) if (not isinstance(ref, np.ndarray) or ref.ndim == 0) else x


def binary_entropy(omega: Sequence[float] | NDArray[Any] | float, unit: str = "nat") -> Any:
    """Binary Shannon entropy h(omega) = -omega ln(omega) - (1-omega) ln(1-omega), in nats or bits."""
    w = np.asarray(omega, dtype=np.float64)
    if bool(((w < 0.0) | (w > 1.0)).any()):
        raise ValueError("binary_entropy requires 0 <= omega <= 1")
    h_nat = np.zeros_like(w, dtype=np.float64)
    interior = (w > 0.0) & (w < 1.0)
    wi = w[interior]
    h_nat[interior] = -wi * np.log(wi) - (1.0 - wi) * np.log(1.0 - wi)
    if unit == "nat":
        return _format_scalar_or_array(h_nat, w)
    if unit == "bit":
        return _format_scalar_or_array(h_nat / math.log(2.0), w)
    raise ValueError(f"Unknown entropy unit: {unit!r} (expected 'nat' or 'bit')")


def stream_spread(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Per-tick Bernoulli spread alpha * omega = (1 - u^2)/4 of the sharp 0/1 base-layer stream."""
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    return alpha * omega


def stream_phi(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Base-layer rapidity phi = atanh(omega - alpha) = 0.5 * ln(omega / alpha) = -0.5 * ln N."""
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    phi = 0.5 * np.log(np.asarray(omega, dtype=np.float64) / np.asarray(alpha, dtype=np.float64))
    return _format_scalar_or_array(phi, alpha)


def stream_inv_temperature(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Machine-side inverse stream temperature 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2*phi."""
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    inv_t = np.log(np.asarray(alpha, dtype=np.float64) / np.asarray(omega, dtype=np.float64))
    return _format_scalar_or_array(inv_t, alpha)


def stream_temperature(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
) -> Any:
    """Machine-side stream temperature T_stream = 1 / ln(alpha/omega) = -1 / (2*phi).

    Infinite in flat space (alpha = omega); negative near a body where N < 1 (omega > alpha,
    an inverted population; noted as a lead, not a result). Independent of observer unit eps.
    """
    inv_t = np.asarray(
        stream_inv_temperature(r=r, K_val=K_val, profile=profile, source_strength=source_strength),
        dtype=np.float64,
    )
    t_val = np.full_like(inv_t, math.inf, dtype=np.float64)
    nz = inv_t != 0.0
    t_val[nz] = 1.0 / inv_t[nz]
    return _format_scalar_or_array(t_val, inv_t)


def simulate_stream_window(
    alpha: float,
    omega: float,
    window_ticks: int | None = None,
    n_windows: int = 1000,
    seed: int = 0,
) -> dict[str, Any]:
    """Simulate a sharp 0/1 tick stream of length window_ticks and measure observer window statistics."""
    if abs(alpha + omega - 1.0) > 1e-12 or alpha <= 0.0 or omega <= 0.0:
        raise ValueError(f"Require 0 < alpha, omega < 1 with alpha + omega = 1, got {alpha}, {omega}")
    B = int(config.get("gravity_base_field").get("window_ticks", DALETH)) if window_ticks is None else int(window_ticks)
    if B < 2 or n_windows < 1:
        raise ValueError("window_ticks must be >= 2 and n_windows >= 1")
    rng = np.random.default_rng(seed)
    ticks = (rng.random((n_windows, B)) < float(omega)).astype(np.float64)
    w_hat = ticks.mean(axis=1)
    a_hat = 1.0 - w_hat
    spread_raw = float(np.mean(a_hat * w_hat))
    spread_unbiased = spread_raw * (B / (B - 1.0))
    return {
        "window_ticks": B,
        "n_windows": int(n_windows),
        "seed": int(seed),
        "exact_omega": float(omega),
        "exact_alpha": float(alpha),
        "exact_spread": float(alpha * omega),
        "exact_window_var": float((alpha * omega) / B),
        "mean_omega_hat": float(np.mean(w_hat)),
        "mean_alpha_hat": float(np.mean(a_hat)),
        "empirical_window_var": float(np.var(w_hat, ddof=1)) if n_windows > 1 else 0.0,
        "mean_spread_raw": spread_raw,
        "mean_spread_unbiased": spread_unbiased,
        "exact_inv_T_stream": float(math.log(alpha / omega)),
    }


def base_layer_statistics(
    r: Sequence[float] | NDArray[Any] | float | None = None,
    K_val: Sequence[float] | NDArray[Any] | float | None = None,
    eps: float | None = None,
    profile: str | None = None,
    source_strength: float | None = None,
    window_ticks: int | None = None,
) -> dict[str, dict[str, Any]]:
    """Return machine-side sharp stream quantities separately from observer-side window statistics and price."""
    rate = float(config.get("eps")) if eps is None else float(eps)
    B = int(config.get("gravity_base_field").get("window_ticks", DALETH)) if window_ticks is None else int(window_ticks)
    alpha, omega = base_shares(r=r, K_val=K_val, profile=profile, source_strength=source_strength)
    alpha_arr = np.asarray(alpha, dtype=np.float64)
    omega_arr = np.asarray(omega, dtype=np.float64)
    n_arr = alpha_arr / omega_arr
    phi_arr = 0.5 * np.log(omega_arr / alpha_arr)
    inv_t_arr = np.log(n_arr)
    t_arr = np.full_like(inv_t_arr, math.inf, dtype=np.float64)
    nz = inv_t_arr != 0.0
    t_arr[nz] = 1.0 / inv_t_arr[nz]
    spread_arr = alpha_arr * omega_arr
    h_nat = binary_entropy(omega, unit="nat")
    h_bit = binary_entropy(omega, unit="bit")
    eps_loc_arr = rate * (omega_arr / alpha_arr)
    return {
        "machine": {
            "alpha": alpha,
            "omega": omega,
            "u": _format_scalar_or_array(omega_arr - alpha_arr, alpha_arr),
            "N": _format_scalar_or_array(n_arr, alpha_arr),
            "phi": _format_scalar_or_array(phi_arr, alpha_arr),
            "spread": _format_scalar_or_array(spread_arr, alpha_arr),
            "h_nat": h_nat,
            "h_bit": h_bit,
            "inv_T_stream": _format_scalar_or_array(inv_t_arr, alpha_arr),
            "T_stream": _format_scalar_or_array(t_arr, alpha_arr),
            "near_body_note": "T_stream < 0 when N < 1 (omega > alpha, inverted population; lead, not a result); T_stream = inf in flat space.",
        },
        "observer": {
            "eps": rate,
            "window_ticks": B,
            "window_mean_omega": omega,
            "window_var_omega": _format_scalar_or_array(spread_arr / B, alpha_arr),
            "eps_loc": _format_scalar_or_array(eps_loc_arr, alpha_arr),
            "delta_eps_loc": _format_scalar_or_array(eps_loc_arr - rate, alpha_arr),
        },
    }


# ---- 7. Signed BitStream carrier modes and electric potential ----------------------------------

def bitstream_charge_modes(g_seq: Sequence[int]) -> dict[str, Fraction]:
    """Extract hypercharge Y, weak isospin T3, and electric charge Q = T3 + Y from signed ticks g_t.

    Over one day (30 ticks):
      - dc = sum_t g_t = -6 * Y (steady carrier mode)
      - p2 = sum_t (-1)^t g_t = 30 * T3 (period-2 alternating carrier mode along u_2)
      - Q = T3 + Y = -dc/6 + p2/30
    Exact identity on all 240 E8 roots against `particles.particle(root).charge`.
    """
    n_ticks = len(g_seq)
    if n_ticks == 0 or n_ticks % DALETH != 0:
        raise ValueError(f"bitstream_charge_modes expects a positive multiple of 30 ticks, got {n_ticks}")
    n_days = n_ticks // DALETH
    dc = sum(int(x) for x in g_seq)
    p2 = sum((1 if t % 2 == 0 else -1) * int(x) for t, x in enumerate(g_seq))
    Y = Fraction(-dc, 6 * n_days)
    T3 = Fraction(p2, DALETH * n_days)
    Q = T3 + Y
    return {
        "dc": Fraction(dc, n_days),
        "p2": Fraction(p2, n_days),
        "Y": Y,
        "T3": T3,
        "Q": Q,
    }


def electric_potential(
    K_val: Sequence[float] | NDArray[Any] | float,
    q1: Fraction | float,
    q2: Fraction | float,
    g_em: float | None = None,
) -> dict[str, Any]:
    """Signed Coulomb potential V_em(r) = g_em * q1 * q2 * K(r) from BitStream charges q1, q2.

    Opposite charges (q1 * q2 < 0) attract (V_em < 0), like charges (q1 * q2 > 0) repel (V_em > 0),
    and neutral channels (q1 * q2 = 0) feel zero electric potential.
    """
    g_val = float(config.get("electric_coupling")) if g_em is None else float(g_em)
    q1_f = float(q1)
    q2_f = float(q2)
    prod = exchange.interaction(q1_f, q2_f)  # the sign from E12's links (run 2324)
    k_arr = np.asarray(K_val, dtype=np.float64)
    v_em = g_val * prod * k_arr
    return {
        "q1": q1_f,
        "q2": q2_f,
        "product": prod,
        "g_em": g_val,
        "V_em": _format_scalar_or_array(v_em, k_arr),
    }

