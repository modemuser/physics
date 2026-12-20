"""The electrons' correlation at second order on the exact-exchange field (run 2344).

The next term of the same Hamiltonian, with no new put-in: on the field of observer.atoms.field.hartree_fock (with Dirac's equation
when relativistic), the second-order energy in the electrons' repulsion,

    E2 = - sum_(i<j occupied) sum_(a<b empty) |<ij||ab>|^2 / (e_a + e_b - e_i - e_j),

over spin-orbitals made of the field's radial functions and each subshell's m (the reference: Hund's filling, largest
M_L first). <ij|ab> = delta_s delta(m_i + m_j, m_a + m_b) sum_k c^k(a, i) c^k(j, b) R^k(ia, jb), c^k the Gaunt factor
<l m|C^k|l' m'>. Empty orbitals: the Fock operator's other states for l up to l_max, below an energy cut; the empty m
and spins of the configuration's own subshells are left out (moving electrons inside their own subshells is the term's
business). Electrons bound by more than `frozen` Ha are held.
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from functools import lru_cache
from typing import Any

import numpy as np

from physics.cache import disk_cache, freeze
from physics.observer.atoms.field import hartree_fock as X


@lru_cache(maxsize=None)
def wigner3j(j1: int, j2: int, j3: int, m1: int, m2: int, m3: int) -> float:
    if m1 + m2 + m3 != 0 or not (abs(j1 - j2) <= j3 <= j1 + j2) or abs(m1) > j1 or abs(m2) > j2 or abs(m3) > j3:
        return 0.0
    f = math.factorial
    t = (f(j1 + j2 - j3) * f(j1 - j2 + j3) * f(-j1 + j2 + j3) / f(j1 + j2 + j3 + 1)) ** 0.5
    t *= (f(j1 + m1) * f(j1 - m1) * f(j2 + m2) * f(j2 - m2) * f(j3 + m3) * f(j3 - m3)) ** 0.5
    s = 0.0
    for k in range(0, j1 + j2 - j3 + 1):
        a = [k, j1 + j2 - j3 - k, j1 - m1 - k, j2 + m2 - k, j3 - j2 + m1 + k, j3 - j1 - m2 + k]
        if min(a) < 0:
            continue
        s += (-1) ** k / math.prod(f(x) for x in a)
    return (-1) ** (j1 - j2 - m3) * t * s


@lru_cache(maxsize=None)
def gaunt(l: int, m: int, k: int, lp: int, mp: int) -> float:
    """c^k(l m, l' m') = <l m|C^k_(m - m')|l' m'>."""
    return (-1) ** m * math.sqrt((2 * l + 1) * (2 * lp + 1)) * wigner3j(l, k, lp, 0, 0, 0) * wigner3j(l, k, lp, -m, m - mp, mp)


def _fock(state: dict[str, Any], l: int, s: int) -> tuple[np.ndarray, np.ndarray]:
    """Eigenvalues and radial functions (on the grid) of h + J - K_s for angular momentum l."""
    b = state["basis"]
    B = b.l(l)
    chi = B["chi"]
    if (l, s) in state.get("fock", {}):                  # the engine's own operator (with its open-shell average)
        e, y = np.linalg.eigh(B["X"].T @ state["fock"][(l, s)] @ B["X"])
        return e, (B["X"] @ y).T @ chi
    J = (chi * b.w * state["v_h"]) @ chi.T
    K = np.zeros_like(J)
    for lb, sb, qb, Pb in state["orbitals"]:
        if sb != s:
            continue
        pair = chi * Pb[None, :]
        for k in range(abs(l - lb), l + lb + 1):
            a = X.three_j_squared(l, k, lb)
            if a:
                K += qb * a * (pair * b.w) @ X._yk(b, pair, k).T
    K = 0.5 * (K + K.T)
    e, y = np.linalg.eigh(B["X"].T @ (B["h"] + J - K) @ B["X"])
    return e, (B["X"] @ y).T @ chi


@disk_cache
def _second_order_cached(z: int, cfg_items: tuple[tuple[str, tuple[int, int]], ...], l_max: int, e_cut: float,
                         frozen: float, relativistic: bool) -> Mapping[str, Any]:
    return freeze(_second_order_uncached(z, dict(cfg_items), l_max=l_max, e_cut=e_cut, frozen=frozen,
                                         relativistic=relativistic, state=None))


def second_order(z: int, config: dict[str, tuple[int, int]], l_max: int = 4, e_cut: float = 40.0, frozen: float = 5.0,
                 relativistic: bool = False, state: dict[str, Any] | None = None) -> dict[str, Any]:
    """E_field + E2 for the configuration {subshell: (up, down)}."""
    if state is None:
        cfg_items = tuple((str(k), (int(v[0]), int(v[1]))) for k, v in config.items())
        return dict(_second_order_cached(int(z), cfg_items, int(l_max), float(e_cut), float(frozen),
                                         bool(relativistic)))
    return _second_order_uncached(z, config, l_max=l_max, e_cut=e_cut, frozen=frozen, relativistic=relativistic,
                                  state=state)


def _second_order_direct(z: int, config: dict[str, tuple[int, int]], l_max: int, e_cut: float,
                         frozen: float, relativistic: bool,
                         state: dict[str, Any] | None) -> dict[str, Any]:
    """Reference MP2 calculation without spin-paired, multipole, or (s, m) block selection rules."""
    st = state or X.solve(z, config, relativistic=relativistic)
    shells = X.parse(config)
    nrad = {}                                    # how many radial subshells of each l the configuration has
    for n, l, *_ in shells:
        nrad[l] = nrad.get(l, 0) + 1
    occ_so = []                                  # (radial key, l, m, s, e)
    radial: dict[tuple, np.ndarray] = {}
    for (l, s), lst in st["occ"].items():
        e_l, P_l = _fock(st, l, s)
        for n, q in lst:
            idx = n - l - 1
            eps = float(e_l[idx])
            if eps < -frozen:
                continue
            key = ("o", l, s, idx)
            radial[key] = P_l[idx]
            for m in range(l, l - int(round(q)), -1):
                occ_so.append((key, l, m, s, eps))
    vir_so = []
    for l in range(l_max + 1):
        for s in (0, 1):
            e_l, P_l = _fock(st, l, s)
            for idx in range(nrad.get(l, 0), len(e_l)):
                if e_l[idx] > e_cut:
                    break
                key = ("v", l, s, idx)
                radial[key] = P_l[idx]
                for m in range(-l, l + 1):
                    vir_so.append((key, l, m, s, float(e_l[idx])))
    if len(occ_so) < 2:
        return {"E": st["E"], "E2": 0.0, "E_field": st["E"], "n_occ": len(occ_so), "n_virtual": len(vir_so)}
    b = st["basis"]
    okeys = sorted({o[0] for o in occ_so})
    vkeys = sorted({v[0] for v in vir_so})
    pidx = {(i, a): n for n, (i, a) in enumerate((i, a) for i in okeys for a in vkeys)}
    rho = np.array([radial[i] * radial[a] for i in okeys for a in vkeys])
    kmax = 2 * l_max
    R = {}
    for k in range(kmax + 1):
        Yk = X._yk(b, rho, k)
        R[k] = (rho * b.w) @ Yk.T
    nv = len(vir_so)
    vm = np.array([v[2] for v in vir_so])
    ve = np.array([v[4] for v in vir_so])
    # c^k(a, i) over a for each occupied i; c^k(j, b) over b for each occupied j
    cA = {}
    cB = {}
    for I, (ki, li, mi, si, _) in enumerate(occ_so):
        for k in range(kmax + 1):
            cA[I, k] = np.array([gaunt(v[1], v[2], k, li, mi) if v[3] == si else 0.0 for v in vir_so])
            cB[I, k] = np.array([gaunt(li, mi, k, v[1], v[2]) if v[3] == si else 0.0 for v in vir_so])
    pi_of = {I: np.array([pidx[(occ_so[I][0], v[0])] for v in vir_so]) for I in range(len(occ_so))}
    msum = vm[:, None] + vm[None, :]
    e2 = 0.0
    for I in range(len(occ_so)):
        for Jn in range(I + 1, len(occ_so)):
            T = np.zeros((nv, nv))
            for k in range(kmax + 1):
                if not cA[I, k].any() or not cB[Jn, k].any():
                    continue
                T += np.outer(cA[I, k], cB[Jn, k]) * R[k][np.ix_(pi_of[I], pi_of[Jn])]
            T *= (msum == occ_so[I][2] + occ_so[Jn][2])
            A = T - T.T
            D = ve[:, None] + ve[None, :] - occ_so[I][4] - occ_so[Jn][4]
            e2 -= 0.5 * float(np.sum(A * A / D))
    return {"E": st["E"] + e2, "E2": e2, "E_field": st["E"], "n_occ": len(occ_so), "n_virtual": nv}


def _second_order_uncached(z: int, config: dict[str, tuple[int, int]], l_max: int, e_cut: float,
                           frozen: float, relativistic: bool,
                           state: dict[str, Any] | None) -> dict[str, Any]:
    st = state or X.solve(z, config, relativistic=relativistic)
    shells = X.parse(config)
    nrad: dict[int, int] = {}                    # how many radial subshells of each l the configuration has
    for n, l, *_ in shells:
        nrad[l] = nrad.get(l, 0) + 1
    occ_ls = sorted({k[0] for k in st["occ"]})
    fock_dict = st.get("fock", {})
    spin_paired = (
        all(st["occ"].get((l, 0)) == st["occ"].get((l, 1)) for l in occ_ls)
        and (not fock_dict or all(
            ((l, 0) not in fock_dict and (l, 1) not in fock_dict)
            or ((l, 0) in fock_dict and (l, 1) in fock_dict and np.array_equal(fock_dict[(l, 0)], fock_dict[(l, 1)]))
            for l in range(l_max + 1)
        ))
    )
    fock_cache: dict[tuple[int, int], tuple[np.ndarray, np.ndarray]] = {}

    def get_fock(l: int, s: int) -> tuple[np.ndarray, np.ndarray]:
        key = (l, 0) if spin_paired else (l, s)
        res = fock_cache.get(key)
        if res is None:
            res = _fock(st, l, key[1])
            fock_cache[key] = res
        return res

    occ_so = []                                  # (radial key, l, m, s, e)
    radial: dict[tuple, np.ndarray] = {}
    for (l, s), lst in st["occ"].items():
        e_l, P_l = get_fock(l, s)
        for n, q in lst:
            idx = n - l - 1
            eps = float(e_l[idx])
            if eps < -frozen:
                continue
            key = ("o", l, s, idx)
            radial[key] = P_l[idx]
            for m in range(l, l - int(round(q)), -1):
                occ_so.append((key, l, m, s, eps))
    vir_so = []
    for l in range(l_max + 1):
        for s in (0, 1):
            e_l, P_l = get_fock(l, s)
            for idx in range(nrad.get(l, 0), len(e_l)):
                if e_l[idx] > e_cut:
                    break
                key = ("v", l, s, idx)
                radial[key] = P_l[idx]
                for m in range(-l, l + 1):
                    vir_so.append((key, l, m, s, float(e_l[idx])))
    if len(occ_so) < 2:
        return {"E": st["E"], "E2": 0.0, "E_field": st["E"], "n_occ": len(occ_so), "n_virtual": len(vir_so)}
    b = st["basis"]
    okeys = sorted({o[0] for o in occ_so})
    vkeys = sorted({v[0] for v in vir_so})
    kmax = 2 * l_max
    pidx_by_k: dict[int, dict[tuple[tuple, tuple], int]] = {}
    R: dict[int, np.ndarray] = {}
    for k in range(kmax + 1):
        pairs_k = [(i, a) for i in okeys for a in vkeys
                   if i[2] == a[2] and abs(i[1] - a[1]) <= k <= i[1] + a[1] and (i[1] + a[1] + k) % 2 == 0]
        if not pairs_k:
            continue
        pidx_by_k[k] = {p: n for n, p in enumerate(pairs_k)}
        rho_k = np.array([radial[i] * radial[a] for i, a in pairs_k])
        Yk = X._yk(b, rho_k, k)
        R[k] = (rho_k * b.w) @ Yk.T
    nv = len(vir_so)
    # Group virtual spin-orbitals by (s, m) so the m-selection rule reduces every pair to tiny blocks.
    vir_by_sm: dict[tuple[int, int], list[tuple[tuple, int, int, int, float]]] = {}
    for v in vir_so:
        vir_by_sm.setdefault((v[3], v[2]), []).append(v)
    ve_sm = {sm: np.array([v[4] for v in vs]) for sm, vs in vir_by_sm.items()}
    ms_by_s = {s: sorted({m for (vs, m) in vir_by_sm if vs == s}) for s in (0, 1)}

    cA_blk: dict[tuple[int, int, int], tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
    cB_blk: dict[tuple[int, int, int], tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
    for I, (ki, li, mi, si, _) in enumerate(occ_so):
        for k, pk in pidx_by_k.items():
            for m in ms_by_s[si]:
                vs = vir_by_sm[(si, m)]
                posA, gA, pA = [], [], []
                posB, gB, pB = [], [], []
                for pos, v in enumerate(vs):
                    p = pk.get((ki, v[0]))
                    if p is None:
                        continue
                    ga = gaunt(v[1], m, k, li, mi)
                    if ga != 0.0:
                        posA.append(pos)
                        gA.append(ga)
                        pA.append(p)
                    gb = gaunt(li, mi, k, v[1], m)
                    if gb != 0.0:
                        posB.append(pos)
                        gB.append(gb)
                        pB.append(p)
                if posA:
                    cA_blk[I, k, m] = (np.array(posA, dtype=np.int64), np.array(gA), np.array(pA, dtype=np.int64))
                if posB:
                    cB_blk[I, k, m] = (np.array(posB, dtype=np.int64), np.array(gB), np.array(pB, dtype=np.int64))

    def build_T(I: int, J: int, ma: int, mb: int, shape: tuple[int, int]) -> np.ndarray:
        T = np.zeros(shape)
        for k, Rk in R.items():
            a = cA_blk.get((I, k, ma))
            if a is None:
                continue
            bv = cB_blk.get((J, k, mb))
            if bv is None:
                continue
            posA, gA, pA = a
            posB, gB, pB = bv
            T[np.ix_(posA, posB)] += np.outer(gA, gB) * Rk[np.ix_(pA, pB)]
        return T

    e2 = 0.0
    for I in range(len(occ_so)):
        _, _, mi, si, ei = occ_so[I]
        for Jn in range(I + 1, len(occ_so)):
            _, _, mj, sj, ej = occ_so[Jn]
            mtot = mi + mj
            if si != sj:
                for ma in ms_by_s[si]:
                    mb = mtot - ma
                    if (sj, mb) not in vir_by_sm:
                        continue
                    va, vb = ve_sm[(si, ma)], ve_sm[(sj, mb)]
                    T = build_T(I, Jn, ma, mb, (len(va), len(vb)))
                    D = va[:, None] + vb[None, :] - ei - ej
                    e2 -= float(np.sum(T * T / D))
            else:
                for ma in ms_by_s[si]:
                    mb = mtot - ma
                    if mb < ma or (si, mb) not in vir_by_sm:
                        continue
                    va, vb = ve_sm[(si, ma)], ve_sm[(si, mb)]
                    D = va[:, None] + vb[None, :] - ei - ej
                    if ma == mb:
                        T = build_T(I, Jn, ma, ma, (len(va), len(va)))
                        A = T - T.T
                        e2 -= 0.5 * float(np.sum(A * A / D))
                    else:
                        Tab = build_T(I, Jn, ma, mb, (len(va), len(vb)))
                        Tba = build_T(I, Jn, mb, ma, (len(vb), len(va)))
                        A = Tab - Tba.T
                        e2 -= float(np.sum(A * A / D))
    return {"E": st["E"] + e2, "E2": e2, "E_field": st["E"], "n_occ": len(occ_so), "n_virtual": nv}


def ionization(z: int, config: dict[str, tuple[float, float]], config_ion: dict[str, tuple[float, float]],
               **kw: Any) -> tuple[float, float]:
    """(with E2, field only) energy to remove the electron config has and config_ion lacks, in eV (run 2344)."""
    a, b = second_order(z, config, **kw), second_order(z, config_ion, **kw)
    return (b["E"] - a["E"]) * X.HARTREE_EV, (b["E_field"] - a["E_field"]) * X.HARTREE_EV


def move_energy(z: int, **kw: Any) -> dict[str, Any]:
    """The outlier's move (observer.atoms.valence.configs) with second-order correlation on the exact-exchange field (run 2344):
    the change in eV with E2 and with the field only; the engine moves the electron where the change is negative."""
    from physics.observer.atoms import valence
    built, moved = valence.configs(z)
    a, b = second_order(z, X.hund(built), **kw), second_order(z, X.hund(moved), **kw)
    d, df = (b["E"] - a["E"]) * X.HARTREE_EV, (b["E_field"] - a["E_field"]) * X.HARTREE_EV
    return {"z": z, "delta_eV": d, "delta_field_eV": df, "engine_moves": bool(d < 0),
            "measured_moves": valence.outlier_move(z)[3]}
