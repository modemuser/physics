"""D1: The table of nine (best 2 mass candidates x best 2 threes + PDG guide)."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import math
import numpy as np
from fractions import Fraction as Fr
from common import (
    ROOTS, INDEX, BVEC, DAY, TL, OL, GN_MAT, OLD, PN, L0, LB0,
    places, act, sub, inner, inv_mat_int, load_pdg_guide
)
from physics import tick

E_SIMPLE = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
BITS = {r: tick.bits(r) for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}

def level_seq(r, T_max=120):
    g = BITS[r]
    lv = [0]
    for t in range(T_max):
        lv.append(lv[-1] - g[t % DAY])
    return lv

def discrete_th(a, b, h):
    lvL = level_seq(a, 120)
    lvR = level_seq(b, 120)
    fh = abs(FSUM[h])
    return next(t for t in range(1, 121) if abs(lvL[t] - lvR[t]) >= fh)

def main():
    print("=== D1: THE TABLE OF NINE ===")
    pdg = load_pdg_guide()

    # Best two threes:
    # Three 1 = C1: places {'1','2','3'} off {'4','X'} (pairs in three: ('1','2'), ('1','3'), ('2','3'))
    # Three 2 = C2: OLD copies 1, 2, 3 (tens at '1','2','3', five-bars at ('1','X'), ('2','X'), ('3','X'))

    # Best two mass candidates from ATLAS-OF-MASS:
    # M1 = Link body m^2 (B1b fixed 4-link 12*f^2, B1a standard C4 on OL, and B9 2,3,4-link n*(n-1)*f^2)
    # M2 = Discrete first-crossing t_h^{exact} (A6b)

    # Compute M1 values cleanly from ROOTS:
    f_tl = {
        "e": abs(FSUM[next(r for r in ROOTS if TL[r].kind == "e^c")]),
        "u": abs(FSUM[next(r for r in ROOTS if TL[r].kind == "u^c")]),
        "d": abs(FSUM[next(r for r in ROOTS if TL[r].kind == "d^c")]),
        "L": abs(FSUM[next(r for r in ROOTS if TL[r].kind == "L")]),
        "Q": abs(FSUM[next(r for r in ROOTS if TL[r].kind == "Q")]),
    }
    print("TL |f| by kind:", f_tl)
    # B1b (4 links): m^2 = 12 * f^2 -> (m^2) on (e^c, u^c, d^c)
    b1b_ec, b1b_uc, b1b_dc = [12 * f_tl[k]**2 for k in ("e", "u", "d")]
    print(f"\n[Pair 1: M1-B1b (4 links) x C1 / C2] m^2:")
    print(f"  (e, mu, tau) = ({b1b_ec}, {b1b_ec}, {b1b_ec})")
    print(f"  (u, c, t)    = ({b1b_uc}, {b1b_uc}, {b1b_uc})")
    print(f"  (d, s, b)    = ({b1b_dc}, {b1b_dc}, {b1b_dc})")
    print(f"  ratios sqrt(m^2) within each kind = 1 : 1 : 1; u/d = {math.sqrt(b1b_uc/b1b_dc):.6f}, e/d = {math.sqrt(b1b_ec/b1b_dc):.6f}")

    # B9 (2, 3, 4 links):
    b9_e = [n*(n-1)*(f_tl["e"]**2) for n in (2,3,4)]
    b9_u = [n*(n-1)*(f_tl["u"]**2) for n in (2,3,4)]
    b9_d = [n*(n-1)*(f_tl["d"]**2) for n in (2,3,4)]
    print(f"\n[Pair 1b: M1-B9 (2,3,4 links) x C8(1,2,3)] m^2:")
    print(f"  (e, mu, tau) = {tuple(b9_e)} -> sqrt ratios 1 : {math.sqrt(b9_e[1]/b9_e[0]):.6f} : {math.sqrt(b9_e[2]/b9_e[0]):.6f}")
    print(f"  (u, c, t)    = {tuple(b9_u)} -> sqrt ratios 1 : {math.sqrt(b9_u[1]/b9_u[0]):.6f} : {math.sqrt(b9_u[2]/b9_u[0]):.6f}")
    print(f"  (d, s, b)    = {tuple(b9_d)} -> sqrt ratios 1 : {math.sqrt(b9_d[1]/b9_d[0]):.6f} : {math.sqrt(b9_d[2]/b9_d[0]):.6f}")

    # B1a (standard C4 = s7 s8 s0 on OL copies 1,2,3)
    def refl_mat(root):
        cols = [sub(E_SIMPLE[k], tuple(inner(E_SIMPLE[k], root)*x for x in root)) for k in range(8)]
        return np.array(cols, dtype=np.int64).T
    from common import THETA, neg
    C4_std = refl_mat(E_SIMPLE[6]) @ refl_mat(E_SIMPLE[7]) @ refl_mat(neg(THETA))
    def c4_m2(r):
        fs = [FSUM[r]]
        cur = r
        for _ in range(3):
            cur = act(C4_std, cur)
            fs.append(FSUM[cur])
        return sum(fs)**2 - sum(f*f for f in fs)
    # Wait: in OLD (via gN), C4_std acts directly on OLD roots (act(GN_MAT, r)), OR standard OL C4 on OL! Let's print OL C4!
    ol_b1a = {}
    for k in ("e^c", "e", "u^c", "u", "d^c", "d"):
        ol_b1a[k] = {g: sorted(set(c4_m2(r) for r in ROOTS if OL[r].kind == k and OL[r].generation == g)) for g in (1,2,3)}
    print(f"\n[Pair 1c: M1-B1a (standard C4 on raw OL) x C2(copies 1,2,3)] m^2:")
    for k, d_g in ol_b1a.items():
        print(f"  OL {k:4s}: copy 1..3 = {d_g}")

    # M2 = A6b discrete t_h^{exact}:
    # On C1: joined by h on ('4','X') -> gen in ('1','2','3')!
    # Also on C2: OLD copies 1,2,3 where Q_i joins u^c_j? Wait: in OLD, Q_i at place i joins u^c_i via nothing diagonal,
    # Wait: for A6b, e_i joins e^c_j, Q_i joins d^c_{jk} or d^c_{iX} via h! Let's enumerate all triples (ch, L_places, R_places, h_places, th)!
    ROOT_SET = set(ROOTS)
    m2_c1 = {"e": {}, "d": {}, "u": {}}
    m2_c2 = {"e": {}, "d": {}, "u": {}}
    for h in list(L0.values()) + list(LB0.values()):
        for a in ROOTS:
            b = sub((0,)*8, tuple(x + y for x, y in zip(a, h)))
            if b not in ROOT_SET:
                continue
            ka, kb, kh = TL[a].kind, TL[b].kind, TL[h].kind
            ch = None
            if ka == "L" and kb == "e^c" and kh == "L": ch = "e"
            elif ka == "Q" and kb == "d^c" and kh == "L": ch = "d"
            elif ka == "Q" and kb == "u^c" and kh == "Lbar": ch = "u"
            if ch is None:
                continue
            th = discrete_th(a, b, h)
            # C1: h on ('4','X'), and the 3 ten places in ('1','2','3')
            if places(h) == ("4", "X"):
                # Identify ten place in ('1','2','3'):
                tp = places(b)[0] if ch == "e" else places(a)[0]
                m2_c1[ch].setdefault(tp, set()).add(th)
            # C2: OLD copies 1..3 in both a and b (same copy? Wait: check all a, b with OLD gen in {1,2,3}!)
            ga, gb = OLD[a].generation, OLD[b].generation
            if ga in (1, 2, 3) and gb in (1, 2, 3):
                m2_c2[ch].setdefault((ga, gb), set()).add(th)

    print("\n[Pair 2: M2-A6b (discrete t_h^exact) x C1 ({1,2,3} off {4,X})]:")
    for ch in ("e", "u", "d"):
        print(f"  channel {ch} (via h={{4,X}}): -> { {p: sorted(m2_c1[ch].get(p, [])) for p in sorted(m2_c1[ch].keys())} }")
    # Also u-channel off-diagonal pairs inside {1,2,3} (h in {('2','3'),('1','3'),('1','2')}):
    u_3pairs = {}
    for h_p in (("2","3"), ("1","3"), ("1","2")):
        h = LB0[h_p]
        ths = set()
        for a in ROOTS:
            b = sub((0,)*8, tuple(x + y for x, y in zip(a, h)))
            if b in ROOT_SET and TL[a].kind == "Q" and TL[b].kind == "u^c" and set(places(a)+places(b)).issubset({"1","2","3"}):
                ths.add(discrete_th(a, b, h))
        u_3pairs[h_p] = sorted(ths)
    print(f"  channel u (inside {{1,2,3}} pairs): {u_3pairs}")

    print("\n[Pair 3: M2-A6b (discrete t_h^exact) x C2 (OLD copies 1,2,3)]:")
    for ch in ("e", "u", "d"):
        print(f"  channel {ch} (copy_L, copy_R) -> t_h: { {k: sorted(v) for k, v in sorted(m2_c2[ch].items())} }")

    # PDG guide table & ratios (from repo files, guide, not a result)
    print("\n=== PDG GUIDE (sims/run1926/pdg/*.json — GUIDE, NOT A RESULT) ===")
    for grp, ks in [("leptons (MeV)", ("e", "mu", "tau")), ("up-type (MeV)", ("u", "c", "t")), ("down-type (MeV)", ("d", "s", "b"))]:
        v0, v1, v2 = [pdg[k]["MeV"] for k in ks]
        print(f"  {grp:16s}: ({v0:.6g}, {v1:.6g}, {v2:.6g}) | ratios to gen 1 = (1, {v1/v0:.6g}, {v2/v0:.6g})")
    print(f"  cross-isospin ratios (guide): u/d = {pdg['u']['MeV']/pdg['d']['MeV']:.6g}, "
          f"c/s = {pdg['c']['MeV']/pdg['s']['MeV']:.6g}, t/b = {pdg['t']['MeV']/pdg['b']['MeV']:.6g}")

if __name__ == "__main__":
    main()
