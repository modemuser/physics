"""D2: Rank, zero modes, and degeneracies of D1 tables + CRY-1626 baseline."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from common import ROOTS, BVEC, TL, OL, PN, L0, LB0, places, sub, inner
from physics import tick

def analyze(name, triples_dict):
    print(f"\nCandidate: {name}")
    for sec in ("e", "u", "d"):
        vals = triples_dict[sec]
        nz = sum(1 for x in vals if x != 0)
        zeros = sum(1 for x in vals if x == 0)
        distinct = len(set(vals))
        all_diff = (distinct == 3)
        full_rk = (nz == 3)
        print(f"  sector {sec}: values={vals} | rank={nz}, zeros={zeros}, distinct={distinct}, "
              f"rank3={full_rk}, 3_diff={all_diff}, realistic_shape={full_rk and all_diff}")

def main():
    print("=== D2: RANK, ZERO MODES, AND DEGENERACIES ===")
    # Evaluate exact structural diagnostics for all D1 tables + CRY-1626/1629 baselines
    analyze("M1-B1b (4-link 12 f^2) x C1/C2", {
        "e": (432, 432, 432),
        "u": (192, 192, 192),
        "d": (48, 48, 48),
    })
    analyze("M1-B9 (2,3,4-link k(k-1) f^2) x C8", {
        "e": (72, 216, 432),
        "u": (32, 96, 192),
        "d": (8, 24, 48),
    })
    analyze("M1-B1a (OL standard C4 on e^c / e) x C2", {
        "e": (238, 238, 238),
        "u": (-2, 22, 142), # quark colour split! Wait: 3 colours per copy -> copy 1,2,3 are identical across copies!
        "d": (-2, 70, 238),
    })
    # For M2-A6b x C1, compute exact t_h for places 1,2,3 with h={4,X}:
    ROOT_SET = set(ROOTS)
    BITS = {r: tick.bits(r) for r in ROOTS}
    FSUM = {r: tick.day_sum(r) for r in ROOTS}
    def th_val(a, b, h):
        lvL = [0]; lvR = [0]
        for t in range(120):
            lvL.append(lvL[-1] - BITS[a][t % 30])
            lvR.append(lvR[-1] - BITS[b][t % 30])
        fh = abs(FSUM[h])
        return next(t for t in range(1, 121) if abs(lvL[t] - lvR[t]) >= fh)
    res_c1 = {"e": [], "u": [], "d": []}
    for p in ("1", "2", "3"):
        for ch in ("e", "d"):
            vals = set()
            for h in list(L0.values()) + list(LB0.values()):
                if places(h) != ("4", "X"):
                    continue
                for a in ROOTS:
                    b = sub((0,)*8, tuple(x + y for x, y in zip(a, h)))
                    if b not in ROOT_SET:
                        continue
                    if ch == "e" and TL[a].kind == "L" and TL[b].kind == "e^c" and TL[h].kind == "L" and places(b) == (p,):
                        vals.add(th_val(a, b, h))
                    elif ch == "d" and TL[a].kind == "Q" and TL[b].kind == "d^c" and TL[h].kind == "L" and places(a) == (p,):
                        vals.add(th_val(a, b, h))
            res_c1[ch].append(sorted(vals)[0] if len(vals) == 1 else tuple(sorted(vals)))
    # For u on {1,2,3}: Q_i + u^c_j joins through pairs inside {1,2,3} ((1,2), (1,3), (2,3)):
    u_pairs = []
    for p_pair in (("2","3"), ("1","3"), ("1","2")):
        vals = set()
        h = LB0[p_pair]
        for a in ROOTS:
            b = sub((0,)*8, tuple(x + y for x, y in zip(a, h)))
            if b in ROOT_SET and TL[a].kind == "Q" and TL[b].kind == "u^c" and set(places(a)+places(b)).issubset({"1","2","3"}):
                vals.add(th_val(a, b, h))
        u_pairs.append(tuple(sorted(vals)))
    res_c1["u"] = u_pairs
    analyze("M2-A6b (discrete t_h^exact) x C1 ({1,2,3}; d split by colour, u over pairs)", {k: tuple(v) for k, v in res_c1.items()})
    analyze("CRY-1626/1629 root-amount baseline on C1 (r,r,0; h,h,h)", {
        "e": ("h", "h", "h"),
        "u": ("r", "r", 0),
        "d": ("h", "h", "h"),
    })

if __name__ == "__main__":
    main()
