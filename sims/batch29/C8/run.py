"""C8: Exhaustive search over generations as bodies of different size against PDG guide."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import itertools
from fractions import Fraction as Fr
from common import ROOTS, BVEC, TL, OLD, OL, CHI_LIST, inner, load_pdg_guide

def main():
    print("=== C8: GENERATIONS AS BODIES OF DIFFERENT SIZE (PDG AS GUIDE, NOT A RESULT) ===")
    pdg = load_pdg_guide()
    print("PDG guide (MeV) from sims/run1926/pdg/*.json:")
    for k in ["e", "mu", "tau", "u", "c", "t", "d", "s", "b"]:
        print(f"  {k}: {pdg[k]['MeV']} MeV ({pdg[k]['text']} {pdg[k]['unit']})")
    pdg_mev = {k: v["MeV"] for k, v in pdg.items()}

    # Verify the 9 PDG inequalities
    def check_9(vals):
        # vals = dict for e, mu, tau, u, c, t, d, s, b
        ineqs = [
            ("e < mu",  vals["e"] < vals["mu"]),
            ("mu < tau", vals["mu"] < vals["tau"]),
            ("u < c",   vals["u"] < vals["c"]),
            ("c < t",   vals["c"] < vals["t"]),
            ("d < s",   vals["d"] < vals["s"]),
            ("s < b",   vals["s"] < vals["b"]),
            ("u < d",   vals["u"] < vals["d"]),
            ("c > s",   vals["c"] > vals["s"]),
            ("t > b",   vals["t"] > vals["b"]),
        ]
        score = sum(1 for _, ok in ineqs if ok)
        return score, [name for name, ok in ineqs if not ok]

    print("PDG guide checks out:", check_9(pdg_mev))

    # 1. Body types from B9 (n = 2, 3, 4 links on E10, E11, E12):
    #    For a single root of kind k with day sum f:
    #    B1/B9 link m^2 = n*(n-1)*f^2 -> {2: 2*f^2, 3: 6*f^2, 4: 12*f^2}
    #    E_{n+8} total squared norm = 2*n^2 - n*(n-1)*f^2
    #    Also A8 k-subsets of {chi_1..chi_5} for k in 1..5: |S_k|^2 = k*(k+1) (or link m^2 on n links of S_k: (6k)^2 * n(n-1))
    # Kind representatives in TL (abs(f) per kind; note Q and L have 2 T3/charge or f values):
    # Check exact abs(f) for each TL kind:
    tl_f_opts = {}
    for k in ["e^c", "u^c", "d^c", "L", "Q"]:
        vals = sorted(set(abs(inner(r, BVEC)) for r in ROOTS if TL[r].kind == k))
        tl_f_opts[k] = vals
    print("\nTL |f| values by kind:", tl_f_opts)

    # Search 1: Uniform body-size assignment across sectors:
    # For each sector s in {e, u, d}, choose a fixed TL kind choice for sector s:
    #   e in {e^c (6), L (1,3)}, u in {u^c (4), Q (1,3,5)}, d in {d^c (2,4), Q (1,3,5)}
    # and assign distinct body types b_1, b_2, b_3 in {2-link, 3-link, 4-link} (or any 3 of A8 k=1..5) to generations 1, 2, 3 uniformly!
    link_scales = {"2-link (E10)": 2, "3-link (E11)": 6, "4-link (E12)": 12}
    a8_scales = {f"A8_k{k}": k*(k+1) for k in range(1, 6)}

    print("\n1. Uniform body-type assignment (same body type per generation across e, u, d; m^2 = scale * f^2):")
    best_uniform = []
    kind_choices_e = [("e^c", 6), ("L_1", 1), ("L_3", 3)]
    kind_choices_u = [("u^c", 4), ("Q_1", 1), ("Q_3", 3), ("Q_5", 5)]
    kind_choices_d = [("d^c_2", 2), ("d^c_4", 4), ("Q_1", 1), ("Q_3", 3), ("Q_5", 5)]

    for scale_family_name, scales in [("B9 links (2,3,4)", link_scales), ("A8 k-subsets (k=1..5)", a8_scales)]:
        best_s = -1
        best_cases = []
        for b1, b2, b3 in itertools.permutations(scales.keys(), 3):
            sc = (scales[b1], scales[b2], scales[b3])
            for ek, ef in kind_choices_e:
                for uk, uf in kind_choices_u:
                    for dk, df in kind_choices_d:
                        vals = {
                            "e": sc[0]*ef*ef, "mu": sc[1]*ef*ef, "tau": sc[2]*ef*ef,
                            "u": sc[0]*uf*uf, "c": sc[1]*uf*uf, "t": sc[2]*uf*uf,
                            "d": sc[0]*df*df, "s": sc[1]*df*df, "b": sc[2]*df*df,
                        }
                        score, failed = check_9(vals)
                        if score > best_s:
                            best_s = score
                            best_cases = [((b1,b2,b3), (ek,uk,dk), failed, vals)]
                        elif score == best_s and len(best_cases) < 5:
                            best_cases.append(((b1,b2,b3), (ek,uk,dk), failed, vals))
        print(f"  {scale_family_name}: best uniform score = {best_s}/9 (sample failed={best_cases[0][2]})")
        for b_ord, k_ord, fail, v in best_cases[:3]:
            print(f"    bodies={b_ord}, kinds={k_ord}, failed={fail}, m^2(e,mu,tau;u,c,t;d,s,b)="
                  f"({v['e']},{v['mu']},{v['tau']}; {v['u']},{v['c']},{v['t']}; {v['d']},{v['s']},{v['b']})")

    # Search 2: What if generation k uses DIFFERENT chiralities/roots (L vs R, or raw OL copy k on n links)?
    # Check raw OL copies (where f steps by 1 per copy!) on 2, 3, 4 links or same link count!
    print("\n2. Search with per-sector/per-gen choice across {2,3,4} links & TL chiralities {L,R}:")
    # Also test: raw OL copies (1,2,3) on 4 links vs (2,3,4) links:
    # Under raw OL, check f^2 for u, u^c, d, d^c, e, e^c across copies 1,2,3,4!
    ol_fs = {}
    for k in ["e", "e^c", "u", "u^c", "d", "d^c"]:
        ol_fs[k] = {g: sorted(set(abs(inner(r, BVEC)) for r in ROOTS if OL[r].kind == k and OL[r].generation == g)) for g in (1,2,3,4)}
    print("  raw OL |f| by copy 1..4:", ol_fs)

    # Check all permutations of (b_1, b_2, b_3) in {2,3,4} links INDEPENDENTLY for (e, u, d) sectors with fixed kind:
    best_ind = -1
    best_ind_cases = []
    for ek, ef in kind_choices_e:
        for uk, uf in kind_choices_u:
            for dk, df in kind_choices_d:
                for be in itertools.permutations(link_scales.keys(), 3):
                    for bu in itertools.permutations(link_scales.keys(), 3):
                        for bd in itertools.permutations(link_scales.keys(), 3):
                            vals = {
                                "e": link_scales[be[0]]*ef*ef, "mu": link_scales[be[1]]*ef*ef, "tau": link_scales[be[2]]*ef*ef,
                                "u": link_scales[bu[0]]*uf*uf, "c": link_scales[bu[1]]*uf*uf, "t": link_scales[bu[2]]*uf*uf,
                                "d": link_scales[bd[0]]*df*df, "s": link_scales[bd[1]]*df*df, "b": link_scales[bd[2]]*df*df,
                            }
                            score, failed = check_9(vals)
                            if score > best_ind:
                                best_ind = score
                                best_ind_cases = [(be, bu, bd, (ek,uk,dk), failed, vals)]
                            elif score == best_ind and len(best_ind_cases) < 5:
                                best_ind_cases.append((be, bu, bd, (ek,uk,dk), failed, vals))
    print(f"  Independent per-sector B9 link assignments (with fixed kind per sector): best score = {best_ind}/9")
    for be, bu, bd, k_ord, fail, v in best_ind_cases[:4]:
        print(f"    be={be}, bu={bu}, bd={bd}, kinds={k_ord}, failed={fail}, m^2=({v['e']},{v['mu']},{v['tau']}; {v['u']},{v['c']},{v['t']}; {v['d']},{v['s']},{v['b']})")

    # Search 3: Check ALL 3-subsets of B1 m^2 values = {0, 12, 48, 108, 192, 300, 432} (or E12 values, or OL m^2 values)
    # Wait: if a sector picks 3 values from B1/B9 (e.g. from TL root pools: e={L1,L3,ec}->{12,108,432}, u={Q1,Q3,uc,Q5}->{12,108,192,300}, d={Q1,dc2,Q3,dc4,Q5}->{12,48,108,192,300}):
    u_pool = sorted(set(12*f*f for f in tl_f_opts["Q"] + tl_f_opts["u^c"]))
    d_pool = sorted(set(12*f*f for f in tl_f_opts["Q"] + tl_f_opts["d^c"]))
    e_pool = sorted(set(12*f*f for f in tl_f_opts["L"] + tl_f_opts["e^c"]))
    hits = 0
    sample_hits = []
    for e3 in itertools.combinations(e_pool, 3):
        for u3 in itertools.combinations(u_pool, 3):
            for d3 in itertools.combinations(d_pool, 3):
                vals = {"e":e3[0],"mu":e3[1],"tau":e3[2],"u":u3[0],"c":u3[1],"t":u3[2],"d":d3[0],"s":d3[1],"b":d3[2]}
                sc, _ = check_9(vals)
                if sc == 9:
                    hits += 1
                    if len(sample_hits) < 5:
                        sample_hits.append((e3, u3, d3))
    print(f"\n3. Unrestricted 3-subsets of TL B1 m^2 per sector achieving 9/9: count={hits}, samples={sample_hits}")

if __name__ == "__main__":
    main()
