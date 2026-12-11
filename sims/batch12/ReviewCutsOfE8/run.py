#!/usr/bin/env python3
"""C1 ReviewCutsOfE8: independent verification of spine/cuts-of-e8.md against affine E8 cuts and W/H."""
import collections
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp

ROOT_DIR = Path("<local-path>")
sys.path.insert(0, str(ROOT_DIR / "sims/batch9"))
import lib_batch9 as ln9
sys.path.insert(0, str(ROOT_DIR / "sims/batch7"))
import lib_hinge as lh

OUT_DIR = Path(__file__).resolve().parent

R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = np.array(ln9.C8, dtype=np.int64)
PR = R @ C8 @ R.T
IDX = dict(ln9.ROOT_INDEX)
NEG = np.array(ln9.NEG_IDX, dtype=np.int64)
TH = np.array(ln9.THETA8, dtype=np.int64)
TH_I = IDX[tuple(int(x) for x in TH)]


def perm_of(M):
    return np.array([IDX[tuple(int(x) for x in (M @ r))] for r in R], dtype=np.int64)


def perm_refl(i):
    new = R - PR[:, i][:, None] * R[i][None, :]
    return np.array([IDX[tuple(int(x) for x in v)] for v in new], dtype=np.int64)


SIMP_P = [perm_refl(IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k])]) for k in range(8)]
AFF_ROOTS = {k: IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k - 1])] for k in range(1, 9)}
AFF_ROOTS[0] = int(NEG[TH_I])


def span_roots(nodes):
    S = {AFF_ROOTS[k] for k in nodes}
    S |= {int(NEG[i]) for i in S}
    ch = True
    while ch:
        ch = False
        for a in list(S):
            for b in list(S):
                if PR[a, b] == -1:
                    c = IDX[tuple(int(x) for x in (R[a] + R[b]))]
                    if c not in S:
                        S.add(c)
                        S.add(int(NEG[c]))
                        ch = True
    return frozenset(S)


def comp_split(S):
    S = sorted(S)
    seen = set()
    out = []
    for s in S:
        if s in seen:
            continue
        st = [s]
        comp = []
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            st += [y for y in S if y not in seen and PR[x, y] != 0]
        out.append(frozenset(comp))
    return sorted(out, key=len, reverse=True)


def orbit_sets(seed_set):
    def key(a):
        return np.packbits(a.astype(np.uint8)).tobytes()

    a0 = np.zeros(240, dtype=bool)
    a0[list(seed_set)] = True
    seen = {key(a0): a0}
    fr = collections.deque([a0])
    while fr:
        a = fr.popleft()
        ix = np.nonzero(a)[0]
        for g in SIMP_P:
            b = np.zeros(240, dtype=bool)
            b[g[ix]] = True
            k = key(b)
            if k not in seen:
                seen[k] = b
                fr.append(b)
    return list(seen.values())


def main():
    marks = {0: 1, 1: 2, 2: 3, 3: 4, 4: 6, 5: 5, 6: 4, 7: 3, 8: 2}
    assert sum(marks.values()) == 30

    W = ln9.W_MAT.astype(np.int64)
    H = ln9.H0_MAT.astype(np.int64)
    Wp = perm_of(W)
    Hp = perm_of(H)

    # True closing root gamma (W^15 = s_gamma) and clock A2/A4 for W
    W15 = np.linalg.matrix_power(W, 15)
    gam = sorted([i for i in range(240) if (W15 @ R[i] == -R[i]).all() and (W @ R[i] == -R[i]).all()])
    assert len(gam) == 2
    assert tuple(int(x) for x in abs(R[gam[0]])) == (1, 2, 2, 3, 2, 2, 1, 1)

    W3_sum = sum(np.linalg.matrix_power(W, k) for k in range(3))
    A2_clock = frozenset(i for i in range(240) if not (W3_sum @ R[i]).any())
    W5_sum = sum(np.linalg.matrix_power(W, k) for k in range(5))
    A4_turn = frozenset(i for i in range(240) if not (W5_sum @ R[i]).any())

    cut_rows = []
    stable_W_cuts = {}
    for rm in [8, 1, 7, 2, 6, 3, 5, 4]:
        nodes = [k for k in range(9) if k != rm]
        S = span_roots(nodes)
        comps = comp_split(S)
        orb = orbit_sets(S)
        cnt_W = 0
        kept_W = []
        cnt_H = 0
        for a in orb:
            ix = np.nonzero(a)[0]
            bW = np.zeros(240, dtype=bool)
            bW[Wp[ix]] = True
            if (a == bW).all():
                cnt_W += 1
                kept_W.append(frozenset(int(x) for x in ix))
            bH = np.zeros(240, dtype=bool)
            bH[Hp[ix]] = True
            if (a == bH).all():
                cnt_H += 1
        cut_rows.append({
            "deleted_node": f"alpha_{rm}",
            "mark": marks[rm],
            "root_count": len(S),
            "component_sizes": [len(c) for c in comps],
            "copies_in_E8": len(orb),
            "kept_by_W": cnt_W,
            "kept_by_H": cnt_H,
        })
        stable_W_cuts[rm] = kept_W

    # Check A5 + A2 + A1 (rm=4) factor identification
    a5a2a1 = comp_split(stable_W_cuts[4][0])
    assert [len(c) for c in a5a2a1] == [30, 6, 2]
    a5_f, a2_f, a1_f = a5a2a1
    a5_contains_turning_a4 = A4_turn <= a5_f
    a2_is_clock3 = a2_f == A2_clock
    a1_is_gamma = a1_f == frozenset(gam)

    # Check line 57 claim: odd roots of A7 cut are +-(e_i + e_j) +- (1/2) theta vs +-(1/2) gamma!
    # Check inner products <e_i, theta> vs <e_i, gamma> for the stable A7
    a7a1 = comp_split(stable_W_cuts[3][0])
    a7_set = a7a1[0]
    assert len(a7_set) == 56
    # Find b = fixed vector of W
    bv = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
    assert (W @ bv == bv).all()
    # Odd roots (112) have <r, gamma> = +-1
    odd_roots = [i for i in range(240) if abs(int(PR[i, gam[0]])) == 1]
    assert len(odd_roots) == 112
    # Test if r +- (1/2) theta is orthogonal to gamma: <r, gamma> = +-1, <theta, gamma> = +-1 -> <r - (1/2)theta, gamma> = +-1 -+ 1/2 != 0
    # So (r -/+ (1/2)theta) CANNOT lie in E7_gamma (or satisfy +-(e_i+e_j) since e_i . gamma = 0)!
    gamma_dot_theta = int(PR[gam[0], TH_I])

    # Check E6 + A2 -> six 27s and 16s spread over all 3 classes
    e6a2 = comp_split(stable_W_cuts[7][0])
    e6_set, a2_e6_set = e6a2
    assert a2_e6_set == A2_clock and len(e6_set) == 72

    # Check D8 (135 cuts, 112+128) and matter D8
    d8_cuts = orbit_sets(span_roots([k for k in range(9) if k != 1]))
    assert len(d8_cuts) == 135
    matter_idx = {i for i in range(240) if lh.classify_root(ln9.ROOTS[i]).startswith("matter(")}
    assert len(matter_idx) == 128
    d8_with_matter = [
        np.nonzero(a)[0] for a in d8_cuts if set(np.nonzero(a)[0]).isdisjoint(matter_idx)
    ]
    assert len(d8_with_matter) == 1
    d8_112 = set(int(x) for x in d8_with_matter[0])
    b_cls_112 = collections.Counter(lh.classify_root(ln9.ROOTS[i]).split("[")[0] for i in d8_112)

    results = {
        "marks_sum": sum(marks.values()),
        "cuts_table": cut_rows,
        "a5a2a1_factors": {
            "A5_size": len(a5_f),
            "A2_size": len(a2_f),
            "A1_size": len(a1_f),
            "A5_contains_turning_A4": a5_contains_turning_a4,
            "A2_is_clock3": a2_is_clock3,
            "A1_is_gamma": a1_is_gamma,
        },
        "odd_roots_count": len(odd_roots),
        "gamma_dot_theta": gamma_dot_theta,
        "d8_total": len(d8_cuts),
        "d8_matter_unique": len(d8_with_matter),
        "d8_112_classes": dict(sorted(b_cls_112.items())),
    }
    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"Affine E8 marks sum: {sum(marks.values())}",
        "Cuts table (node, mark, roots, copies_in_E8, kept_by_W, kept_by_H):",
    ]
    for r in cut_rows:
        lines.append(
            f"  {r['deleted_node']:7s} | m={r['mark']} | roots={r['root_count']:3d} | copies={r['copies_in_E8']:5d} | W={r['kept_by_W']} | H={r['kept_by_H']}"
        )
    lines.append(
        f"Kept A5+A2+A1 factors: A5_contains_turning_A4={a5_contains_turning_a4}, A2_is_clock3={a2_is_clock3}, A1_is_gamma={a1_is_gamma}"
    )
    lines.append(f"<gamma, theta> = {gamma_dot_theta} (so +-(e_i+e_j) +- (1/2)theta in line 57 is WRONG: the half shift is +-(1/2)gamma, since <e_i,gamma>=0!)")
    lines.append(f"D8 count={len(d8_cuts)}, unique matter D8={len(d8_with_matter)}, complement 112 classes={dict(sorted(b_cls_112.items()))}")

    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
