#!/usr/bin/env python3
"""C2 ReviewTenObjects: independent verification of spine/ten-objects.md (CRY-1049, run 1851 sections 2d/2e/4)."""
import collections
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np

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
AFF = {k: IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k - 1])] for k in range(1, 9)}
AFF[0] = int(NEG[TH_I])


def span_roots(nodes):
    S = {AFF[k] for k in nodes}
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


def pr_chain(roots_sel, seed=1851):
    rng = np.random.RandomState(seed)
    while True:
        wg = rng.randint(1, 10**6, size=8).astype(np.int64)
        pos = [i for i in roots_sel if int(R[i] @ wg) > 0]
        if len(pos) != len(roots_sel) // 2:
            continue
        ps = set(pos)
        simple = [p for p in pos if not any(IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in ps for q in pos if q != p)]
        ends = [s for s in simple if sum(1 for t in simple if PR[s, t] == -1) == 1]
        ch = [ends[0]]
        while len(ch) < len(simple):
            ch.append([t for t in simple if PR[ch[-1], t] == -1 and t not in ch][0])
        return ch


def objects_of(chain):
    n1 = len(chain) + 1
    e = [sum((n1 - (k + 1)) * R[chain[k]] for k in range(n1 - 1))]
    for i in range(n1 - 1):
        e.append(e[-1] - n1 * R[chain[i]])
    return np.array(e, dtype=np.int64)


def cyc_list(sig):
    seen = set()
    out = []
    for i in range(len(sig)):
        if i in seen:
            continue
        c = [i]
        seen.add(i)
        j = sig[i]
        while j != i:
            c.append(j)
            seen.add(j)
            j = sig[j]
        out.append(c)
    return out


def main():
    W = ln9.W_MAT.astype(np.int64)
    H = ln9.H0_MAT.astype(np.int64)
    Wp = perm_of(W)
    Hp = perm_of(H)
    b = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
    assert (W @ b == b).all() and int(b @ C8 @ b) == 30

    # True closing root gamma
    W15 = np.linalg.matrix_power(W, 15)
    gam = sorted([i for i in range(240) if (W15 @ R[i] == -R[i]).all() and (W @ R[i] == -R[i]).all()])
    gam_pos = [i for i in gam if sum(int(x) for x in R[i]) > 0][0]
    assert tuple(int(x) for x in R[gam_pos]) == (1, 2, 2, 3, 2, 2, 1, 1)

    # Enumerate all 36 A7s in E7(gamma) by acting with E7(gamma) reflections on one A7
    E7g = [i for i in range(240) if PR[i, gam_pos] == 0]
    assert len(E7g) == 126
    E7_perms = [perm_refl(i) for i in E7g]

    # Seed A7: find unique W-stable A7+A1 first via W(E8) or A4+A4 / E7+A1
    # Actually node != 3 of affine E8 is an A7+A1; bfs over E8 for A7+A1 holding gamma
    a7a1_seed = span_roots([k for k in range(9) if k != 3])
    # Map seed to one whose A1 = {+-gamma}: BFS in W(E8) on all 4320 A7+A1 cuts
    def key(a):
        return np.packbits(a.astype(np.uint8)).tobytes()

    arr0 = np.zeros(240, dtype=bool)
    arr0[list(a7a1_seed)] = True
    seen = {key(arr0): arr0}
    fr = collections.deque([arr0])
    while fr:
        a = fr.popleft()
        ix = np.nonzero(a)[0]
        for g in SIMP_P:
            b_arr = np.zeros(240, dtype=bool)
            b_arr[g[ix]] = True
            k = key(b_arr)
            if k not in seen:
                seen[k] = b_arr
                fr.append(b_arr)
    assert len(seen) == 4320

    A7s_of_gamma = []
    for a in seen.values():
        ix = frozenset(int(x) for x in np.nonzero(a)[0])
        c1, c7 = sorted(comp_split(ix), key=len)
        if gam_pos in c1:
            A7s_of_gamma.append(c7)
    assert len(A7s_of_gamma) == 36

    act36 = [A7s_of_gamma.index(frozenset(int(Wp[x]) for x in A)) for A in A7s_of_gamma]
    cyc36 = sorted(len(c) for c in cyc_list(act36))
    assert cyc36 == [1, 5, 15, 15]
    A7_W = A7s_of_gamma[[i for i in range(36) if act36[i] == i][0]]

    Eo = objects_of(pr_chain(sorted(A7_W)))  # 8 * e_i
    sig = [[k for k in range(8) if (Eo[k] == W @ Eo[i]).all()][0] for i in range(8)]
    cs = cyc_list(sig)
    five = [c for c in cs if len(c) == 5][0]
    three = [c for c in cs if len(c) == 3][0]
    fp = [Fraction(int(x), 8) for x in (b @ C8 @ Eo.T)]
    if fp[five[0]] < 0:
        Eo = -Eo
        fp = [-x for x in fp]
    assert set(fp[i] for i in five) == {Fraction(3, 2)}
    assert set(fp[i] for i in three) == {Fraction(-5, 2)}
    # Check b = 4 N_5 (remember Eo rows are 8 * e_i, so N_5 = (1/8) * sum Eo[five], 4 N_5 = (1/2) * sum Eo[five])
    N5_scaled = sum(Eo[i] for i in five)
    b_eq_4N5 = bool((4 * N5_scaled == 8 * b).all())
    assert b_eq_4N5

    # Check odd roots: r = s(e_i + e_j) + (eps/2) * gamma vs theta
    # Verify exact match with gamma and failure with theta
    pos_dict = {i: ("F" if i in five else "T") for i in range(8)}
    C = R @ C8 @ Eo.T  # 240 x 8 (= 8 * <r, e_i>)
    LA = ln9.RA["labels"]
    dict_counts = collections.Counter()
    odd_gamma_ok = 0
    odd_theta_ok = 0
    for r in range(240):
        c = C[r].tolist()
        knd = LA[r]["kind"]
        lvl = int(PR[r, gam_pos])
        if r in gam:
            dict_counts[("gamma", knd)] += 1
        elif sorted(c) == [-8, 0, 0, 0, 0, 0, 0, 8]:
            ip, im = c.index(8), c.index(-8)
            tp = pos_dict[ip] + "->" + pos_dict[im]
            dict_counts[(f"step_{tp}", knd)] += 1
        elif sorted(c) == [-4] * 4 + [4] * 4:
            S = [i for i in range(8) if c[i] == 4]
            nf = sum(1 for i in S if pos_dict[i] == "F")
            dict_counts[(f"four_F{nf}_T{4-nf}", knd)] += 1
        else:
            s = 1 if sorted(c)[-1] == 6 else -1
            prs = [i for i in range(8) if abs(c[i]) == 6]
            tp = "".join(sorted(pos_dict[i] for i in prs))
            dict_counts[(f"odd_{tp}", knd)] += 1
            # Test r == s*(e_i + e_j) +- gamma/2 vs theta/2 (in 8* coords: 8*R[r] == s*(Eo[prs[0]]+Eo[prs[1]]) +- 4*R[gam_pos])
            e_sum = s * (Eo[prs[0]] + Eo[prs[1]])
            if any((8 * R[r] == e_sum + sg * 4 * R[gam_pos]).all() for sg in (1, -1)):
                odd_gamma_ok += 1
            if any((8 * R[r] == e_sum + sg * 4 * TH).all() for sg in (1, -1)):
                odd_theta_ok += 1

    assert odd_gamma_ok == 112 and odd_theta_ok == 0

    # 70 fours orbits on W = (5)(3)
    fours = [frozenset(S) for S in itertools.combinations(range(8), 4)]
    seenF = set()
    orb70 = []
    for S in fours:
        if S in seenF:
            continue
        o = []
        X = S
        while X not in o:
            o.append(X)
            X = frozenset(sig[i] for i in X)
        seenF |= set(o)
        orb70.append(len(o))
    orb70.sort()
    assert orb70 == [5, 5, 15, 15, 15, 15]

    # 10 objects: 20 + 20 + 200
    W5_sum = sum(np.linalg.matrix_power(W, k) for k in range(5))
    A4_turn = {i for i in range(240) if not (W5_sum @ R[i]).any()}
    # Check still A4 = steps inside 3-cycle? No, still A4 is orthogonal to turning A4
    A4_still = {i for i in range(240) if all(PR[i, j] == 0 for j in A4_turn)}
    # Check 20 + 20 + 200
    rest_200 = 240 - len(A4_turn) - len(A4_still)
    assert (len(A4_turn), len(A4_still), rest_200) == (20, 20, 200)

    # Reading B (H): A7_H and copy distribution
    a2_idx = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
    A7s_H = []
    for a in seen.values():
        ix = frozenset(int(x) for x in np.nonzero(a)[0])
        c1, c7 = sorted(comp_split(ix), key=len)
        if a2_idx in c1:
            A7s_H.append(c7)
    actH36 = [A7s_H.index(frozenset(int(Hp[x]) for x in A)) for A in A7s_H]
    cycH36 = sorted(len(c) for c in cyc_list(actH36))
    A7_H = A7s_H[[i for i in range(36) if actH36[i] == i][0]]
    EoH = objects_of(pr_chain(sorted(A7_H)))
    sigH = [[k for k in range(8) if (EoH[k] == H @ EoH[i]).all()][0] for i in range(8)]
    fiveH = [c for c in cyc_list(sigH) if len(c) == 5][0]
    threeH = [c for c in cyc_list(sigH) if len(c) == 3][0]
    CH = R @ C8 @ EoH.T
    posH = {i: ("F" if i in fiveH else "T") for i in range(8)}
    copy_of_H_types = collections.defaultdict(collections.Counter)
    for r in range(240):
        cp = lh.copy_of(ln9.ROOTS[r]) or 0
        c = CH[r].tolist()
        if r == a2_idx or r == int(NEG[a2_idx]):
            t = "alpha2"
        elif sorted(c) == [-8, 0, 0, 0, 0, 0, 0, 8]:
            t = "step_" + posH[c.index(8)] + "->" + posH[c.index(-8)]
        elif sorted(c) == [-4] * 4 + [4] * 4:
            nf = sum(1 for i in range(8) if c[i] == 4 and posH[i] == "F")
            t = f"four_F{nf}_T{4-nf}"
        else:
            prs = [i for i in range(8) if abs(c[i]) == 6]
            t = "odd_" + "".join(sorted(posH[i] for i in prs))
        copy_of_H_types[t][cp] += 1

    # Overlap between old sixteens and Frame A sixteens
    # In Frame A: 20 sixteens (k,j) of turning five vs still five; in Frame B: copies +-1..+-4
    # Quick exact check via old copy root sets and run1851 sixteens_A: compute A4t/A4s 5-objects
    # Build 5 turning objects and 5 still objects directly from Eo:
    # turning_5 = Eo[five] (shifted by -N_5/5); on roots PR gives same differences, or use run1851 formula 8 c'_a = 5 e_f - N_5
    N5 = sum(Eo[i] for i in five)
    cT8 = np.array([5 * Eo[f] - N5 for f in five], dtype=np.int64)  # 40 * c'_a
    max_overlap = 0
    for cp in (1, 2, 3, 4, -1, -2, -3, -4):
        B16 = {i for i in range(240) if lh.copy_of(ln9.ROOTS[i]) == cp}
        for k in range(5):
            others = [a for a in range(5) if a != k]
            for j in others:
                S16 = set()
                S16b = set()
                for i in range(240):
                    y = [Fraction(int(R[i] @ C8 @ cT8[a]), 40) for a in others]
                    m = sum(y) / 4
                    p = [v - m for v in y]
                    tgt = [Fraction(3, 4) if a == j else Fraction(-1, 4) for a in others]
                    if p == tgt:
                        S16.add(i)
                    if p == [-t for t in tgt]:
                        S16b.add(i)
                max_overlap = max(max_overlap, len(B16 & S16), len(B16 & S16b))

    results = {
        "A7s_in_E7_gamma": len(A7s_of_gamma),
        "W_orbits_on_36": cyc36,
        "b_pairings_five_three": [str(fp[five[0]]), str(fp[three[0]])],
        "b_eq_4N5": b_eq_4N5,
        "odd_roots_match_gamma": odd_gamma_ok,
        "odd_roots_match_theta": odd_theta_ok,
        "dictionary_counts": {f"{k[0]}|{k[1]}": v for k, v in sorted(dict_counts.items())},
        "ten_objects_partition": [len(A4_turn), len(A4_still), rest_200],
        "fours_70_W_orbits": orb70,
        "H_orbits_on_36_in_E7_alpha2": cycH36,
        "old_copies_in_H_A7_three_steps": dict(sorted(copy_of_H_types["step_T->T"].items())),
        "old_copies_by_H_A7_type": {k: dict(sorted(v.items())) for k, v in sorted(copy_of_H_types.items())},
        "max_overlap_old16_vs_frameA16": max_overlap,
    }
    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"36 A7s in E7_gamma: {len(A7s_of_gamma)}, W orbits: {cyc36}",
        f"b pairings: five={fp[five[0]]}, three={fp[three[0]]}, b == 4 N_5: {b_eq_4N5}",
        f"Odd roots (112): match +-(e_i+e_j) +- (1/2)gamma: {odd_gamma_ok}/112; match +- (1/2)theta: {odd_theta_ok}/112",
        "Dictionary (type | kind -> count):",
    ]
    for (tp, knd), v in sorted(dict_counts.items()):
        lines.append(f"  {tp:16s} | {knd:12s} : {v}")
    lines.append(f"Ten objects: {len(A4_turn)} + {len(A4_still)} + {rest_200} = 240")
    lines.append(f"70 fours W orbits: {orb70}")
    lines.append(f"H on 36 A7s of E7(alpha_2): {cycH36}; copy +-4 distribution in H A7: " +
                 str({k: {c: n for c, n in v.items() if abs(c) == 4} for k, v in sorted(copy_of_H_types.items()) if any(abs(c) == 4 for c in v)}))
    lines.append(f"Max overlap between old 16 and Frame A 16: {max_overlap}")

    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
