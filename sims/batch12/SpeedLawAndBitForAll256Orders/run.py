#!/usr/bin/env python3
"""B14: SpeedLawAndBitForAll256Orders (256 Coxeter orders: A7s, 8/10 objects, b_T, gain & dictionary)."""
import collections
import contextlib
import io
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp

ROOT_DIR = Path("<local-path>")
sys.path.insert(0, str(ROOT_DIR / "sims/batch9"))
sys.path.insert(0, str(ROOT_DIR / "sims/run1660"))
import lib_batch9 as ln9

OUT_DIR = Path(__file__).resolve().parent


def cyc_lengths(p):
    seen = [False] * len(p)
    out = []
    for i in range(len(p)):
        if seen[i]:
            continue
        c = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = p[j]
            c += 1
        out.append(c)
    return tuple(sorted(out, reverse=True))


def main():
    t0 = time.time()

    # Load run1816 head (256 orientations of E9 reflections) and run1826 (Frame A per-order labels)
    ns16 = {"__file__": str(ROOT_DIR / "sims/run1816/run.py")}
    src16 = open(ROOT_DIR / "sims/run1816/run.py").read().split("# ------------------------------------------------------------ 1. the 256 orientations")[0]
    with contextlib.redirect_stdout(io.StringIO()):
        exec(src16, ns16)

    EDG16 = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]

    def order_of_16(bits):
        before = {k: set() for k in range(1, 10)}
        for (a, b), s in zip(EDG16, bits):
            if s:
                before[b].add(a)
            else:
                before[a].add(b)
        order = []
        left = set(range(1, 10))
        while left:
            nxt = sorted(k for k in left if before[k] <= set(order))
            order.append(nxt[0])
            left.remove(nxt[0])
        return order

    BITS16 = list(itertools.product((1, 0), repeat=8))
    prod16 = ns16["prod"]
    e8part = ns16["e8part"]
    emb16 = ns16["emb"]
    TICK16 = {bt: prod16(list(reversed(order_of_16(bt)))) for bt in BITS16}

    ns26 = {"__file__": str(ROOT_DIR / "sims/run1826/run.py")}
    src26 = open(ROOT_DIR / "sims/run1826/run.py").read().split("\ndef so10_analysis")[0]
    with contextlib.redirect_stdout(io.StringIO()):
        exec(src26, ns26)

    order_of_26 = ns26["order_of"]
    build26 = ns26["build"]
    labels_of26 = ns26["labels_of"]
    kind26 = ns26["kind"]

    def orient16_of_ord0(ord0):
        pos_m = {k + 1: i for i, k in enumerate(ord0)}
        return tuple(1 if pos_m[a] < pos_m[b] else 0 for a, b in EDG16)

    bt16_to_bt26 = {orient16_of_ord0(order_of_26(bt26)): bt26 for bt26 in itertools.product((0, 1), repeat=8)}
    assert len(bt16_to_bt26) == 256

    R = np.array(ln9.ROOTS, dtype=np.int64)
    C8 = np.array(ln9.C8, dtype=np.int64)
    PR = R @ C8 @ R.T
    IDX = dict(ln9.ROOT_INDEX)
    NEG = np.array(ln9.NEG_IDX, dtype=np.int64)
    TH = np.array(ln9.THETA8, dtype=np.int64)
    TH_IDX = IDX[tuple(int(x) for x in TH)]

    R26 = [tuple(int(x) for x in r) for r in ns26["R"]]
    assert R26 == [tuple(int(x) for x in r) for r in ln9.ROOTS], "ROOTS ordering mismatch!"

    def perm_refl(i):
        new = R - PR[:, i][:, None] * R[i][None, :]
        return np.array([IDX[tuple(int(x) for x in v)] for v in new], dtype=np.int64)

    SIMP_PERM = [perm_refl(IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k])]) for k in range(8)]

    def span_roots(root_idxs):
        S = set(root_idxs) | {int(NEG[i]) for i in root_idxs}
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

    # Pre-enumerate all 4320 (A7 + A1) subsystems in E8 via W(E8) BFS from rm=3 (nodes != 3, i.e. {0,1,2,4,5,6,7,8})
    # Note 0 is -theta in run1851!
    simp_aff = [int(NEG[TH_IDX])] + [IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k])] for k in range(8)]
    a7a1_seed = span_roots([simp_aff[k] for k in range(9) if k != 3])
    assert len(a7a1_seed) == 58  # 56 + 2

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
        return sorted(out, key=len)

    def bfs_a7a1():
        def key(arr):
            return np.packbits(arr.astype(np.uint8)).tobytes()

        arr0 = np.zeros(240, dtype=bool)
        arr0[list(a7a1_seed)] = True
        seen = {key(arr0): arr0}
        q = collections.deque([arr0])
        while q:
            a = q.popleft()
            ix = np.nonzero(a)[0]
            for g in SIMP_PERM:
                b = np.zeros(240, dtype=bool)
                b[g[ix]] = True
                k = key(b)
                if k not in seen:
                    seen[k] = b
                    q.append(b)
        return [frozenset(int(x) for x in np.nonzero(v)[0]) for v in seen.values()]

    all_a7a1 = bfs_a7a1()
    assert len(all_a7a1) == 4320, f"Expected 4320 A7+A1 cuts, got {len(all_a7a1)}"

    a7_by_gamma_pair = collections.defaultdict(list)
    for S in all_a7a1:
        a1, a7 = comp_split(S)
        assert len(a1) == 2 and len(a7) == 56
        gpair = tuple(sorted(a1))
        a7_by_gamma_pair[gpair].append(a7)
    assert len(a7_by_gamma_pair) == 120 and all(len(v) == 36 for v in a7_by_gamma_pair.values())

    # Helpers to extract 8 objects of an A7 and match W_T action
    rng = np.random.RandomState(1851)

    def pr_chain(roots_sel):
        while True:
            wg = rng.randint(1, 10**6, size=8).astype(np.int64)
            pos = [i for i in roots_sel if int(R[i] @ wg) > 0]
            if len(pos) != len(roots_sel) // 2:
                continue
            ps = set(pos)
            simple = [
                p for p in pos
                if not any(IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in ps for q in pos if q != p)
            ]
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

    def root_pair_type_counts(Eo, gam_idx, pos_dict):
        """Canonical object-type description of all 240 roots (steps, fours, odd pairs, gamma)."""
        C = R @ C8 @ Eo.T
        cats = []
        for r in range(240):
            c = C[r].tolist()
            lvl = int(PR[r, gam_idx])
            if r == gam_idx or r == int(NEG[gam_idx]):
                cats.append(("gamma", lvl))
            elif sorted(c) == [-8, 0, 0, 0, 0, 0, 0, 8]:
                i = c.index(8)
                j = c.index(-8)
                cats.append(("step", pos_dict[i] + "->" + pos_dict[j], 0))
            elif sorted(c) == [-4] * 4 + [4] * 4:
                S = [i for i in range(8) if c[i] == 4]
                nf = sum(1 for i in S if pos_dict[i] == "F")
                cats.append(("four", nf, 0))
            else:
                s = 1 if sorted(c)[-1] == 6 else -1
                pr_ = [i for i in range(8) if abs(c[i]) == 6]
                tp = "".join(sorted(pos_dict[i] for i in pr_))
                cats.append(("odd", tp, s, lvl))
        return collections.Counter(cats)

    def obj_coord_signature(Eo, gam_idx, Wmat, fv, five_cyc, three_cyc, gains_map, A_kinds):
        """Order Eo cleanly as [five_0..4 (in W-cycle order), three_0..2 (in W-cycle order)], gam_idx positive <b,theta>>0."""
        # Build canonical 8-object ordering: 5-cycle in W order, 3-cycle in W order
        ord8 = five_cyc + three_cyc
        Eo_ord = Eo[ord8]
        # Verify W_mat @ Eo_ord[i] = Eo_ord[next_in_cycle]
        Cmat = R @ C8 @ Eo_ord.T  # 240 x 8 (values are 8 * <r, e_i>)
        lvls = (R @ C8 @ R[gam_idx]).tolist()

        # Gain signature along the 240 roots indexed by (C_tuple, lvl)
        # Wait: map each root r -> canonical key (C_tuple, lvl) so two orders can be compared up to
        # the 15 equivariant cyclic relabellings of (five_cyc, three_cyc) and sign of gamma!
        by_root_vec = {}
        for r in range(240):
            key = (tuple(int(x) for x in Cmat[r]), int(lvls[r]))
            by_root_vec[key] = (int(gains_map["Wtheta"][r]), int(gains_map["tick"][r]), A_kinds[r])
        return Eo_ord, by_root_vec

    # Canonical 15*2 equivariant relabellings on canonical key (tuple(8), lvl)
    EQV_SHIFTS = list(itertools.product(range(5), range(3), (1, -1)))

    def apply_shift_key(key, s5, s3, sgam):
        c8, lvl = key
        nc = tuple(c8[(i - s5) % 5] for i in range(5)) + tuple(c8[5 + ((i - s3) % 3)] for i in range(3))
        return (nc, sgam * lvl)

    # First evaluate outward order (1,)*8 to use as reference
    out_bt16 = (1,) * 8
    per_order = []
    out_ref = None

    hist_gain_tick = collections.Counter()
    hist_gain_Wtheta = collections.Counter()
    order_30_counts = collections.Counter()
    stable_a7_counts = collections.Counter()
    cyc36_counts = collections.Counter()
    cyc8_counts = collections.Counter()
    cyc10_counts = collections.Counter()
    b_in_objs_counts = collections.Counter()
    theta_type_counts = collections.Counter()
    gam_theta_pairings = collections.Counter()
    b_theta_pairings = collections.Counter()

    eq_classes_Wtheta = []  # canonical minimal signature -> list of bt16
    eq_classes_tick = []
    outward_Wtheta_equiv = 0
    outward_tick_equiv = 0
    outward_Akind_equiv = 0

    for bt16 in BITS16:
        bt26 = bt16_to_bt26[bt16]
        M12 = TICK16[bt16]
        D26 = build26(bt26)
        Wm = D26["Wm"].astype(np.int64)
        fv_240 = D26["fv"].astype(np.int64)
        ns_w = sp.Matrix((Wm - np.eye(8, dtype=np.int64)).tolist()).nullspace()
        assert len(ns_w) == 1
        ns0 = ns_w[0]
        den_w = sp.ilcm(*[sp.Rational(x).q for x in ns0])
        fv_raw = [int(x * den_w) for x in ns0]
        g_w = int(np.gcd.reduce(fv_raw))
        fv = np.array([x // g_w for x in fv_raw], dtype=np.int64)
        # Verify R @ C8 @ fv matches +-fv_240 and align sign with fv_240
        proj_fv = R @ C8 @ fv
        if (proj_fv == -fv_240).all():
            fv = -fv
        else:
            assert (proj_fv == fv_240).all()
        labs26 = labels_of26(D26)
        A_kinds = [kind26(l) for l in labs26]

        # Exact tick gains & W_T perm
        W_perm = [0] * 240
        g_tick = [0] * 240
        g_Wtheta = [0] * 240
        for ri in range(240):
            z, h = e8part(M12 @ emb16(R[ri]))
            zi = IDX[tuple(int(x) for x in z)]
            assert IDX[tuple(int(x) for x in (Wm @ R[ri]))] == zi
            W_perm[ri] = zi
            g_tick[ri] = int(-h)
            g_Wtheta[ri] = int(R[zi] @ C8 @ TH)

        hist_gain_tick[tuple(sorted(collections.Counter(g_tick).items()))] += 1
        hist_gain_Wtheta[tuple(sorted(collections.Counter(g_Wtheta).items()))] += 1

        # Order of Wm and closing root gamma_T with W^15 r = -r and W r = -r
        W15 = np.linalg.matrix_power(Wm, 15)
        W30 = W15 @ W15
        is_ord30 = bool((W30 == np.eye(8, dtype=np.int64)).all() and not (W15 == np.eye(8, dtype=np.int64)).all())
        order_30_counts[is_ord30] += 1
        assert is_ord30

        gam_cands = [i for i in range(240) if (W15 @ R[i] == -R[i]).all() and (Wm @ R[i] == -R[i]).all()]
        assert len(gam_cands) == 2
        # Pick sign with <gamma, theta> >= 0 (or positive root sum if 0)
        gam_idx = sorted(gam_cands, key=lambda i: (int(PR[i, TH_IDX]), sum(int(x) for x in R[i])), reverse=True)[0]
        gpair = tuple(sorted([gam_idx, int(NEG[gam_idx])]))

        # Cycle lengths on the 36 A7s of E7(gamma_T)
        a7s = a7_by_gamma_pair[gpair]
        Wp_arr = np.array(W_perm, dtype=np.int64)
        a7_act = [a7s.index(frozenset(int(Wp_arr[x]) for x in A)) for A in a7s]
        c36 = cyc_lengths(a7_act)
        cyc36_counts[c36] += 1
        n_stab_a7 = c36.count(1)
        stable_a7_counts[n_stab_a7] += 1
        assert n_stab_a7 == 1
        A7_stab = a7s[a7_act.index(0 if a7_act[0] == 0 else [i for i in range(36) if a7_act[i] == i][0])]

        # Extract 8 objects Eo (8 * e_i)
        ch = pr_chain(sorted(A7_stab))
        Eo = objects_of(ch)
        sig = []
        for i in range(8):
            v = Wm @ Eo[i]
            j = [k for k in range(8) if (Eo[k] == v).all()][0]
            sig.append(j)
        c8 = cyc_lengths(sig)
        cyc8_counts[c8] += 1
        assert c8 == (5, 3)

        # Build cycle lists five_cyc (5) and three_cyc (3)
        seen = set()
        cycles = []
        for i in range(8):
            if i in seen:
                continue
            cyc = [i]
            seen.add(i)
            j = sig[i]
            while j != i:
                cyc.append(j)
                seen.add(j)
                j = sig[j]
            cycles.append(cyc)
        five_cyc = [c for c in cycles if len(c) == 5][0]
        three_cyc = [c for c in cycles if len(c) == 3][0]

        # Orient fv so <fv, e_five> > 0 and orient Eo if needed so 4 N_5 = fv (with fv sign)
        fp = [Fraction(int(x), 8) for x in (fv @ C8 @ Eo.T)]
        if fp[five_cyc[0]] < 0:
            # Flip fv sign so fp[five] > 0, check if -Eo or -fv matches 4 N_5
            fv = -fv
            fp = [-x for x in fp]
        Fsum = sum(Eo[i] for i in five_cyc)  # 8 * N_5
        # Either 4 N_5 == fv or 4 N_5 == -fv? Since fp[five_cyc[0]] > 0, check:
        if not all(4 * Fsum[k] == 8 * fv[k] for k in range(8)):
            Eo = -Eo
            fp = [-x for x in fp]
            assert all(4 * sum(Eo[i] for i in five_cyc)[k] == 8 * fv[k] for k in range(8))

        b_five_vals = tuple(sorted(set(str(fp[i]) for i in five_cyc)))
        b_three_vals = tuple(sorted(set(str(fp[i]) for i in three_cyc)))
        b_in_objs_counts[(b_five_vals, b_three_vals)] += 1

        # 10 objects: 5 turning + 3 cycled + 2 exchanged (+-gamma) -> cycle type (5, 3, 2)
        c10 = (5, 3, 2)
        cyc10_counts[c10] += 1

        # Canonical object coordinate map
        Eo_ord, fmap = obj_coord_signature(
            Eo, gam_idx, Wm, fv, five_cyc, three_cyc,
            {"Wtheta": g_Wtheta, "tick": g_tick}, A_kinds
        )

        # Where does theta sit in Eo_ord + gamma?
        th_c8 = tuple(int(x) for x in (TH @ C8 @ Eo_ord.T))
        th_lvl = int(PR[TH_IDX, gam_idx])
        if TH_IDX in (gam_idx, int(NEG[gam_idx])):
            th_kind = f"gamma({th_lvl:+d})"
        elif sorted(th_c8) == [-8, 0, 0, 0, 0, 0, 0, 8]:
            ip = th_c8.index(8)
            im = th_c8.index(-8)
            tag_p = "F" if ip < 5 else "T"
            tag_m = "F" if im < 5 else "T"
            th_kind = f"step({tag_p}->{tag_m})"
        elif sorted(th_c8) == [-4] * 4 + [4] * 4:
            nf = sum(1 for idx_o in range(5) if th_c8[idx_o] == 4)
            th_kind = f"four(F={nf},T={4-nf})"
        else:
            s_o = "+" if sorted(th_c8)[-1] == 6 else "-"
            prs = [idx_o for idx_o in range(8) if abs(th_c8[idx_o]) == 6]
            tp = "".join("F" if idx_o < 5 else "T" for idx_o in prs)
            th_kind = f"odd({tp},{s_o},lvl={th_lvl:+d})"
        theta_type_counts[th_kind] += 1
        gam_theta_pairings[int(PR[gam_idx, TH_IDX])] += 1
        b_theta_pairings[int(fv @ C8 @ TH)] += 1

        # Canonical signature up to the 30 equivariant relabellings (s5, s3, sgam)
        # Note: W_T-equivariant relabelling between outward order and T preserves Cmat & +-gamma up to (s5, s3, sgam)
        # Plus overall sign of gain (<W r, theta> vs -<W r, theta> -> no, exact value comparison!):
        keys_sorted = sorted(fmap.keys())
        sig_Wtheta = min(
            tuple((k, fmap[apply_shift_key(k, s5, s3, sgam)][0]) for k in keys_sorted)
            for (s5, s3, sgam) in EQV_SHIFTS
        )
        sig_tick = min(
            tuple((k, fmap[apply_shift_key(k, s5, s3, sgam)][1]) for k in keys_sorted)
            for (s5, s3, sgam) in EQV_SHIFTS
        )
        sig_Akind = min(
            tuple((k, fmap[apply_shift_key(k, s5, s3, sgam)][2]) for k in keys_sorted)
            for (s5, s3, sgam) in EQV_SHIFTS
        )

        per_order.append({
            "bt16": "".join(str(x) for x in bt16),
            "order16": list(order_of_16(bt16)),
            "gamma_coords": R[gam_idx].tolist(),
            "gamma_theta": int(PR[gam_idx, TH_IDX]),
            "b_theta": int(fv @ C8 @ TH),
            "theta_in_objects": th_kind,
            "sig_Wtheta": hash(sig_Wtheta),
            "sig_tick": hash(sig_tick),
            "sig_Akind": hash(sig_Akind),
        })

        if bt16 == out_bt16:
            out_ref = {
                "sig_Wtheta": sig_Wtheta,
                "sig_tick": sig_tick,
                "sig_Akind": sig_Akind,
                "theta_in_objects": th_kind,
                "gamma_theta": int(PR[gam_idx, TH_IDX]),
                "b_theta": int(fv @ C8 @ TH),
            }

        # Track unique exact signatures (using dicts/lists instead of hashes for classification)
        found_wt = False
        for c in eq_classes_Wtheta:
            if c["sig"] == sig_Wtheta:
                c["count"] += 1
                c["b_theta_vals"].add(int(fv @ C8 @ TH))
                c["theta_types"].add(th_kind)
                if len(c["sample_bts"]) < 3:
                    c["sample_bts"].append("".join(str(x) for x in bt16))
                found_wt = True
                break
        if not found_wt:
            eq_classes_Wtheta.append({
                "sig": sig_Wtheta,
                "count": 1,
                "b_theta_vals": {int(fv @ C8 @ TH)},
                "theta_types": {th_kind},
                "sample_bts": ["".join(str(x) for x in bt16)],
            })

        found_tk = False
        for c in eq_classes_tick:
            if c["sig"] == sig_tick:
                c["count"] += 1
                c["b_theta_vals"].add(int(fv @ C8 @ TH))
                c["theta_types"].add(th_kind)
                if len(c["sample_bts"]) < 3:
                    c["sample_bts"].append("".join(str(x) for x in bt16))
                found_tk = True
                break
        if not found_tk:
            eq_classes_tick.append({
                "sig": sig_tick,
                "count": 1,
                "b_theta_vals": {int(fv @ C8 @ TH)},
                "theta_types": {th_kind},
                "sample_bts": ["".join(str(x) for x in bt16)],
            })

    # Re-count matches to outward_ref (now that out_ref might be encountered after index 0 if BITS16 ordered differently - actually (1,)*8 is index 0!)
    assert BITS16[0] == out_bt16
    outward_Wtheta_equiv = [c["count"] for c in eq_classes_Wtheta if c["sig"] == out_ref["sig_Wtheta"]][0]
    outward_tick_equiv = [c["count"] for c in eq_classes_tick if c["sig"] == out_ref["sig_tick"]][0]
    n_akind_classes = len({x["sig_Akind"] for x in per_order})

    # Clean up unhashable sig tuples for JSON
    wt_summary = sorted(
        [{
            "count": c["count"],
            "b_theta_vals": sorted(c["b_theta_vals"]),
            "theta_types": sorted(c["theta_types"]),
            "sample_bts": c["sample_bts"],
            "is_outward_class": c["sig"] == out_ref["sig_Wtheta"],
        } for c in eq_classes_Wtheta],
        key=lambda x: (-x["count"], x["sample_bts"][0])
    )
    tk_summary = sorted(
        [{
            "count": c["count"],
            "b_theta_vals": sorted(c["b_theta_vals"]),
            "theta_types": sorted(c["theta_types"]),
            "sample_bts": c["sample_bts"],
            "is_outward_class": c["sig"] == out_ref["sig_tick"],
        } for c in eq_classes_tick],
        key=lambda x: (-x["count"], x["sample_bts"][0])
    )

    results = {
        "num_orders": len(BITS16),
        "order_30_all": dict(order_30_counts),
        "stable_A7_counts": dict(stable_a7_counts),
        "W_on_36_A7s_cycles": {str(k): int(v) for k, v in cyc36_counts.items()},
        "W_on_8_objects_cycles": {str(k): int(v) for k, v in cyc8_counts.items()},
        "W_on_10_objects_cycles": {str(k): int(v) for k, v in cyc10_counts.items()},
        "b_in_objects": {str(k): int(v) for k, v in b_in_objs_counts.items()},
        "gain_tick_histograms": {str(k): int(v) for k, v in hist_gain_tick.items()},
        "gain_Wtheta_histograms": {str(k): int(v) for k, v in hist_gain_Wtheta.items()},
        "gamma_theta_pairings": {str(k): int(v) for k, v in gam_theta_pairings.items()},
        "b_theta_pairings": {str(k): int(v) for k, v in b_theta_pairings.items()},
        "theta_in_objects_counts": dict(sorted(theta_type_counts.items())),
        "Akind_equiv_classes_count": n_akind_classes,
        "outward_Wtheta_equiv_count": outward_Wtheta_equiv,
        "outward_tick_equiv_count": outward_tick_equiv,
        "num_classes_Wtheta_on_objects": len(wt_summary),
        "num_classes_tick_on_objects": len(tk_summary),
        "classes_Wtheta_on_objects": wt_summary,
        "classes_tick_on_objects": tk_summary,
        "outward_ref_meta": {
            "bt16": "".join(str(x) for x in out_bt16),
            "theta_in_objects": out_ref["theta_in_objects"],
            "gamma_theta": out_ref["gamma_theta"],
            "b_theta": out_ref["b_theta"],
        },
        "elapsed_s": round(time.time() - t0, 2),
    }

    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"Processed {len(BITS16)} Coxeter orders in {results['elapsed_s']}s:",
        f"Order 30 all 256: {dict(order_30_counts)}; W_T-stable A7 count in E7(gamma_T): {dict(stable_a7_counts)}",
        f"W_T cycles on 36 A7s: {results['W_on_36_A7s_cycles']}",
        f"W_T cycles on 8 objects: {results['W_on_8_objects_cycles']}; on 10 objects: {results['W_on_10_objects_cycles']}",
        f"b_T in objects (<b_T,e_5>, <b_T,e_3>): {results['b_in_objects']}",
        f"Gain <W_T r, theta> histograms: {results['gain_Wtheta_histograms']}",
        f"Tick -e8part(M12 r)[1] histograms: {results['gain_tick_histograms']}",
        f"<gamma_T, theta> distribution: {results['gamma_theta_pairings']}; <b_T, theta> distribution: {results['b_theta_pairings']}",
        f"theta position in W_T-objects: {results['theta_in_objects_counts']}",
        f"Frame A intrinsic A-kind object dictionary classes (modulo 30 W-relabellings): {n_akind_classes}",
        f"<W_T r, theta> object-gain equivalence classes: {len(wt_summary)} (outward class size: {outward_Wtheta_equiv})",
        f"  Wtheta classes: {[(c['count'], c['b_theta_vals'], c['theta_types'], c['is_outward_class']) for c in wt_summary]}",
        f"Tick (-e8part[1]) object-gain equivalence classes: {len(tk_summary)} (outward class size: {outward_tick_equiv})",
        f"  tick classes: {[(c['count'], c['b_theta_vals'], c['theta_types'], c['is_outward_class']) for c in tk_summary]}",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
