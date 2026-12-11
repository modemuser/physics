#!/usr/bin/env python3
"""B12: TheFourSU3sAndTheTrinification (CRY-1054 (3), Frame A and Frame B)."""
import sys, json, pickle, collections
from pathlib import Path
import numpy as np

sys.path.insert(0, "<local-path>")
from common import (
    R, C8, PR, IDX, NEG, Wm, Hm, GP, GIP, LA, LB, lh, perm_of, refl8_root, refl8_simple
)

OUT_DIR = Path(__file__).resolve().parent


def clock_a2(M, n):
    P = sum(np.linalg.matrix_power(M, k) for k in range(n))
    return frozenset(i for i in range(240) if not (P @ R[i]).any())


def perm_on_a2(P, a2_list, a2_id):
    return [a2_id[frozenset(int(P[i]) for i in s)] for s in a2_list]


def simple_pair(a2_set, preferred=None):
    """Pick a canonical simple-root pair (a, b) with <a, b> = -1 for an A2."""
    rs = sorted(a2_set)
    if preferred is not None:
        a, b = preferred
        assert a in a2_set and b in a2_set and PR[a, b] == -1
        return a, b
    # Prefer two positive roots in simple-root coordinates if available
    pos = [i for i in rs if sum(int(x) for x in R[i]) > 0]
    for a in pos:
        for b in pos:
            if PR[a, b] == -1:
                return a, b
    a = rs[0]
    b = [x for x in rs if PR[a, x] == -1][0]
    return a, b


def decompose_su3_4(quad, a2_list, factor_names, preferred_pairs=None):
    """Exact Z_3^4 triality decomposition of all 240 roots + 8 Cartan for a quad."""
    pairs = []
    for idx_pos, aid in enumerate(quad):
        pref = preferred_pairs.get(aid) if preferred_pairs else None
        pairs.append(simple_pair(a2_list[aid], pref))

    by_class = collections.defaultdict(list)
    for r_id in range(240):
        t = tuple(int((int(PR[r_id, a]) - int(PR[r_id, b])) % 3) for (a, b) in pairs)
        by_class[t].append(r_id)

    def tag(t_val):
        return {0: "1", 1: "3", 2: "3bar"}[t_val]

    counts = {str(k): len(v) for k, v in sorted(by_class.items())}
    rep_summary = []
    zero_t = (0, 0, 0, 0)
    assert len(by_class[zero_t]) == 24, f"Expected 24 adjoint roots, got {len(by_class[zero_t])}"
    for k, v in sorted(by_class.items()):
        if k == zero_t:
            continue
        rep_summary.append({
            "z3_class": list(k),
            "rep": tuple(tag(x) for x in k),
            "count": len(v),
            "nonzero_factors": sum(1 for x in k if x != 0),
        })
    return {
        "factor_ids": list(quad),
        "factor_names": factor_names,
        "simple_pairs": [(a, b, R[a].tolist(), R[b].tolist()) for a, b in pairs],
        "adjoint_roots": len(by_class[zero_t]),
        "adjoint_total_with_cartan": len(by_class[zero_t]) + 8,
        "non_adjoint_classes": len(rep_summary),
        "non_adjoint_roots_total": sum(x["count"] for x in rep_summary),
        "by_class": by_class,
        "reps": rep_summary,
    }


def factor_profile(a2_set):
    return {
        "roots": [R[i].tolist() for i in sorted(a2_set)],
        "frame_A_kinds": dict(collections.Counter(LA[i]["kind"] for i in a2_set)),
        "frame_B_cls_copy": dict(
            collections.Counter(f"{LB[i]['cls']}_c{LB[i]['copy']}" for i in a2_set)
        ),
    }


def main():
    d = pickle.load(open("<local-path>", "rb"))
    a2_list = [frozenset(s) for s in d["A2l"]]
    quads = [tuple(sorted(q)) for q in d["quads"]]
    a2_id = {s: i for i, s in enumerate(a2_list)}
    assert len(a2_list) == 1120 and len(quads) == 11200

    C_A = clock_a2(Wm, 3)
    C_B = clock_a2(Hm, 3)
    iA = a2_id[C_A]
    iB = a2_id[C_B]

    # Family A2 from carriers among copies 1..3
    car = {k: IDX[tuple(int(x) for x in v)] for k, v in lh.CARRIER_BETWEEN_COPIES.items()}
    fam_set = frozenset(car[(i, j)] for i in (1, 2, 3) for j in (1, 2, 3) if i != j)
    iFam = a2_id[fam_set]

    # Special roots: gamma (W^15 r = -r and W r = -r), alpha_2
    W15 = np.linalg.matrix_power(Wm, 15)
    gam_idx = [i for i in range(240) if (W15 @ R[i] == -R[i]).all() and (Wm @ R[i] == -R[i]).all()]
    assert len(gam_idx) == 2
    gam_set = frozenset(gam_idx)
    a2_idx = [IDX[(0, 1, 0, 0, 0, 0, 0, 0)], IDX[(0, -1, 0, 0, 0, 0, 0, 0)]]
    a2_set = frozenset(a2_idx)

    # Orthogonal relation C_A vs C_B
    ca_cb_pairings = dict(sorted(collections.Counter(int(PR[a, b]) for a in C_A for b in C_B).items()))
    ca_with_cb = [q for q in quads if iA in q and iB in q]
    q_old_list = [q for q in quads if iB in q and iFam in q]
    assert len(ca_with_cb) == 0
    assert len(q_old_list) == 1
    q_old = q_old_list[0]

    # Identify other two factors in q_old
    old_other_roles = {}
    for aid in q_old:
        if aid == iB:
            old_other_roles[aid] = "C_B (old colour {1,3})"
        elif aid == iFam:
            old_other_roles[aid] = "Family (copies 1..3 carriers)"
        elif a2_set <= a2_list[aid]:
            old_other_roles[aid] = "Left-like (contains +-alpha_2)"
        else:
            old_other_roles[aid] = "Right-like (contains copy-4 e^c, nu^c)"

    # Preferred simple pairs for q_old:
    a1 = IDX[(1, 0, 0, 0, 0, 0, 0, 0)]
    a3 = IDX[(0, 0, 1, 0, 0, 0, 0, 0)]
    pref_old = {
        iB: (a1, a3),
        iFam: (car[(1, 2)], car[(2, 3)]),
    }
    decomp_old = decompose_su3_4(
        q_old, a2_list, [old_other_roles[aid] for aid in q_old], preferred_pairs=pref_old
    )
    # Detailed old labels inside each 27-plet of q_old
    old_class_contents = []
    for rep in decomp_old["reps"]:
        t = tuple(rep["z3_class"])
        r_ids = decomp_old["by_class"][t]
        b_cls = collections.Counter(f"{LB[r]['cls']}_c{LB[r]['copy']}" for r in r_ids)
        a_kinds = collections.Counter(LA[r]["kind"] for r in r_ids)
        old_class_contents.append({
            "z3_class": rep["z3_class"],
            "rep": list(rep["rep"]),
            "count": rep["count"],
            "frame_B_cls_copy": dict(sorted(b_cls.items())),
            "frame_A_kinds": dict(sorted(a_kinds.items())),
        })

    # Part (2): Quads containing C_A
    q_ca_list = [q for q in quads if iA in q]
    q_cb_list = [q for q in quads if iB in q]
    q_fam_list = [q for q in quads if iFam in q]
    ca_with_fam = [q for q in q_ca_list if iFam in q]
    ca_with_gamma = [q for q in q_ca_list if any(gam_set <= a2_list[aid] for aid in q)]
    ca_with_alpha2 = [q for q in q_ca_list if any(a2_set <= a2_list[aid] for aid in q)]

    # Classify all 40 C_A quads
    ca_quad_summaries = []
    ca_gamma_decomps = []
    for q in q_ca_list:
        has_fam = iFam in q
        has_gam = [aid for aid in q if gam_set <= a2_list[aid]]
        has_a2 = [aid for aid in q if a2_set <= a2_list[aid]]
        ca_quad_summaries.append({
            "quad": list(q),
            "has_fam": has_fam,
            "gamma_factor": has_gam,
            "alpha2_factor": has_a2,
            "factor_A_kinds": [dict(collections.Counter(LA[r]["kind"] for r in a2_list[aid])) for aid in q],
        })
    if ca_with_gamma:
        qg = ca_with_gamma[0]
        names_g = []
        for aid in qg:
            if aid == iA:
                names_g.append("C_A (Frame A colour)")
            elif gam_set <= a2_list[aid]:
                names_g.append("gamma-A2 (contains +-gamma)")
            else:
                names_g.append(f"factor_{aid}")
        dg = decompose_su3_4(qg, a2_list, names_g)
        ca_gamma_decomps.append({
            "quad": list(qg),
            "factor_profiles": {str(aid): factor_profile(a2_list[aid]) for aid in qg},
            "reps": [{"z3_class": r["z3_class"], "rep": list(r["rep"]), "count": r["count"]} for r in dg["reps"]],
        })

    # Part (3): W and H actions
    Wp = perm_of(Wm)
    Hp = perm_of(Hm)
    WA2 = perm_on_a2(Wp, a2_list, a2_id)
    HA2 = perm_on_a2(Hp, a2_list, a2_id)

    quad_set = set(quads)
    fixed_W_divisors = {}
    fixed_H_divisors = {}
    for k in [1, 2, 3, 5, 6, 10, 15, 30]:
        WkP = perm_on_a2(perm_of(np.linalg.matrix_power(Wm, k)), a2_list, a2_id)
        HkP = perm_on_a2(perm_of(np.linalg.matrix_power(Hm, k)), a2_list, a2_id)
        fW = [q for q in quads if tuple(sorted(WkP[i] for i in q)) == q]
        fH = [q for q in quads if tuple(sorted(HkP[i] for i in q)) == q]
        fixed_W_divisors[str(k)] = len(fW)
        fixed_H_divisors[str(k)] = len(fH)

    def orbit_of(q0, fn):
        orb = [q0]
        seen = {q0}
        cur = tuple(sorted(fn[i] for i in q0))
        while cur not in seen:
            seen.add(cur)
            orb.append(cur)
            cur = tuple(sorted(fn[i] for i in cur))
        return orb

    def all_orbits(subset, fn):
        seen = set()
        sizes = []
        for q in subset:
            if q in seen:
                continue
            orb = orbit_of(q, fn)
            seen.update(orb)
            sizes.append(len(orb))
        return sorted(sizes)

    orb_qold_W = orbit_of(q_old, WA2)
    orb_qold_H = orbit_of(q_old, HA2)

    # Does W or H preserve the 40-element sets wA or wB? Wait: W fixes C_A, H fixes C_B!
    assert WA2[iA] == iA and HA2[iB] == iB
    ca_W_orbits = all_orbits(q_ca_list, WA2)
    cb_H_orbits = all_orbits(q_cb_list, HA2)

    # Also check how W^k acts on Q_old and C_A quads, and what W(q_old), H(q_old) look like
    q_old_W_hits_ca = sum(1 for q in orb_qold_W if iA in q)
    q_old_W_hits_cb = sum(1 for q in orb_qold_W if iB in q)
    q_old_H_hits_cb = sum(1 for q in orb_qold_H if iB in q)
    q_old_H_hits_fam = sum(1 for q in orb_qold_H if iFam in q)

    results = {
        "total_a2": len(a2_list),
        "total_quads": len(quads),
        "ids": {"C_A": iA, "C_B": iB, "fam": iFam},
        "C_A_profile": factor_profile(C_A),
        "C_B_profile": factor_profile(C_B),
        "fam_profile": factor_profile(fam_set),
        "C_A_C_B_pairings": ca_cb_pairings,
        "quads_with_C_A": len(q_ca_list),
        "quads_with_C_B": len(q_cb_list),
        "quads_with_fam": len(q_fam_list),
        "quads_with_C_A_and_C_B": len(ca_with_cb),
        "quads_with_C_B_and_fam": len(q_old_list),
        "q_old": list(q_old),
        "q_old_factors": {str(aid): {"role": old_other_roles[aid], **factor_profile(a2_list[aid])} for aid in q_old},
        "q_old_decomposition": {
            "adjoint_roots": decomp_old["adjoint_roots"],
            "adjoint_total_with_cartan": decomp_old["adjoint_total_with_cartan"],
            "non_adjoint_classes": decomp_old["non_adjoint_classes"],
            "non_adjoint_roots_total": decomp_old["non_adjoint_roots_total"],
            "dim_check": f"4*8 + {decomp_old['non_adjoint_classes']}*27 = {decomp_old['adjoint_total_with_cartan'] + decomp_old['non_adjoint_roots_total']}",
            "classes": old_class_contents,
        },
        "C_A_quads": {
            "total": len(q_ca_list),
            "with_fam": len(ca_with_fam),
            "with_gamma": len(ca_with_gamma),
            "with_alpha2": len(ca_with_alpha2),
            "W_orbit_lengths_on_40": ca_W_orbits,
            "H_orbit_lengths_on_C_B_40": cb_H_orbits,
            "sample_with_gamma_decomp": ca_gamma_decomps,
            "all_40_summaries": ca_quad_summaries,
        },
        "turn_actions": {
            "fixed_by_W_powers": fixed_W_divisors,
            "fixed_by_H_powers": fixed_H_divisors,
            "W_orbit_of_q_old_size": len(orb_qold_W),
            "H_orbit_of_q_old_size": len(orb_qold_H),
            "W_orbit_of_q_old_contains_C_A_count": q_old_W_hits_ca,
            "W_orbit_of_q_old_contains_C_B_count": q_old_W_hits_cb,
            "H_orbit_of_q_old_contains_C_B_count": q_old_H_hits_cb,
            "H_orbit_of_q_old_contains_fam_count": q_old_H_hits_fam,
            "all_quads_W_orbits_counts": dict(sorted(collections.Counter(all_orbits(quads, WA2)).items())),
            "all_quads_H_orbits_counts": dict(sorted(collections.Counter(all_orbits(quads, HA2)).items())),
        },
    }

    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"Total A2 sub-root-systems: {len(a2_list)}, total A2^4 quads: {len(quads)}",
        f"IDs: C_A={iA}, C_B={iB}, fam(copies 1..3 carriers)={iFam}",
        f"C_A . C_B pairings: {ca_cb_pairings}; quads with both C_A and C_B: {len(ca_with_cb)}",
        f"Quads with C_A: {len(q_ca_list)}; with C_B: {len(q_cb_list)}; with fam: {len(q_fam_list)}; with C_B & fam: {len(q_old_list)}",
        f"Unique Q_old = {q_old}:",
    ]
    for aid in q_old:
        lines.append(f"  factor {aid}: {old_other_roles[aid]} | A={factor_profile(a2_list[aid])['frame_A_kinds']} | B={factor_profile(a2_list[aid])['frame_B_cls_copy']}")
    lines.append(
        f"Q_old SU(3)^4 decomposition: 4x8 Cartan+roots = {decomp_old['adjoint_total_with_cartan']} "
        f"+ {decomp_old['non_adjoint_classes']}x27 = {decomp_old['non_adjoint_roots_total']} (total {decomp_old['adjoint_total_with_cartan'] + decomp_old['non_adjoint_roots_total']})"
    )
    for c in old_class_contents:
        lines.append(f"  {c['z3_class']} {tuple(c['rep'])}: {c['count']} roots | B={c['frame_B_cls_copy']}")
    lines.append(f"C_A quads ({len(q_ca_list)}): with fam={len(ca_with_fam)}, with +-gamma={len(ca_with_gamma)}, with +-alpha2={len(ca_with_alpha2)}")
    lines.append(f"W orbit lengths on the 40 C_A quads: {ca_W_orbits}")
    lines.append(f"H orbit lengths on the 40 C_B quads: {cb_H_orbits}")
    lines.append(f"Quads fixed by W^k (k=1,2,3,5,6,10,15,30): {fixed_W_divisors}")
    lines.append(f"Quads fixed by H^k (k=1,2,3,5,6,10,15,30): {fixed_H_divisors}")
    lines.append(f"W orbit of Q_old: size {len(orb_qold_W)}; H orbit of Q_old: size {len(orb_qold_H)} (contains fam: {q_old_H_hits_fam})")
    lines.append(f"W orbit size distribution over all 11200 quads: {results['turn_actions']['all_quads_W_orbits_counts']}")
    lines.append(f"H orbit size distribution over all 11200 quads: {results['turn_actions']['all_quads_H_orbits_counts']}")

    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
