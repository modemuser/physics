"""Run 1418: Level-two nets by standard-model name, the 135 light half-points,
and the second kinds of inside vectors (m = 2, 3, 4).

Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`,
`tower/standard_model.py`, `tower/wires.py`). Pure Python stdlib, exact
integers and Fractions.
"""
import itertools
import json
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model, wires


# ---------------------------------------------------------------------------
# Helpers for web coordinates (x, L, f) <-> 10-vectors and exact pairings
# ---------------------------------------------------------------------------

def to_10vec(x, L, f):
    """Convert web coords (x, L, f) to 10-vector (stack.C10 basis)."""
    v8 = tuple(x[i] + (f + L) * stack.DELTA[i] for i in range(8))
    return v8 + (f + L, L)


def web_pair(v1, v2):
    """Exact E10 pairing of two web vectors (x1, L1, f1) and (x2, L2, f2)."""
    x1, L1, f1 = v1
    x2, L2, f2 = v2
    return e8.pair(x1, x2) - L1 * f2 - L2 * f1


def web_sq(v):
    x, L, f = v
    return e8.pair(x, x) - 2 * L * f


def half_sq(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def sm_labels(x):
    """Additive standard-model labels on any whole E8 vector x."""
    c1, c3 = charges.colour(x)
    w2 = e8.pair(x, e8.node(1))
    Y = charges.hyper_A(x)
    Q = charges.electric(x)
    return {
        "colour": [c1, c3],
        "w2": w2,
        "T3": str(F(w2, 2)),
        "Y": str(Y),
        "Q": str(Q),
        "copy": [x[5], x[6], x[7]],
        "hub": x[3],
    }


def generate_e8_up_to_h(hmax):
    """Generate all E8 vectors with half-square h <= hmax via doubled wire coords u = 2*to_wires(v).

    In doubled wire coords, u in Z^8 has all coords same parity, sum(u) % 4 == 0,
    and sum(u_i^2) = 8 * h. Node coords: v[i] = sum(u[k] * wires.UP[k][i]) // 4.
    Returns:
      by_h: dict h -> list of node-coord tuples
      h_of: dict node-coord tuple -> h
    """
    max_sq = 8 * hmax
    UP = wires.UP

    def gen_parity(parity):
        # Backtrack over 8 coordinates with |u_k|^2 <= max_sq, u_k % 2 == parity
        # To keep it fast, generate sorted nonnegative magnitudes? No, 8 coords with max_sq <= 48 is tiny.
        # Even faster: recursive sum of squares with memo or simple loop.
        vecs = []
        bound = int(max_sq ** 0.5)
        vals = [k for k in range(-bound, bound + 1) if (k & 1) == parity]
        sq_vals = [(k, k * k) for k in vals]

        cur = [0] * 8

        def rec(idx, rem_sq, s):
            if idx == 7:
                # Last coord determined by remaining parity & sum(u) % 4 == 0
                for k, k2 in sq_vals:
                    if k2 <= rem_sq and ((s + k) & 3) == 0:
                        rem = rem_sq - k2
                        # total sq = max_sq - rem
                        cur[7] = k
                        tot_sq = max_sq - rem
                        if tot_sq % 8 == 0:
                            # Convert to node coords
                            node_v = tuple(
                                sum(cur[j] * UP[j][i] for j in range(8)) // 4
                                for i in range(8)
                            )
                            vecs.append((tot_sq // 8, node_v))
                return
            for k, k2 in sq_vals:
                if k2 <= rem_sq:
                    cur[idx] = k
                    rec(idx + 1, rem_sq - k2, s + k)

        rec(0, max_sq, 0)
        return vecs

    by_h = defaultdict(list)
    h_of = {}
    for parity in (0, 1):
        for h, v in gen_parity(parity):
            by_h[h].append(v)
            h_of[v] = h
    return by_h, h_of


def build_chi_classes(M):
    """Build canonical chi classes for all 120 root pairs {r, -r}."""
    rows_by_i = {r["i"]: r for r in M["rows"]}
    LAB = standard_model.LAB
    # Map each copy triple to copy 1..4
    copy_idx = {tuple(t): k + 1 for k, t in enumerate(LAB)}

    def root_sm_class(v):
        r = rows_by_i[e8.INDEX[v]]
        g = r["g"]
        if g == "carriers":
            return "colour" if r["mult"] == "(8,1)_{0}" else "weak"
        if g == "leptoquark":
            return "slab4"
        if g == "slab5":
            return "slab5"
        if g == "weakpair":
            return "weakpair"
        if g == "coltrip":
            return "coltrip"
        if g == "nocharge":
            return "copy_carriers"
        if g == "matter":
            cp = tuple(r["cp"])
            if cp in copy_idx:
                return f"copy_{copy_idx[cp]}"
            neg_cp = tuple(-x for x in cp)
            return f"copy_{copy_idx[neg_cp]}"
        raise ValueError(f"Unknown group {g}")

    # Verify -v is always in the same chi class as v
    for v in e8.ROOTS:
        assert root_sm_class(v) == root_sm_class(e8.neg(v)), (v, root_sm_class(v), root_sm_class(e8.neg(v)))

    # Canonical 120 chi: for matter, pick the copy (ck == "sixteen") representative;
    # for non-matter, pick smaller e8.INDEX.
    chis = []
    seen = set()
    chi_of_root = {}
    for v in e8.ROOTS:
        nv = e8.neg(v)
        pair_key = (min(e8.INDEX[v], e8.INDEX[nv]), max(e8.INDEX[v], e8.INDEX[nv]))
        if pair_key in seen:
            continue
        seen.add(pair_key)
        rv = rows_by_i[e8.INDEX[v]]
        rnv = rows_by_i[e8.INDEX[nv]]
        if rv["ck"] == "sixteen":
            rep = v
        elif rnv["ck"] == "sixteen":
            rep = nv
        elif e8.INDEX[v] < e8.INDEX[nv]:
            rep = v
        else:
            rep = nv
        rep_row = rows_by_i[e8.INDEX[rep]]
        sm_cls = root_sm_class(rep)
        cid = len(chis)
        chis.append({
            "cid": cid,
            "rep": rep,
            "neg": e8.neg(rep),
            "rep_idx": e8.INDEX[rep],
            "neg_idx": e8.INDEX[e8.neg(rep)],
            "sm_class": sm_cls,
            "mem": rep_row["mem"],
            "colour": rep_row["c"],
            "T3": rep_row["T3"],
            "Y": rep_row["Y"],
            "Q": rep_row["Q"],
            "st": rep_row["st"],
            "cp": rep_row["cp"],
        })
        chi_of_root[rep] = cid
        chi_of_root[e8.neg(rep)] = cid

    assert len(chis) == 120
    return chis, chi_of_root, root_sm_class


def part1_nets(M, chis, chi_of_root):
    """Part 1: The 120 level-two nets by standard-model name, adjacency, and triangles."""
    SM_CLASSES = [
        "colour", "weak", "slab4", "slab5",
        "copy_1", "copy_2", "copy_3", "copy_4",
        "weakpair", "coltrip", "copy_carriers",
    ]
    class_counts = Counter(c["sm_class"] for c in chis)
    assert dict(class_counts) == {
        "colour": 3, "weak": 1, "slab4": 6, "slab5": 10,
        "copy_1": 16, "copy_2": 16, "copy_3": 16, "copy_4": 16,
        "weakpair": 12, "coltrip": 18, "copy_carriers": 6,
    }

    # Build adjacency: two nets i != j are joined iff |pair(rep_i, rep_j)| == 1
    adj = [[] for _ in range(120)]
    for i in range(120):
        ri = chis[i]["rep"]
        for j in range(i + 1, 120):
            p = e8.pair(ri, chis[j]["rep"])
            if abs(p) == 1:
                adj[i].append(j)
                adj[j].append(i)
    assert all(len(adj[i]) == 56 for i in range(120))

    # Profiles by SM class
    profiles_by_class = {}
    for cls in SM_CLASSES:
        members = [c for c in chis if c["sm_class"] == cls]
        prof_counts = Counter()
        prof_examples = {}
        for c in members:
            cnt = Counter(chis[j]["sm_class"] for j in adj[c["cid"]])
            key = tuple((k, cnt.get(k, 0)) for k in SM_CLASSES)
            prof_counts[key] += 1
            if key not in prof_examples:
                prof_examples[key] = {
                    "cid": c["cid"],
                    "mem": c["mem"],
                    "Q": c["Q"],
                    "colour": c["colour"],
                    "T3": c["T3"],
                    "rep_idx": c["rep_idx"],
                }
        profiles_by_class[cls] = [
            {
                "count": cnt,
                "neighbours": dict(key),
                "example": prof_examples[key],
            }
            for key, cnt in sorted(prof_counts.items(), key=lambda kv: -kv[1])
        ]

    # Detailed copy-1 sub-profile by member (u, d, u^c, d^c, nu, e, e^c, nu^c)
    copy1_by_member = {}
    for mem in standard_model.MEMBERS:
        cands = [c for c in chis if c["sm_class"] == "copy_1" and c["mem"] == mem]
        profs = set()
        for c in cands:
            cnt = Counter(chis[j]["sm_class"] for j in adj[c["cid"]])
            profs.add(tuple((k, cnt.get(k, 0)) for k in SM_CLASSES))
        assert len(profs) == 1, (mem, profs)
        copy1_by_member[mem] = {
            "count": len(cands),
            "neighbours": dict(profs.pop()),
        }

    # Check whether signed pairings within one copy and between copies have special structure
    copy_pairings = {}
    for k1 in range(1, 5):
        c1s = [c for c in chis if c["sm_class"] == f"copy_{k1}"]
        for k2 in range(k1, 5):
            c2s = [c for c in chis if c["sm_class"] == f"copy_{k2}"]
            pc = Counter()
            for a in c1s:
                for b in c2s:
                    if k1 == k2 and a["cid"] >= b["cid"]:
                        continue
                    pc[e8.pair(a["rep"], b["rep"])] += 1
            copy_pairings[f"copy_{k1}_vs_copy_{k2}"] = dict(sorted(pc.items()))

    # Verify same-copy adjacency count for EVERY net in copies 1..4
    same_copy_adj = {}
    for k in range(1, 5):
        vals = {
            sum(1 for j in adj[c["cid"]] if chis[j]["sm_class"] == f"copy_{k}")
            for c in chis if c["sm_class"] == f"copy_{k}"
        }
        same_copy_adj[f"copy_{k}"] = sorted(vals)
        assert vals == {10}

    # Count triangles of nets:
    # (a) all graph triangles (3 mutually adjacent nets, |pair| == 1)
    # (b) sum triangles (1120 triangles where r_i +- r_j +- r_k == 0, i.e., stack root joining i, j is k)
    adj_sets = [set(a) for a in adj]
    root_set = set(e8.ROOTS)
    graph_tri_counts = Counter()
    sum_tri_counts = Counter()
    total_graph_tris = 0
    total_sum_tris = 0
    for i in range(120):
        ri = chis[i]["rep"]
        for j in adj[i]:
            if j <= i:
                continue
            rj = chis[j]["rep"]
            # The unique third chi in the sum triangle containing i and j
            pij = e8.pair(ri, rj)
            rk_sum = e8.sub(ri, rj) if pij == 1 else e8.add(ri, rj)
            assert rk_sum in root_set
            k_sum = chi_of_root[rk_sum]
            common = adj_sets[i] & adj_sets[j]
            assert k_sum in common
            for k in common:
                if k <= j:
                    continue
                total_graph_tris += 1
                triple = tuple(sorted([chis[i]["sm_class"], chis[j]["sm_class"], chis[k]["sm_class"]]))
                graph_tri_counts[triple] += 1
                if k == k_sum:
                    total_sum_tris += 1
                    sum_tri_counts[triple] += 1
    assert total_sum_tris == 1120
    assert total_graph_tris == 1120 + 30240

    return {
        "class_counts": dict(class_counts),
        "profiles_by_class": profiles_by_class,
        "copy1_by_member": copy1_by_member,
        "copy_pairings_signed": copy_pairings,
        "same_copy_adj": same_copy_adj,
        "total_sum_triangles": total_sum_tris,
        "total_graph_triangles": total_graph_tris,
        "sum_triangle_types": [
            {"classes": list(k), "count": v}
            for k, v in sorted(sum_tri_counts.items(), key=lambda kv: (-kv[1], kv[0]))
        ],
        "graph_triangle_types_top": [
            {"classes": list(k), "count": v}
            for k, v in sorted(graph_tri_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:25]
        ],
    }


def part2_cosets(M, chis, root_sm_class, by_h):
    """Part 2: All 135 light half-points and 120 root cosets mod 2*E8, and their mod-2 root splits."""
    h2_vecs = by_h[2]
    assert len(h2_vecs) == 2160

    def mod2_key(v):
        return tuple(x & 1 for x in v)

    light_cosets = defaultdict(list)
    for v in h2_vecs:
        light_cosets[mod2_key(v)].append(v)
    assert len(light_cosets) == 135
    assert all(len(vs) == 16 for vs in light_cosets.values())

    root_cosets = defaultdict(list)
    for r in e8.ROOTS:
        root_cosets[mod2_key(r)].append(r)
    assert len(root_cosets) == 120
    assert all(len(vs) == 2 for vs in root_cosets.values())
    assert len(set(light_cosets) & set(root_cosets)) == 0
    zero_key = (0,) * 8
    assert zero_key not in light_cosets and zero_key not in root_cosets

    # Standard-model sectors for root splits
    rows_by_i = {r["i"]: r for r in M["rows"]}
    SM_ROOT_SECTORS = [
        "colour", "weak", "slab4", "slab5",
        "copy_1", "copy_2", "copy_3", "copy_4",
        "weakpair", "coltrip", "copy_carriers",
    ]
    # Also track fine attributes on the 240 roots
    sector_of = [root_sm_class(r) for r in e8.ROOTS]
    is_matter = [rows_by_i[i]["g"] == "matter" for i in range(240)]
    is_quark_matter = [
        rows_by_i[i]["g"] == "matter" and rows_by_i[i]["mem"] in ("u", "d", "u^c", "d^c")
        for i in range(240)
    ]
    is_lepton_matter = [
        rows_by_i[i]["g"] == "matter" and rows_by_i[i]["mem"] in ("nu", "e", "e^c", "nu^c")
        for i in range(240)
    ]
    is_weak_doublet_matter = [
        rows_by_i[i]["g"] == "matter" and rows_by_i[i]["mem"] in ("u", "d", "nu", "e")
        for i in range(240)
    ]
    is_weak_doublet_all = [abs(rows_by_i[i]["w2"]) == 1 for i in range(240)]
    is_coloured_all = [rows_by_i[i]["c"] != [0, 0] for i in range(240)]
    is_copies123 = [sector_of[i] in ("copy_1", "copy_2", "copy_3") for i in range(240)]
    is_copy4 = [sector_of[i] == "copy_4" for i in range(240)]

    def analyze_coset(kind, key, reps):
        rep = reps[0]
        odd_idx = [i for i, r in enumerate(e8.ROOTS) if (e8.pair(r, rep) & 1) == 1]
        even_idx = [i for i, r in enumerate(e8.ROOTS) if (e8.pair(r, rep) & 1) == 0]
        odd_set = set(odd_idx)
        odd_by_sec = Counter(sector_of[i] for i in odd_idx)
        even_by_sec = Counter(sector_of[i] for i in even_idx)

        # Clean sector splits: sectors that are ALL odd or ALL even
        all_odd_secs = [s for s in SM_ROOT_SECTORS if even_by_sec.get(s, 0) == 0]
        all_even_secs = [s for s in SM_ROOT_SECTORS if odd_by_sec.get(s, 0) == 0]

        # Check specific clean binary cuts
        clean_cuts = []
        tests = [
            ("matter_vs_nonmatter", is_matter),
            ("quarks_matter_subset", is_quark_matter),
            ("leptons_matter_subset", is_lepton_matter),
            ("weak_doublets_matter", is_weak_doublet_matter),
            ("weak_doublets_all_240", is_weak_doublet_all),
            ("coloured_all_240", is_coloured_all),
            ("copies123", is_copies123),
            ("copy4", is_copy4),
        ]
        for label, mask in tests:
            vals_true = {i in odd_set for i in range(240) if mask[i]}
            vals_false = {i in odd_set for i in range(240) if not mask[i]}
            if len(vals_true) == 1 and len(vals_false) == 1 and vals_true != vals_false:
                clean_cuts.append(f"EXACT:{label}(odd={next(iter(vals_true))})")
            elif len(vals_true) == 1:
                clean_cuts.append(f"PURE:{label}(odd={next(iter(vals_true))})")

        sig = tuple((s, odd_by_sec.get(s, 0)) for s in SM_ROOT_SECTORS)
        return {
            "kind": kind,
            "key": list(key),
            "n_odd": len(odd_idx),
            "n_even": len(even_idx),
            "odd_by_sector": {s: odd_by_sec.get(s, 0) for s in SM_ROOT_SECTORS},
            "even_by_sector": {s: even_by_sec.get(s, 0) for s in SM_ROOT_SECTORS},
            "all_odd_sectors": all_odd_secs,
            "all_even_sectors": all_even_secs,
            "clean_cuts": clean_cuts,
            "sig": sig,
        }

    light_records = [analyze_coset("light", k, vs) for k, vs in sorted(light_cosets.items())]
    root_records = [analyze_coset("root", k, vs) for k, vs in sorted(root_cosets.items())]

    assert all((r["n_odd"], r["n_even"]) == (128, 112) for r in light_records)
    assert all((r["n_odd"], r["n_even"]) == (112, 128) for r in root_records)

    # Check alignment with first four (wires.aligned) for all 135 light cosets
    aligned_count = 0
    matter_coset_rec = None
    for rec in light_records:
        key = tuple(rec["key"])
        vs = light_cosets[key]
        lines = sorted({max(v, e8.neg(v)) for v in vs})
        assert len(lines) == 8
        al = wires.aligned(lines)
        rec["aligned_first4"] = al
        if al:
            aligned_count += 1
        if "EXACT:matter_vs_nonmatter(odd=True)" in rec["clean_cuts"]:
            assert matter_coset_rec is None
            matter_coset_rec = rec

    assert matter_coset_rec is not None
    matter_key = tuple(matter_coset_rec["key"])

    # Also check wires.UP (the standard roof frame) mod 2
    up_mods = {mod2_key(u) for u in wires.UP}
    assert len(up_mods) == 1
    up_coset_key = list(next(iter(up_mods)))

    # Inspect ALL 16 square-4 vectors (8 opposite pairs) inside the special matter coset
    special_vecs = sorted(light_cosets[matter_key])
    root_set = set(e8.ROOTS)
    special_pairs = []
    seen_sp = set()
    for v in special_vecs:
        nv = e8.neg(v)
        pk = (min(v, nv), max(v, nv))
        if pk in seen_sp:
            continue
        seen_sp.add(pk)
        # Find all ordered pairs (a, b) of orthogonal roots with a + b = v
        ortho_decomps = []
        for a in e8.ROOTS:
            b = e8.sub(v, a)
            if b in root_set and e8.pair(a, b) == 0:
                ortho_decomps.append({
                    "a_idx": e8.INDEX[a],
                    "a_class": root_sm_class(a),
                    "a_mem": rows_by_i[e8.INDEX[a]]["mem"],
                    "b_idx": e8.INDEX[b],
                    "b_class": root_sm_class(b),
                    "b_mem": rows_by_i[e8.INDEX[b]]["mem"],
                })
        assert len(ortho_decomps) == 14
        decomp_pair_classes = Counter(
            tuple(sorted([d["a_class"], d["b_class"]])) for d in ortho_decomps
        )
        special_pairs.append({
            "v": list(v),
            "neg_v": list(nv),
            "labels": sm_labels(v),
            "n_ordered_ortho_root_pairs": len(ortho_decomps),
            "decomp_classes": {f"{k[0]}+{k[1]}": cnt for k, cnt in sorted(decomp_pair_classes.items())},
            "sample_decomps": ortho_decomps[:4],
        })

    # Group all 135 light cosets and 120 root cosets by signature
    light_sigs = Counter(r["sig"] for r in light_records)
    root_sigs = Counter(r["sig"] for r in root_records)

    # Collect all cosets with any clean cut or pure sector
    interesting_light = [
        {
            "key": r["key"],
            "aligned_first4": r["aligned_first4"],
            "all_odd_sectors": r["all_odd_sectors"],
            "all_even_sectors": r["all_even_sectors"],
            "clean_cuts": r["clean_cuts"],
            "odd_by_sector": r["odd_by_sector"],
        }
        for r in light_records
        if r["clean_cuts"] or r["all_odd_sectors"] or r["all_even_sectors"]
    ]
    interesting_root = [
        {
            "key": r["key"],
            "rep_class": root_sm_class(root_cosets[tuple(r["key"])][0]),
            "rep_idx": e8.INDEX[root_cosets[tuple(r["key"])][0]],
            "all_odd_sectors": r["all_odd_sectors"],
            "all_even_sectors": r["all_even_sectors"],
            "clean_cuts": r["clean_cuts"],
            "odd_by_sector": r["odd_by_sector"],
        }
        for r in root_records
        if r["clean_cuts"] or r["all_odd_sectors"] or r["all_even_sectors"]
    ]

    # Summarize all distinct split signatures for 135 light cosets and 120 root cosets
    def fmt_sigs(sig_counter, recs):
        out = []
        for sig, cnt in sorted(sig_counter.items(), key=lambda kv: (-kv[1], kv[0])):
            ex = next(r for r in recs if r["sig"] == sig)
            out.append({
                "coset_count": cnt,
                "odd_by_sector": dict(sig),
                "all_odd_sectors": ex["all_odd_sectors"],
                "all_even_sectors": ex["all_even_sectors"],
                "clean_cuts": ex["clean_cuts"],
            })
        return out

    return {
        "n_light_cosets": len(light_cosets),
        "n_root_cosets": len(root_cosets),
        "aligned_first4_count": aligned_count,
        "roof_up_coset_key": up_coset_key,
        "roof_up_coset_record": next(r for r in light_records if r["key"] == up_coset_key),
        "special_matter_coset": {
            "key": list(matter_key),
            "aligned_first4": matter_coset_rec["aligned_first4"],
            "is_roof_up_coset": list(matter_key) == up_coset_key,
            "odd_by_sector": matter_coset_rec["odd_by_sector"],
            "even_by_sector": matter_coset_rec["even_by_sector"],
            "eight_pairs": special_pairs,
        },
        "light_signatures_summary": fmt_sigs(light_sigs, light_records),
        "root_signatures_summary": fmt_sigs(root_sigs, root_records),
        "interesting_light_cosets_count": len(interesting_light),
        "interesting_light_cosets": interesting_light,
        "interesting_root_cosets_count": len(interesting_root),
        "interesting_root_cosets": interesting_root,
    }, light_cosets, matter_key


def analyze_inside_vector(v, by_h, h_of, M, chis, chi_of_root, root_sm_class):
    """Exact decomposition into all unordered pairs of web roots r1 + r2 = v (r1 <= r2),
    and all orthogonal web roots r with (r, v) == 0.
    """
    x, L, f = v
    hx = half_sq(x)
    m = L * f - hx
    assert m > 0 and L > 0

    # 1. Bound L1 for pairs r1 + r2 = v with L1 <= L2:
    # From m*L1^2 - m*L*L1 - L^2 <= 0
    L1_list = []
    # Find min L1 >= -L - 5
    L1_min = -1
    while m * L1_min * L1_min - m * L * L1_min - L * L <= 0:
        L1_min -= 1
    L1_min += 1
    for L1 in range(L1_min, L // 2 + 1):
        if L1 == 0 or m * L1 * L1 - m * L * L1 - L * L <= 0:
            L1_list.append(L1)

    pairs_by_levels = defaultdict(list)
    for L1 in L1_list:
        L2 = L - L1
        if L1 == 0:
            # r1 = (a, 0, f1) with a in E8.ROOTS; r2 = (x - a, L, f - f1)
            for a in e8.ROOTS:
                num = m + e8.pair(x, a)
                if num % L == 0:
                    f1 = num // L
                    f2 = f - f1
                    x2 = e8.sub(x, a)
                    r1 = (a, 0, f1)
                    r2 = (x2, L2, f2)
                    assert web_sq(r1) == 2 and web_sq(r2) == 2
                    pairs_by_levels[(L1, L2)].append((r1, r2))
        elif L1 > 0:
            # 1 <= L1 <= L2, both > 0: h1 = 1 + L1*f1 >= 0 => f1 >= 0 (if L1>=2) or f1 >= -1 (if L1==1)
            # h2 = 1 + L2*f2 >= 0 => f2 >= 0 (if L2>=2) or f2 >= -1 (if L2==1)
            f1_min = -1 if L1 == 1 else 0
            f2_min = -1 if L2 == 1 else 0
            f1_max = f - f2_min
            for f1 in range(f1_min, f1_max + 1):
                f2 = f - f1
                h1 = 1 + L1 * f1
                h2 = 1 + L2 * f2
                assert h1 in by_h and h2 in by_h, f"Need hmax >= {max(h1, h2)}"
                # Iterate over smaller shell
                if len(by_h[h1]) <= len(by_h[h2]):
                    for x1 in by_h[h1]:
                        x2 = e8.sub(x, x1)
                        if h_of.get(x2) == h2:
                            r1 = (x1, L1, f1)
                            r2 = (x2, L2, f2)
                            if L1 == L2 and r1 > r2:
                                continue
                            assert r1 != r2
                            pairs_by_levels[(L1, L2)].append((r1, r2))
                else:
                    for x2 in by_h[h2]:
                        x1 = e8.sub(x, x2)
                        if h_of.get(x1) == h1:
                            r1 = (x1, L1, f1)
                            r2 = (x2, L2, f2)
                            if L1 == L2 and r1 > r2:
                                continue
                            assert r1 != r2
                            pairs_by_levels[(L1, L2)].append((r1, r2))
        else:
            # L1 < 0: -r1 is a root at level -L1 > 0
            # Check if any solution exists via bounded h1
            # From (1/2) pair(x1 - (L1/L)*x)^2 = 1 + m*(L1/L)*(1 - L1/L) = R2
            R2 = F(1) + F(m * L1 * (L - L1), L * L)
            # |x1| <= |L1/L||x| + sqrt(2*R2)
            import math
            max_h1 = int(math.floor((abs(L1) / L * math.sqrt(2 * hx) + math.sqrt(float(2 * R2))) ** 2 / 2)) + 1
            for h1 in range(0, max_h1 + 1):
                if (h1 - 1) % L1 != 0:
                    continue
                f1 = (h1 - 1) // L1
                f2 = f - f1
                h2 = 1 + L2 * f2
                if h2 < 0:
                    continue
                assert h1 in by_h and h2 in by_h, f"Need hmax >= {max(h1, h2)}"
                for x1 in by_h[h1]:
                    x2 = e8.sub(x, x1)
                    if h_of.get(x2) == h2:
                        pairs_by_levels[(L1, L2)].append(((x1, L1, f1), (x2, L2, f2)))

    # 2. Orthogonal roots: |Lr| <= L / sqrt(m)
    import math
    Lr_max = int(math.floor(L / math.sqrt(m)))
    orth_by_L = defaultdict(list)
    for Lr in range(-Lr_max, Lr_max + 1):
        if Lr == 0:
            for a in e8.ROOTS:
                p = e8.pair(a, x)
                if p % L == 0:
                    fr = p // L
                    r = (a, 0, fr)
                    assert web_pair(r, v) == 0 and web_sq(r) == 2
                    orth_by_L[0].append(r)
        else:
            # h(x_r - (Lr/L)*x) = 1 - m*(Lr/L)^2 = R2 >= 0
            R2 = F(1) - F(m * Lr * Lr, L * L)
            assert R2 >= 0
            max_hr = int(math.floor((abs(Lr) / L * math.sqrt(2 * hx) + math.sqrt(float(2 * R2))) ** 2 / 2)) + 1
            for hr in range(0, max_hr + 1):
                if (hr - 1) % Lr != 0:
                    continue
                fr = (hr - 1) // Lr
                assert hr in by_h, f"Need hmax >= {hr}"
                for xr in by_h[hr]:
                    r = (xr, Lr, fr)
                    if web_pair(r, v) == 0:
                        assert web_sq(r) == 2
                        orth_by_L[Lr].append(r)

    # Cross-check with stack.C10 on all pairs and orth roots (spot-check all for accuracy)
    v10 = to_10vec(x, L, f)
    assert stack.form(stack.C10, v10) == -2 * m
    for lv_pair, plist in pairs_by_levels.items():
        for r1, r2 in plist:
            a10 = to_10vec(*r1)
            b10 = to_10vec(*r2)
            assert stack.form(stack.C10, a10) == 2
            assert stack.form(stack.C10, b10) == 2
            assert tuple(p + q for p, q in zip(a10, b10)) == v10
    for Lr, rlist in orth_by_L.items():
        for r in rlist:
            r10 = to_10vec(*r)
            assert stack.form(stack.C10, r10) == 2
            assert stack.form(stack.C10, r10, v10) == 0

    # Classify decompositions by SM name
    SM_CLASSES = [
        "colour", "weak", "slab4", "slab5",
        "copy_1", "copy_2", "copy_3", "copy_4",
        "weakpair", "coltrip", "copy_carriers",
    ]
    rows_by_i = {r["i"]: r for r in M["rows"]}

    stack_root_sm = Counter()
    stack_root_by_f1 = defaultdict(Counter)
    lvl2_net_sm = Counter()
    if (0, L) in pairs_by_levels:
        for r1, r2 in pairs_by_levels[(0, L)]:
            a, _, f1 = r1
            cls = root_sm_class(a)
            stack_root_sm[cls] += 1
            stack_root_by_f1[f1][cls] += 1
            if L == 2:
                # r2 = (x2, 2, f2) sits in a level-2 net if h(x2) % 2 == 1
                x2 = r2[0]
                # Find root in x2 + 2*E8
                # Since h(x2) = 1 + 2*f2 is odd, x2 mod 2 matches a unique root coset
                k2 = tuple(t & 1 for t in x2)
                # Look up via chis
                net_cls = next(c["sm_class"] for c in chis if tuple(t & 1 for t in c["rep"]) == k2)
                lvl2_net_sm[net_cls] += 1

    # Classify 1+1 place pairs
    place_pair_h = Counter()
    place_root_sm_in_11 = Counter()
    place_11_root_root_combos = Counter()
    if (1, 1) in pairs_by_levels:
        for r1, r2 in pairs_by_levels[(1, 1)]:
            x1, _, _ = r1
            x2, _, _ = r2
            h1, h2 = h_of[x1], h_of[x2]
            place_pair_h[tuple(sorted((h1, h2)))] += 1
            if h1 == 1:
                place_root_sm_in_11[root_sm_class(x1)] += 1
            if h2 == 1:
                place_root_sm_in_11[root_sm_class(x2)] += 1
            if h1 == 1 and h2 == 1:
                c1 = root_sm_class(x1)
                c2 = root_sm_class(x2)
                place_11_root_root_combos[tuple(sorted((c1, c2)))] += 1

    # Classify orthogonal stack roots (Lr == 0)
    orth_stack_sm = Counter()
    for r in orth_by_L.get(0, []):
        orth_stack_sm[root_sm_class(r[0])] += 1

    # Sample charges on 1+1 pairs (count distinct (Q1, Q2) unordered pairs)
    charge_pairs_11 = Counter()
    if (1, 1) in pairs_by_levels:
        for r1, r2 in pairs_by_levels[(1, 1)]:
            q1 = charges.electric(r1[0])
            q2 = charges.electric(r2[0])
            charge_pairs_11[tuple(sorted((q1, q2)))] += 1

    total_pairs = sum(len(v) for v in pairs_by_levels.values())
    total_orth = sum(len(v) for v in orth_by_L.values())

    return {
        "v": [list(x), L, f],
        "h": hx,
        "m": m,
        "square": -2 * m,
        "labels": sm_labels(x),
        "total_pairs": total_pairs,
        "pairs_by_levels": {f"{k[0]}+{k[1]}": len(val) for k, val in sorted(pairs_by_levels.items())},
        "total_orth": total_orth,
        "orth_by_L": {str(k): len(val) for k, val in sorted(orth_by_L.items())},
        "stack_root_sm_in_0_plus_L": {s: stack_root_sm.get(s, 0) for s in SM_CLASSES},
        "stack_root_by_f1": {
            str(f1): {s: cnt.get(s, 0) for s in SM_CLASSES if cnt.get(s, 0) > 0}
            for f1, cnt in sorted(stack_root_by_f1.items())
        },
        "lvl2_net_sm_in_0_plus_2": {s: lvl2_net_sm.get(s, 0) for s in SM_CLASSES} if L == 2 and (0, 2) in pairs_by_levels else None,
        "place_pair_h_in_1_plus_1": {f"{k[0]}+{k[1]}": val for k, val in sorted(place_pair_h.items())},
        "place_root_sm_in_1_plus_1": {s: place_root_sm_in_11.get(s, 0) for s in SM_CLASSES if place_root_sm_in_11.get(s, 0) > 0},
        "place_11_root_root_combos_top": [
            {"pair": f"{k[0]}+{k[1]}", "count": val}
            for k, val in sorted(place_11_root_root_combos.items(), key=lambda kv: (-kv[1], kv[0]))[:15]
        ],
        "charge_pairs_1_plus_1": {
            f"({k[0]}, {k[1]})": val for k, val in sorted(charge_pairs_11.items())
        },
        "orth_stack_sm_at_L0": {s: orth_stack_sm.get(s, 0) for s in SM_CLASSES},
    }


def part3_inside_vectors(M, chis, chi_of_root, root_sm_class, by_h, h_of, light_cosets, matter_key):
    """Part 3: Compare first-kind and second-kind inside vectors for m = 2, 3, 4 across SM names."""
    rows_by_i = {r["i"]: r for r in M["rows"]}
    root_set = set(e8.ROOTS)

    def find_root(pred):
        for i, row in enumerate(M["rows"]):
            if pred(row):
                return e8.ROOTS[row["i"]], row
        raise ValueError("No root found")

    def find_ortho_sum(pred_a, pred_b, pred_sum=None):
        for r1 in M["rows"]:
            if not pred_a(r1):
                continue
            a = e8.ROOTS[r1["i"]]
            for r2 in M["rows"]:
                if not pred_b(r2):
                    continue
                b = e8.ROOTS[r2["i"]]
                if e8.pair(a, b) == 0:
                    s = e8.add(a, b)
                    if pred_sum is not None and not pred_sum(s):
                        continue
                    assert half_sq(s) == 2
                    return s, (r1, r2)
        raise ValueError("No orthogonal pair found")

    # Select named h=2 vectors (square 4)
    # 1. Charge-2 colourless pair (Q = 2, colour = (0,0)): e.g. e^c (Q=1) + Q=1 colourless root (weak W+ or weakpair)
    x_charge2_lepton, (r_ec1, r_ec2) = find_ortho_sum(
        lambda r: r["ck"] == "sixteen" and r["cp"] == [1, 0, 0] and r["mem"] == "e^c",
        lambda r: r["c"] == [0, 0] and F(r["Q"]) == 1,
        lambda s: charges.colour(s) == (0, 0) and charges.electric(s) == 2,
    )
    # 2. Quark-antiquark meson-shaped pair (colourless, Q=0): d + d^c in copy 1
    x_meson, (r_m1, r_m2) = find_ortho_sum(
        lambda r: r["ck"] == "sixteen" and r["cp"] == [1, 0, 0] and r["mem"] in ("u", "d"),
        lambda r: r["ck"] == "sixteen" and r["mem"] in ("u^c", "d^c"),
        lambda s: charges.colour(s) == (0, 0) and charges.electric(s) == 0,
    )
    # 3. Two-quark diquark pair: u of copy 1 + d of copy 1 (or any two quarks in copies)
    x_diquark, (r_dq1, r_dq2) = find_ortho_sum(
        lambda r: r["ck"] == "sixteen" and r["cp"] == [1, 0, 0] and r["mem"] == "u",
        lambda r: r["ck"] == "sixteen" and r["mem"] == "d",
    )
    # 4. Neutral copy-carrier pair: two orthogonal copy-carriers (Q=0, colour=0, T3=0, Y=0)
    x_neutral_carriers, (r_nc1, r_nc2) = find_ortho_sum(
        lambda r: r["g"] == "nocharge",
        lambda r: r["g"] == "nocharge",
    )
    # 5. Gauge carrier pair (gluon + weak W): outside the special matter-sign coset
    x_gauge_carriers, (r_gc1, r_gc2) = find_ortho_sum(
        lambda r: r["g"] == "carriers" and r["mult"] == "(8,1)_{0}",
        lambda r: r["g"] == "carriers" and r["mult"] == "(1,3)_{0}",
    )
    # 6. Special matter-sign coset vector: pick one neutral (Q=0, colour=(0,0)) if any, and also inspect all 16
    special_h2_list = sorted(light_cosets[matter_key])
    sp_neutral = [v for v in special_h2_list if charges.colour(v) == (0, 0) and charges.electric(v) == 0]
    x_special_matter = sp_neutral[0] if sp_neutral else special_h2_list[0]

    h2_cases = [
        ("charge2_lepton_pair", x_charge2_lepton, f"{r_ec1['name']} + {r_ec2['name']}"),
        ("meson_d1_dc1", x_meson, f"{r_m1['name']} + {r_m2['name']}"),
        ("diquark_u1_d1", x_diquark, f"{r_dq1['name']} + {r_dq2['name']}"),
        ("neutral_copy_carrier_pair", x_neutral_carriers, f"{r_nc1['name']} + {r_nc2['name']}"),
        ("gauge_carrier_pair", x_gauge_carriers, f"{r_gc1['name']} + {r_gc2['name']}"),
        ("special_matter_sign_coset", x_special_matter, "vector from the unique matter-sign coset (128 odd, 112 even)"),
    ]

    # Select named roots (h=1, square 2) for m = 3
    r_e1, row_e1 = find_root(lambda r: r["ck"] == "sixteen" and r["cp"] == [1, 0, 0] and r["mem"] == "e")
    r_u1, row_u1 = find_root(lambda r: r["ck"] == "sixteen" and r["cp"] == [1, 0, 0] and r["mem"] == "u" and r["c"] == [1, 0])
    r_gluon, row_gluon = find_root(lambda r: r["g"] == "carriers" and r["mult"] == "(8,1)_{0}")
    r_weak, row_weak = find_root(lambda r: r["g"] == "carriers" and r["mult"] == "(1,3)_{0}")
    r_higgs, row_higgs = find_root(lambda r: r["g"] == "weakpair")
    r_cc, row_cc = find_root(lambda r: r["g"] == "nocharge")

    r_cases = [
        ("copy1_electron", r_e1, row_e1["name"]),
        ("copy1_up_quark", r_u1, row_u1["name"]),
        ("gluon", r_gluon, row_gluon["name"]),
        ("weak_W", r_weak, row_weak["name"]),
        ("higgs_shaped", r_higgs, row_higgs["name"]),
        ("copy_carrier", r_cc, row_cc["name"]),
    ]

    # Analyze m = 2
    m2_first = analyze_inside_vector(((0,) * 8, 1, 2), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    m2_second = []
    for label, x_vec, desc in h2_cases:
        res = analyze_inside_vector((x_vec, 2, 2), by_h, h_of, M, chis, chi_of_root, root_sm_class)
        res["case_label"] = label
        res["case_desc"] = desc
        res["coset_key"] = [t & 1 for t in x_vec]
        res["in_special_matter_coset"] = tuple(res["coset_key"]) == matter_key
        m2_second.append(res)

    # Analyze m = 3
    m3_first = analyze_inside_vector(((0,) * 8, 1, 3), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    m3_second = []
    for label, r_vec, desc in r_cases:
        res = analyze_inside_vector((r_vec, 2, 2), by_h, h_of, M, chis, chi_of_root, root_sm_class)
        res["case_label"] = label
        res["case_desc"] = desc
        res["chi_class"] = root_sm_class(r_vec)
        m3_second.append(res)

    # Analyze m = 4 (all three kinds + extra checks)
    m4_first = analyze_inside_vector(((0,) * 8, 1, 4), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    m4_doubled = analyze_inside_vector(((0,) * 8, 2, 2), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    m4_third = []
    for label, x_vec, desc in h2_cases:
        res = analyze_inside_vector((x_vec, 2, 3), by_h, h_of, M, chis, chi_of_root, root_sm_class)
        res["case_label"] = label
        res["case_desc"] = desc
        res["coset_key"] = [t & 1 for t in x_vec]
        res["in_special_matter_coset"] = tuple(res["coset_key"]) == matter_key
        m4_third.append(res)

    # Extra m = 4 checks: (0, 4, 1), (x_h2, 3, 2), and (x_h4_non2r, 2, 4)
    m4_0_4_1 = analyze_inside_vector(((0,) * 8, 4, 1), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    m4_3_2 = analyze_inside_vector((x_special_matter, 3, 2), by_h, h_of, M, chis, chi_of_root, root_sm_class)
    # Find an h=4 vector that is NOT twice a root (sum of e1 + u1? check h)
    x_h4_other = next(v for v in by_h[4] if any(c & 1 for c in v))
    m4_h4_2_4 = analyze_inside_vector((x_h4_other, 2, 4), by_h, h_of, M, chis, chi_of_root, root_sm_class)

    return {
        "m2": {
            "first_kind": m2_first,
            "second_kind": m2_second,
        },
        "m3": {
            "first_kind": m3_first,
            "second_kind": m3_second,
        },
        "m4": {
            "first_kind_0_1_4": m4_first,
            "second_kind_0_2_2": m4_doubled,
            "third_kind_xh2_2_3": m4_third,
            "extra_0_4_1": m4_0_4_1,
            "extra_xh2_3_2": m4_3_2,
            "extra_xh4_non2r_2_4": m4_h4_2_4,
        },
    }


def main():
    t0 = time.time()
    M = standard_model.build()
    chis, chi_of_root, root_sm_class = build_chi_classes(M)

    print("Generating E8 vectors up to h = 7...")
    by_h, h_of = generate_e8_up_to_h(7)
    shell_counts = [len(by_h[h]) for h in range(8)]
    print("E8 shell counts h=0..7:", shell_counts)
    assert shell_counts == [1, 240, 2160, 6720, 17520, 30240, 60480, 82560]

    print("Running Part 1 (120 level-two nets by SM name)...")
    res1 = part1_nets(M, chis, chi_of_root)
    print("  120 nets class counts:", res1["class_counts"])
    print("  Same-copy adjacency:", res1["same_copy_adj"])
    print("  Total sum triangles:", res1["total_sum_triangles"], "graph triangles:", res1["total_graph_triangles"])

    print("Running Part 2 (135 light half-points & 120 root cosets mod 2)...")
    res2, light_cosets, matter_key = part2_cosets(M, chis, root_sm_class, by_h)
    print("  Special matter coset key:", res2["special_matter_coset"]["key"],
          "aligned_first4:", res2["special_matter_coset"]["aligned_first4"],
          "is_roof_up:", res2["special_matter_coset"]["is_roof_up_coset"])
    print("  Aligned first4 count among 135:", res2["aligned_first4_count"])
    print("  Distinct light split signatures:", len(res2["light_signatures_summary"]))
    print("  Distinct root split signatures:", len(res2["root_signatures_summary"]))
    print("  Interesting light cosets:", res2["interesting_light_cosets_count"],
          "Interesting root cosets:", res2["interesting_root_cosets_count"])

    print("Running Part 3 (Inside vectors m = 2, 3, 4 by SM name)...")
    res3 = part3_inside_vectors(M, chis, chi_of_root, root_sm_class, by_h, h_of, light_cosets, matter_key)
    print("  m=2 first:", res3["m2"]["first_kind"]["total_pairs"], res3["m2"]["first_kind"]["total_orth"])
    for c in res3["m2"]["second_kind"]:
        print(f"  m=2 second ({c['case_label']}): pairs={c['total_pairs']} {c['pairs_by_levels']}, orth={c['total_orth']} {c['orth_by_L']}, matter_in_0+2={sum(c['stack_root_sm_in_0_plus_L'][k] for k in ('copy_1','copy_2','copy_3','copy_4'))}")
    print("  m=3 first:", res3["m3"]["first_kind"]["total_pairs"], res3["m3"]["first_kind"]["total_orth"])
    for c in res3["m3"]["second_kind"]:
        print(f"  m=3 second ({c['case_label']}): pairs={c['total_pairs']} {c['pairs_by_levels']}, orth={c['total_orth']} {c['orth_by_L']}")
    print("  m=4 (0,1,4):", res3["m4"]["first_kind_0_1_4"]["total_pairs"], res3["m4"]["first_kind_0_1_4"]["total_orth"])
    print("  m=4 (0,2,2):", res3["m4"]["second_kind_0_2_2"]["total_pairs"], res3["m4"]["second_kind_0_2_2"]["total_orth"])
    for c in res3["m4"]["third_kind_xh2_2_3"]:
        print(f"  m=4 third ({c['case_label']}): pairs={c['total_pairs']} {c['pairs_by_levels']}, orth={c['total_orth']} {c['orth_by_L']}, matter_in_0+2={sum(c['stack_root_sm_in_0_plus_L'][k] for k in ('copy_1','copy_2','copy_3','copy_4'))}")
    print("  m=4 extra (0,4,1):", res3["m4"]["extra_0_4_1"]["total_pairs"], res3["m4"]["extra_0_4_1"]["total_orth"])
    print("  m=4 extra (xh2,3,2):", res3["m4"]["extra_xh2_3_2"]["total_pairs"], res3["m4"]["extra_xh2_3_2"]["total_orth"])
    print("  m=4 extra (xh4_non2r,2,4):", res3["m4"]["extra_xh4_non2r_2_4"]["total_pairs"], res3["m4"]["extra_xh4_non2r_2_4"]["total_orth"])

    out = {
        "run": "run1418",
        "elapsed_seconds": round(time.time() - t0, 3),
        "e8_shell_counts_h0_to_7": shell_counts,
        "part1_120_nets": res1,
        "part2_135_cosets": res2,
        "part3_inside_vectors": res3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"Done in {out['elapsed_seconds']}s -> {out_path}")


if __name__ == "__main__":
    main()
