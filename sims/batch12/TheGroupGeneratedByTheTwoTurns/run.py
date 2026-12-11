#!/usr/bin/env python3
"""B13: TheGroupGeneratedByTheTwoTurns (word distances in <W, H> and closures <W^k, H^k> for k | 30)."""
import sys, json, collections, time
from pathlib import Path
import numpy as np

sys.path.insert(0, "<local-path>")
from common import R, C8, PR, IDX, NEG, Wm, Hm, THETA8, perm_of

OUT_DIR = Path(__file__).resolve().parent


def cycle_type(perm):
    n = len(perm)
    seen = bytearray(n)
    cts = []
    for i in range(n):
        if seen[i]:
            continue
        c = 0
        j = i
        while not seen[j]:
            seen[j] = 1
            j = int(perm[j])
            c += 1
        cts.append(c)
    return dict(sorted(collections.Counter(cts).items()))


def perm_order(perm):
    cts = cycle_type(perm)
    ord_ = 1
    for c in cts:
        ord_ = int(np.lcm(ord_, c))
    return ord_


def bfs_root_words(roots_named, gens, max_len=8):
    """Shortest words in gens (on 240 roots) from every root in roots_named up to max_len."""
    n = 240
    # Precompute pairwise distances from each named root
    dist_map = {}
    for sname, sidx in roots_named.items():
        seen = {sidx: ""}
        frontier = [(sidx, "")]
        for d in range(1, max_len + 1):
            nxt = []
            for u, wd in frontier:
                for gname, gp in gens:
                    v = int(gp[u])
                    if v not in seen:
                        nwd = f"{gname} {wd}".strip()  # left-acting composition: M_new * ... * s
                        seen[v] = nwd
                        nxt.append((v, nwd))
            frontier = nxt
            if not frontier:
                break
        dist_map[sname] = seen

    pairs = {}
    for sname in roots_named:
        pairs[sname] = {}
        for tname, tidx in roots_named.items():
            if tidx in dist_map[sname]:
                wd = dist_map[sname][tidx]
                ln = 0 if wd == "" else len(wd.split())
                pairs[sname][tname] = {"dist": ln, "word_left_act": wd if wd else "1"}
            else:
                pairs[sname][tname] = {"dist": f">{max_len}", "word_left_act": None}
    return pairs


def bfs_group_closure(gens, cap=100000):
    """BFS closure on Fin 240 permutations (stored as bytes) up to `cap` elements."""
    id_p = bytes(range(240))
    gen_arrs = [np.asarray(g, dtype=np.uint8) for g in gens]
    seen = {id_p}
    queue = collections.deque([id_p])
    hit_cap = False
    while queue:
        cur = queue.popleft()
        cur_arr = np.frombuffer(cur, dtype=np.uint8)
        for g in gen_arrs:
            nxt = g[cur_arr].tobytes()
            if nxt not in seen:
                seen.add(nxt)
                if len(seen) >= cap:
                    hit_cap = True
                    return seen, hit_cap
                queue.append(nxt)
    return seen, hit_cap


def main():
    t0 = time.time()
    Wp = perm_of(Wm)
    Hp = perm_of(Hm)
    Wip = perm_of(np.linalg.matrix_power(Wm, 29))
    Hip = perm_of(np.linalg.matrix_power(Hm, 29))

    # Identify true gamma, alpha_2, alpha_5, theta
    W15 = np.linalg.matrix_power(Wm, 15)
    gam_pos = [i for i in range(240) if (W15 @ R[i] == -R[i]).all() and (Wm @ R[i] == -R[i]).all() and sum(int(x) for x in R[i]) > 0][0]
    gam_neg = int(NEG[gam_pos])
    a2_pos = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
    a2_neg = int(NEG[a2_pos])
    a5_pos = IDX[(0, 0, 0, 0, 1, 0, 0, 0)]
    a5_neg = int(NEG[a5_pos])
    th_pos = IDX[tuple(int(x) for x in THETA8)]
    th_neg = int(NEG[th_pos])

    named = {
        "+gamma": gam_pos,
        "-gamma": gam_neg,
        "+alpha_2": a2_pos,
        "-alpha_2": a2_neg,
        "+alpha_5": a5_pos,
        "-alpha_5": a5_neg,
        "+theta": th_pos,
        "-theta": th_neg,
    }

    gens = [("W", Wp), ("W^-1", Wip), ("H", Hp), ("H^-1", Hip)]
    word_dists = bfs_root_words(named, gens, max_len=8)

    # Check exact pairing <gamma, alpha_2> and generator matrix properties for W^15, H^15
    pair_gam_a2 = int(PR[gam_pos, a2_pos])

    # Part (2) and (3): Subgroups <W^k, H^k> for divisors k of 30
    cap = 100000
    divisors = [1, 2, 3, 5, 6, 10, 15, 30]
    subgroups = {}
    for k in divisors:
        Wk = perm_of(np.linalg.matrix_power(Wm, k))
        Hk = perm_of(np.linalg.matrix_power(Hm, k))
        Wk_inv = perm_of(np.linalg.matrix_power(Wm, 30 - k)) if k < 30 else Wk
        Hk_inv = perm_of(np.linalg.matrix_power(Hm, 30 - k)) if k < 30 else Hk
        prod_WH = Wk[Hk]
        comm_WH = Wk[Hk][Wk_inv][Hk_inv]

        # Fixed roots count for W^k, H^k, and joint fixed roots
        fix_W = int((Wk == np.arange(240)).sum())
        fix_H = int((Hk == np.arange(240)).sum())
        fix_both = int(((Wk == np.arange(240)) & (Hk == np.arange(240))).sum())
        # Rank of common fixed roots
        fix_both_idx = np.where((Wk == np.arange(240)) & (Hk == np.arange(240)))[0]
        fix_both_rank = int(np.linalg.matrix_rank(R[fix_both_idx])) if len(fix_both_idx) > 0 else 0

        grp_gens = [Wk, Hk]
        if k < 15:
            grp_gens.extend([Wk_inv, Hk_inv])
        elements, hit_cap = bfs_group_closure(grp_gens, cap=cap)

        entry = {
            "k": k,
            "order_W_k": 30 // k,
            "order_H_k": 30 // k,
            "cycle_type_W_k": cycle_type(Wk),
            "cycle_type_H_k": cycle_type(Hk),
            "order_Wk_Hk": perm_order(prod_WH),
            "cycle_type_Wk_Hk": cycle_type(prod_WH),
            "order_commutator": perm_order(comm_WH),
            "fixed_roots_W_k": fix_W,
            "fixed_roots_H_k": fix_H,
            "joint_fixed_roots": fix_both,
            "joint_fixed_rank": fix_both_rank,
            "hit_bfs_cap": hit_cap,
            "order_or_lower_bound": f">{cap}" if hit_cap else len(elements),
        }
        if not hit_cap:
            elem_orders = collections.Counter(perm_order(np.frombuffer(e, dtype=np.uint8)) for e in elements)
            entry["element_orders"] = dict(sorted(elem_orders.items()))
            # Check how many roots are in non-trivial orbits
            moved = set()
            for e in elements:
                arr = np.frombuffer(e, dtype=np.uint8)
                moved.update(int(i) for i in range(240) if arr[i] != i)
            entry["roots_moved"] = len(moved)
        subgroups[str(k)] = entry

    results = {
        "named_roots": {k: {"idx": int(v), "coords": R[v].tolist()} for k, v in named.items()},
        "pairing_gamma_alpha2": pair_gam_a2,
        "bfs_cap": cap,
        "shortest_words_max8": word_dists,
        "subgroups_divisors_of_30": subgroups,
        "elapsed_s": round(time.time() - t0, 2),
    }

    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"Named roots: +gamma={R[gam_pos].tolist()}, +alpha_2={R[a2_pos].tolist()}, +alpha_5={R[a5_pos].tolist()}, +theta={R[th_pos].tolist()}",
        f"<+gamma, +alpha_2> = {pair_gam_a2}",
        "",
        "Shortest words (dist <= 8) in <W, H> on 240 roots:",
    ]
    focus = ["+gamma", "+alpha_2", "+alpha_5", "+theta", "-gamma", "-alpha_2"]
    for s in focus:
        row = "  " + s + " -> " + ", ".join(
            f"{t}:{word_dists[s][t]['dist']}({word_dists[s][t]['word_left_act']})"
            for t in ["+gamma", "-gamma", "+alpha_2", "-alpha_2", "+alpha_5", "+theta"]
        )
        lines.append(row)
    lines.append("")
    lines.append(f"Subgroups <W^k, H^k> for k | 30 (BFS cap={cap}):")
    for k in divisors:
        e = subgroups[str(k)]
        eo = f" | elem_orders={e['element_orders']}" if not e["hit_bfs_cap"] else ""
        lines.append(
            f"  k={k:2d}: |G|={str(e['order_or_lower_bound']):>8s} | ord(W^k)={e['order_W_k']:2d} ord(H^k)={e['order_H_k']:2d} "
            f"ord(W^k H^k)={e['order_Wk_Hk']:2d} ord([W^k,H^k])={e['order_commutator']:2d} "
            f"| joint_fix={e['joint_fixed_roots']:3d} (rk {e['joint_fixed_rank']}){eo}"
        )

    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
