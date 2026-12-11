"""B7: OddWalksAndTheWalk (sims/batch16/OddWalksAndTheWalk/run.py)

Reconciles run 1876's static odd-walk rungs (1, 3, 5, 7) with Batch 15 B3's dynamic
walk perturbation orders (1, 2, 4, no 3) in tie strength lambda across the same link sets,
plus triangle, pentagon, and triangle+tail graphs generating rungs 3, 5, 7.
"""
import collections
import itertools
import json
import math
import os
import sys
import numpy as np
from scipy.linalg import expm

ROOT_DIR = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, f"{ROOT_DIR}/{p}")

import lib_batch9 as ln9
import lib1659 as LB
import lib03

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
N_ROOT = 240
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
LA = ln9.RA["labels"]
KIND = [l["kind"] for l in LA]
Y5 = [[int(5 * float(v)) for v in l["yp"]] for l in LA]


def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5):
        return ()
    for val in (5, 4, 3):
        if val in a:
            return tuple(i for i in range(5) if abs(v5[i]) == val)
    return ()


SET = [involved(y) for y in Y5]

# Frenkel-Kac sign
E_fk = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j:
            E_fk[i, j] = 1
        elif i < j:
            E_fk[i, j] = int(C[i, j]) % 2


def eps(a, b):
    return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1


PAIRS = list(itertools.combinations(range(5), 2))
PAIR_IDX = {p: k for k, p in enumerate(PAIRS)}
P5 = np.zeros((5, 5), dtype=float)
for m in range(5):
    P5[(m + 1) % 5, m] = 1.0
P10 = np.zeros((10, 10), dtype=float)
for k, (a, b) in enumerate(PAIRS):
    P10[PAIR_IDX[tuple(sorted(((a + 1) % 5, (b + 1) % 5)))], k] = 1.0


def gdist_oddwalk(link_set):
    adj = [[] for _ in range(5)]
    for a, b in link_set:
        adj[a].append(b)
        adj[b].append(a)
    OW = np.full((5, 5), 99)
    for u in range(5):
        dist = {(u, 0): 0}
        fr = [(u, 0)]
        while fr:
            nw = []
            for v, par in fr:
                for w in adj[v]:
                    k = (w, 1 - par)
                    if k not in dist:
                        dist[k] = dist[(v, par)] + 1
                        nw.append(k)
            fr = nw
        for v in range(5):
            if (v, 1) in dist:
                OW[u, v] = dist[(v, 1)]
    return OW


def incidence_rungs(link_set, B=4):
    """Exact L1 incidence walk rungs (run 1876 Rule 2) for targets t in Z^5 with sum(t)=2."""
    side = 2 * B + 1
    dist = np.full((side,) * 5, -1, dtype=np.int16)
    dist[(B,) * 5] = 0
    fr = [(B,) * 5]
    steps = []
    for i, j in link_set:
        v = [0] * 5
        v[i] = v[j] = 1
        steps.append(tuple(v))
        steps.append(tuple(-x for x in v))
    q = collections.deque([( (B,) * 5, 0 )])
    while q:
        cur, d = q.popleft()
        for sv in steps:
            nxt = tuple(cur[k] + sv[k] for k in range(5))
            if all(0 <= c < side for c in nxt) and dist[nxt] < 0:
                dist[nxt] = d + 1
                q.append((nxt, d + 1))

    def lookup(t):
        idx = tuple(int(c) + B for c in t)
        if not all(0 <= c < side for c in idx):
            return 99
        val = int(dist[idx])
        return 99 if val < 0 else val

    up_r = np.zeros((5, 5), dtype=int)
    dn_r = np.zeros((5, 10), dtype=int)
    for p in range(5):
        for q_i in range(5):
            t = [0] * 5
            t[p] += 1
            t[q_i] += 1
            up_r[p, q_i] = lookup(t)
        for j, T in enumerate(PAIRS):
            t = [1] * 5
            t[p] -= 1
            t[T[0]] -= 1
            t[T[1]] -= 1
            dn_r[p, j] = lookup(t)
    return up_r, dn_r


def flavour_mat_kind(kind_nm, G):
    from fractions import Fraction as Fr
    if kind_nm == "lept":
        rows = sorted([i for i in range(N_ROOT) if KIND[i] == "e^c"], key=lambda i: SET[i])
        cols = sorted([i for i in range(N_ROOT) if KIND[i] == "L" and LA[i]["Q"] == -1], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == "L" and LA[h]["Q"] == 0 and SET[h] in G
    elif kind_nm == "up":
        w_q = next(LA[i]["w"] for i in range(N_ROOT) if KIND[i] == "Q")
        w_anti = tuple(-x for x in w_q)
        rows = sorted([i for i in range(N_ROOT) if KIND[i] == "Q" and LA[i]["Q"] == Fr(2, 3) and LA[i]["w"] == w_q], key=lambda i: SET[i])
        cols = sorted([i for i in range(N_ROOT) if KIND[i] == "u^c" and LA[i]["w"] == w_anti], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == "Lbar" and LA[h]["Q"] == 0 and SET[h] in G
    else:
        w_q = next(LA[i]["w"] for i in range(N_ROOT) if KIND[i] == "Q")
        w_anti = tuple(-x for x in w_q)
        rows = sorted([i for i in range(N_ROOT) if KIND[i] == "Q" and LA[i]["Q"] == Fr(-1, 3) and LA[i]["w"] == w_q], key=lambda i: SET[i])
        cols = sorted([i for i in range(N_ROOT) if KIND[i] == "d^c" and LA[i]["w"] == w_anti], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == "L" and LA[h]["Q"] == 0 and SET[h] in G

    M = np.zeros((len(rows), len(cols)), dtype=int)
    h_list = [h for h in range(N_ROOT) if h_test(h)]
    for a_i, r_idx in enumerate(rows):
        for b_i, c_idx in enumerate(cols):
            sm = tuple(int(x) for x in (R[r_idx] + R[c_idx]))
            for h in h_list:
                if tuple(int(x) for x in (-R[h])) == sm:
                    M[a_i, b_i] += eps(R[r_idx], R[c_idx])
    return M


def walk_orders_5place(M):
    nr, nc = M.shape
    H0 = np.zeros((nr + nc, nr + nc), dtype=complex)
    H0[:nr, nr:] = M
    H0[nr:, :nr] = M.T
    Pr = P5 if nr == 5 else P10
    Pc = P5 if nc == 5 else P10
    P_np = np.block([[Pr, np.zeros((nr, nc))], [np.zeros((nc, nr)), Pc]]).astype(complex)
    lams = [3e-3, 1e-2, 3e-2]
    evals_by_lam = []
    for lam in lams:
        U5 = np.linalg.matrix_power(P_np @ expm(-1j * lam * H0), 5)
        evals_by_lam.append(np.sort(np.abs(np.angle(np.linalg.eigvals(U5)))))
    orders = collections.Counter()
    for idx in range(nr + nc):
        a1, a3 = evals_by_lam[0][idx], evals_by_lam[2][idx]
        if a3 < 1e-11:
            orders["never"] += 1
        else:
            slope = math.log(a3 / max(a1, 1e-16)) / math.log(lams[2] / lams[0])
            orders[f"O(lam^{round(slope)})"] += 1
    return dict(sorted(orders.items()))


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B7: OddWalksAndTheWalk ===\n")

    test_sets = [
        ("fixed_34", {(3, 4)}),
        ("34_plus_01", {(3, 4), (0, 1)}),
        ("34_plus_02", {(3, 4), (0, 2)}),
        ("34_plus_12", {(3, 4), (1, 2)}),
        ("path_01234", {(0, 1), (1, 2), (2, 3), (3, 4)}),
        ("triangle_012", {(0, 1), (1, 2), (0, 2)}),
        ("pentagon_01234", {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}),
        ("tri_plus_tail", {(0, 1), (1, 2), (0, 2), (2, 3), (3, 4)}),
    ]

    summary = {}
    for name, lset in test_sets:
        up_r, dn_r = incidence_rungs(lset)
        ow = gdist_oddwalk(lset)
        up_hist = dict(sorted(collections.Counter(int(x) for x in up_r.flatten() if x < 99).items()))
        dn_hist = dict(sorted(collections.Counter(int(x) for x in dn_r.flatten() if x < 99).items()))
        log(f"--- Link set: {name} = {sorted(lset)} ---")
        log(f"  Static odd-walk rungs (<99): UP={up_hist}, DN/LP={dn_hist}")
        sec_res = {}
        for knm in ("up", "down", "lept"):
            M = flavour_mat_kind(knm, lset)
            ords = walk_orders_5place(M)
            sv = [round(float(x), 4) for x in np.linalg.svd(M, compute_uv=False) if x > 1e-9]
            log(f"  5-place walk {knm:4s}: nonzero sv(M)={len(sv)} ({sv}), walk lam-orders={ords}")
            sec_res[knm] = {"n_nonzero_sv_M": len(sv), "walk_orders": ords}
        summary[name] = {"up_rungs": up_hist, "dn_rungs": dn_hist, "walk": sec_res}

    # Check ALL 1023 non-empty link sets in 5-place model for ANY O(lam^3) mode!
    all_orders_seen = collections.Counter()
    sets_with_3 = []
    for mask in range(1, 1024):
        lset = {PAIRS[i] for i in range(10) if (mask >> i) & 1}
        for knm in ("up", "down", "lept"):
            M = flavour_mat_kind(knm, lset)
            ords = walk_orders_5place(M)
            for k_ord, cnt in ords.items():
                all_orders_seen[k_ord] += cnt
            if "O(lam^3)" in ords:
                sets_with_3.append((sorted(lset), knm, ords))

    log(f"\n=== Exhaustive 1023 link-set check (5-place model U5) ===")
    log(f"  Aggregate eigenvalue order distribution across 1023 x 3 = 3069 models: {dict(sorted(all_orders_seen.items()))}")
    log(f"  Number of cases with O(lam^3): {len(sets_with_3)} (sample: {sets_with_3[:5]})")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"sets": summary, "exhaustive_1023_orders": dict(all_orders_seen), "cases_with_3": len(sets_with_3)}, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
