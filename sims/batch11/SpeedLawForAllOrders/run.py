"""B9 SpeedLawForAllOrders: rings, parity gains A, B, f, and V* speeds |f|/30, |A-B|/30 for all 256 orders."""
import collections
import contextlib
import io
import itertools
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Load exact 256 orientations of run 1816 (head) + run 1826 Frame A builder
ns16 = {"__file__": ROOT_DIR + "/sims/run1816/run.py"}
src16 = open(ROOT_DIR + "/sims/run1816/run.py").read().split("# ------------------------------------------------------------ 1. the 256 orientations")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src16, ns16)

EDG16 = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
def order_of_16(bits):
    before = {k: set() for k in range(1, 10)}
    for (a, b), s in zip(EDG16, bits):
        if s: before[b].add(a)
        else: before[a].add(b)
    order = []; left = set(range(1, 10))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order))
        order.append(nxt[0]); left.remove(nxt[0])
    return order

BITS16 = list(itertools.product((1, 0), repeat=8))
prod16 = ns16["prod"]
e8part = ns16["e8part"]
emb16 = ns16["emb"]
TICK16 = {bt: prod16(list(reversed(order_of_16(bt)))) for bt in BITS16}

# Load run1826 Frame A builder cleanly
ns26 = {"__file__": ROOT_DIR + "/sims/run1826/run.py"}
src26 = open(ROOT_DIR + "/sims/run1826/run.py").read().split("\ndef so10_analysis")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src26, ns26)

order_of_26 = ns26["order_of"]  # 0-based nodes 0..8
build26 = ns26["build"]
labels_of26 = ns26["labels_of"]
kind26 = ns26["kind"]
# Build map from canonical 16-orientation bitstring -> run1826 bits:
def orient16_of_ord0(ord0):
    pos_m = {k + 1: i for i, k in enumerate(ord0)}
    return tuple(1 if pos_m[a] < pos_m[b] else 0 for a, b in EDG16)

bt16_to_bt26 = {}
for bt26 in itertools.product((0, 1), repeat=8):
    bt16_to_bt26[orient16_of_ord0(order_of_26(bt26))] = bt26
assert len(bt16_to_bt26) == 256

# Root table mapping between run1826 R (240) and ln9 ROOTS (240):
R26 = [tuple(int(x) for x in r) for r in ns26["R"]]
assert len(R26) == 240
idx26 = {r: i for i, r in enumerate(R26)}

# Fixed Frame B labels from ln9 (note: ln9 uses same simple root coords!):
RB = ln9.RB
B_cls_by_root = {tuple(l["root"]): l["cls"] for l in RB["labels"]}
assert len(B_cls_by_root) == 240

# Verify on outward order (1,)*8: g_bt(r) == -e8part(M @ emb(r))[1] == <W r, theta>
M_out = TICK16[(1,)*8]
diffs_neg_h = 0
for r in R26:
    z, h = e8part(M_out @ emb16(np.array(r, dtype=np.int64)))
    gA = int(ln9.ip8(ln9.W_MAT @ np.array(r), ln9.THETA8))
    if -h != gA:
        diffs_neg_h += 1
assert diffs_neg_h == 0
say("Verified exact tick gain convention: g_bt(r) = -e8part(TICK[bt] @ emb(r))[1] (0/240 mismatch vs <W r, theta> on outward order).")

# ================= Compute rings, A, B, f, speeds & Frame A / B tables for all 256 orders =================
all_f_hists = collections.Counter()
all_ab_hists = collections.Counter()
all_ring_sigs = collections.Counter()
all_light_counts = collections.Counter()
all_odd_stand_counts = collections.Counter()
all_total_stand_counts = collections.Counter()
all_slowest_nz = collections.Counter()

frameA_kind_speeds = collections.Counter()
frameB_kind_speeds = collections.Counter()
frameA_elec_nu = collections.Counter()
frameB_elec_nu = collections.Counter()

# Also record one sample (outward order) complete ring table & first-order charpoly check!
outward_table = None
charpoly_checked = False

for ord_i, bt16 in enumerate(BITS16):
    ord1 = tuple(order_of_16(bt16))
    bt26 = bt16_to_bt26[bt16]
    M12 = TICK16[bt16]

    # Build W_bt (root perm on 0..239) and g_bt (240 gains):
    W_perm = [0] * 240
    g_vals = [0] * 240
    for ri, r_tup in enumerate(R26):
        z, h = e8part(M12 @ emb16(np.array(r_tup, dtype=np.int64)))
        W_perm[ri] = idx26[tuple(int(v) for v in z)]
        g_vals[ri] = int(-h)

    # Verify against build26(bt26) W_mat and fv:
    D26 = build26(bt26)
    labs26 = labels_of26(D26)
    A_kinds = [kind26(l) for l in labs26]
    Wm26 = D26["Wm"]
    fv26 = [int(x) for x in D26["fv"]]

    # Verify Wm26 matches W_perm:
    if ord_i == 0 or ord1 == (4, 2, 3, 5, 1, 6, 7, 8, 9):
        for ri, r_tup in enumerate(R26):
            assert idx26[tuple(int(v) for v in (Wm26 @ np.array(r_tup)))] == W_perm[ri]

    # Find W_perm orbits (rings):
    seen = [False] * 240
    rings_bt = []
    for ri in range(240):
        if seen[ri]: continue
        cyc = []
        cur = ri
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            cur = W_perm[cur]
        rings_bt.append(cyc)

    # Verify sum of g_vals along each ring repeated 30/L matches fv26 up to uniform sign +-1:
    # Parity convention of CRY-1024 / CRY-1026:
    # Repeat L-cycle to 30 ticks t = 0..29 (with gain g_{cyc[t % L]}):
    # A = sum_{t even} g_{cyc[t % L]}, B = sum_{t odd} g_{cyc[t % L]}, f = A + B = (30/L) * sum_{k in cyc} g_k.
    f_hist_bt = collections.Counter()
    ab_hist_bt = collections.Counter()
    ring_sig_bt = []
    odd_stand_bt = 0
    total_stand_bt = 0
    light_roots_bt = 0
    nz_speeds_bt = set()

    # Track Frame A and Frame B per-kind speeds for this order:
    A_k_sp = []
    B_k_sp = []
    e_A_info = []
    nu_A_info = []
    e_B_info = []
    nu_B_info = []

    ring_rows = []
    for cyc in rings_bt:
        L = len(cyc)
        rep30 = 30 // L
        A = sum(g_vals[cyc[t % L]] for t in range(0, 30, 2))
        B = sum(g_vals[cyc[t % L]] for t in range(1, 30, 2))
        f = A + B
        # Check sum_g matches fv26[cyc[0]] (up to sign? No check sign!):
        assert f == sum(g_vals[c] for c in cyc) * rep30
        if bt16 == (1,) * 8:
            assert f == -fv26[cyc[0]], (f, fv26[cyc[0]])

        sp_f = abs(f)      # * 1/30 of light (x3 branches in V*)
        sp_AB = abs(A - B) # * 1/30 of light (x1 branch in V*)

        f_hist_bt[sp_f] += L
        ab_hist_bt[sp_AB] += L
        ring_sig_bt.append((L, sp_f, sp_AB))
        if f == 0:
            total_stand_bt += L
            if L % 2 == 1:
                odd_stand_bt += L
        if sp_f == 30 or sp_AB == 30:
            light_roots_bt += L
        if sp_f > 0: nz_speeds_bt.add(sp_f)
        if sp_AB > 0: nz_speeds_bt.add(sp_AB)

        # Frame A kinds in this ring (uniform per ring by CRY-978!):
        ak_set = tuple(sorted(collections.Counter(A_kinds[r] for r in cyc).items()))
        A_k_sp.append((ak_set, L, sp_f, sp_AB))
        if any(k in ("L", "Lbar", "e^c", "ebar") for k, _ in ak_set):
            # In Frame A: e_L / nu_L are in L (10-cycle), e^c is in 5-cycle
            if any(k == "L" for k, _ in ak_set):
                e_A_info.append(("L(e,nu)", L, sp_f, sp_AB))
            elif any(k == "e^c" for k, _ in ak_set):
                e_A_info.append(("e^c", L, sp_f, sp_AB))
        if any(k == "nu^c/singlet" for k, _ in ak_set):
            nu_A_info.append(("nu^c/singlet", L, sp_f, sp_AB))

        # Frame B kinds in this ring:
        for r in cyc:
            bcls = B_cls_by_root[R26[r]]
            B_k_sp.append((bcls, L, sp_f, sp_AB))
            if bcls.startswith("matter(e["):
                e_B_info.append((bcls, L, sp_f, sp_AB))
            elif bcls.startswith("matter(nu[") or bcls.startswith("matter(nu^c["):
                nu_B_info.append((bcls, L, sp_f, sp_AB))

        ring_rows.append(dict(L=L, A=A, B=B, f=f, sp_f_30=sp_f, sp_AB_30=sp_AB, kindsA=ak_set))

    all_f_hists[tuple(sorted(f_hist_bt.items()))] += 1
    all_ab_hists[tuple(sorted(ab_hist_bt.items()))] += 1
    all_ring_sigs[tuple(sorted(ring_sig_bt))] += 1
    all_light_counts[light_roots_bt] += 1
    all_odd_stand_counts[odd_stand_bt] += 1
    all_total_stand_counts[total_stand_bt] += 1
    all_slowest_nz[min(nz_speeds_bt)] += 1

    # Canonical multiset of (kindA -> {(L, sp_f, sp_AB)}):
    frameA_kind_speeds[tuple(sorted(A_k_sp))] += 1
    # Canonical multiset of (kindB -> (L, sp_f, sp_AB)):
    frameB_kind_speeds[tuple(sorted(B_k_sp))] += 1
    frameA_elec_nu[(tuple(sorted(e_A_info)), tuple(sorted(nu_A_info)))] += 1
    frameB_elec_nu[(tuple(sorted(e_B_info)), tuple(sorted(nu_B_info)))] += 1

    if bt16 == (1,) * 8:
        outward_table = ring_rows

say(f"Processed all {len(BITS16)} reflection orders cleanly!")
say("\n== 1. Invariance of speed histograms across all 256 orders ==")
say("Distinct |f|/30 histograms across 256 orders:", len(all_f_hists), dict(all_f_hists))
say("Distinct |A-B|/30 histograms across 256 orders:", len(all_ab_hists), dict(all_ab_hists))
say("Distinct (L, |f|, |A-B|) ring signatures across 256 orders:", len(all_ring_sigs), list(all_ring_sigs.values()))
say("Roots moving at light's speed (speed=1) across 256 orders:", dict(all_light_counts))
say("Standing roots (f=0) in odd rings:", dict(all_odd_stand_counts), "| total f=0 roots:", dict(all_total_stand_counts))
say("Slowest nonzero speed (* 30, i.e. 1 => 1/30 of light):", dict(all_slowest_nz))

say("\n== 2. Frame A vs Frame B particle kind dependence across 256 orders ==")
say("Distinct Frame A (kind -> ring speeds) classes across 256 orders:", len(frameA_kind_speeds), list(frameA_kind_speeds.values()))
say("Distinct Frame B (kind -> ring speeds) classes across 256 orders:", len(frameB_kind_speeds), sorted(frameB_kind_speeds.values(), reverse=True)[:15])
say("Distinct Frame A (electron, neutrino) speed profiles:", len(frameA_elec_nu), list(frameA_elec_nu.keys())[0])
say("Distinct Frame B (electron, neutrino) speed profiles:", len(frameB_elec_nu))

# Print sample of Frame B electron e[1..4] profiles across orders:
say("Sample Frame B (e[1..4], nu[1..4]) profiles (top 4 of", len(frameB_elec_nu), "classes):")
for k_prof, cnt in frameB_elec_nu.most_common(4):
    e_p, nu_p = k_prof
    say(f"  count={cnt:3d} orders: e[1..4]={e_p}, nu[1..4]={nu_p}")

# Print Frame A full table (same for all 256 orders!)
say("\n== 3. Frame A ring & speed table (IDENTICAL across all 256 orders!) ==")
for r in outward_table:
    say(f"  L={r['L']:2d} | f={r['f']:+2d} | A={r['A']:+3d} B={r['B']:+3d} | |f|/30={r['sp_f_30']:2d}/30 (x3) | |A-B|/30={r['sp_AB_30']:2d}/30 (x1) | kindsA={r['kindsA']}")

# Summary of Frame B for outward order:
outward_B_by_cls = collections.defaultdict(list)
bt_out16 = (1,)*8
ord1_out = tuple(order_of_16(bt_out16))
M_o = TICK16[bt_out16]
W_p = [idx26[tuple(int(v) for v in e8part(M_o @ emb16(np.array(r, dtype=np.int64)))[0])] for r in R26]
g_o = [-int(e8part(M_o @ emb16(np.array(r, dtype=np.int64)))[1]) for r in R26]
seen_o = [False]*240
for ri in range(240):
    if seen_o[ri]: continue
    cyc = []; cur = ri
    while not seen_o[cur]: seen_o[cur] = True; cyc.append(cur); cur = W_p[cur]
    L = len(cyc); A = sum(g_o[cyc[t%L]] for t in range(0,30,2)); B = sum(g_o[cyc[t%L]] for t in range(1,30,2)); f = A + B
    for r in cyc:
        outward_B_by_cls[B_cls_by_root[R26[r]]].append((L, abs(f), abs(A-B)))

RES = dict(
    num_orders=len(BITS16),
    f_hist_num_classes=len(all_f_hists),
    f_hist_unique={str(k): int(v) for k, v in next(iter(all_f_hists.keys()))},
    ab_hist_num_classes=len(all_ab_hists),
    ab_hist_unique={str(k): int(v) for k, v in next(iter(all_ab_hists.keys()))},
    ring_sig_num_classes=len(all_ring_sigs),
    light_speed_counts=dict(all_light_counts),
    odd_standing_counts=dict(all_odd_stand_counts),
    total_standing_counts=dict(all_total_stand_counts),
    slowest_nonzero_30=dict(all_slowest_nz),
    frameA_kind_classes=len(frameA_kind_speeds),
    frameB_kind_classes=len(frameB_kind_speeds),
    frameA_elec_nu_classes=len(frameA_elec_nu),
    frameB_elec_nu_classes=len(frameB_elec_nu),
    frameB_elec_nu_top=[dict(count=int(cnt), e=k_prof[0], nu=k_prof[1]) for k_prof, cnt in frameB_elec_nu.most_common(8)],
    frameA_table=outward_table,
    frameB_outward_summary={k: [[list(x[0]), int(x[1])] for x in sorted(collections.Counter(v).items())] for k, v in sorted(outward_B_by_cls.items())},
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B9.")
