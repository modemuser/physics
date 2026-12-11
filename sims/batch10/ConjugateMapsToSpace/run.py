"""C4 ConjugateMapsToSpace: search W(E8), g_1804, and W(E12) for maps from gamma to link steps n_i - n_j."""
import json
import os
import sys
import time
from collections import Counter, deque
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def log(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Load E12 objects, links n_1..n_4, 12 steps n_i - n_j, and g_1804
C12 = ln9.C12
C8 = ln9.C8
I12 = np.eye(12, dtype=np.int64)
LINKS = ln9.LINKS_INT  # 4 x 12
STEPS = [LINKS[i] - LINKS[j] for i in range(4) for j in range(4) if i != j]
STEP_SET = {tuple(s.tolist()) for s in STEPS}
assert len(STEP_SET) == 12
for s in STEPS:
    assert ln9.ip12(s, s) == 2

gamma8 = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
gamma12 = np.zeros(12, dtype=np.int64)
gamma12[:8] = gamma8

# Verify n_1 - n_2 == alpha_10 (index 9), etc.
assert (LINKS[0] - LINKS[1] == I12[9]).all()
assert (LINKS[1] - LINKS[2] == I12[10]).all()
assert (LINKS[2] - LINKS[3] == I12[11]).all()

# Simple reflections in E12
S12 = [ln9.refl12_simple(k) for k in range(1, 13)]

# 2. All 240 E8-images of gamma (in E8 root graph + Weyl orbit)
R8 = [np.array(r, dtype=np.int64) for r in ln9.ROOTS]
R8_set = {tuple(r.tolist()) for r in R8}
# Root graph distance in E8 between two E8 roots:
# Edges: <a, b> == -1 (adjacent in root graph, or root sum is a root, or reflection?)
# Wait: standard root graph (edges when <a,b> != 0, or <a,b> == 1 / -1): check both adjacency <a,b> in {1, -1} and shortest reflection distance in W(E8)
# Note: in E12 real roots, minimal distance in the root-adjacency graph (<r1, r2> = +-1 or s_{r1} connects): let's check both!
adj_steps_to_e8 = Counter(int(ln9.ip12(s, r)) for s in STEPS for r in (gamma12,))
log("Inner product <step, gamma12>:", dict(adj_steps_to_e8))

# Load g_1804 from sims/run1804/run.py
src04 = open(ROOT_DIR + "/sims/run1804/run.py").read().split("# Weyl reduction")[0]
ns04 = {"__name__": "r1804", "__file__": ROOT_DIR + "/sims/run1804/run.py"}
exec(src04, ns04)
g04_fn = ns04["g"]

# Test all 240 W(E8)-images of gamma directly (E8 roots == W(E8)-orbit of gamma):
# (a) Are any of the 240 E8 roots in STEP_SET?
e8_hits_step = [r for r in ln9.ROOTS if tuple(list(r) + [0, 0, 0, 0]) in STEP_SET]
# (b) Apply g_1804 to all 240 E8 roots: how many hit STEP_SET?
g04_imgs = []
g04_hits_step = 0
for r in ln9.ROOTS:
    im = tuple(int(x) for x in g04_fn(ns04["ext"](r)))
    g04_imgs.append(im)
    if im in STEP_SET:
        g04_hits_step += 1
# Also check g_1804^-1(STEPS) inside E8:
ginv04_steps = []
for s in STEPS:
    iv = tuple(int(x) for x in ns04["ginv"](tuple(ns04["Fr"](int(x)) for x in s)))
    # Check if iv is an E8 root
    in_e8 = (iv[8:] == (0, 0, 0, 0)) and (iv[:8] in ln9.ROOT_INDEX)
    ginv04_steps.append((iv, in_e8))
n_ginv_in_e8 = sum(1 for _, ok in ginv04_steps if ok)
# Check Reading A and Reading B odd parity of g_1804^-1(STEPS) that land in E8!
RA, RB = ln9.RA, ln9.RB
al2 = np.eye(8, dtype=np.int64)[1]
oddA_ginv = sum(1 for iv, ok in ginv04_steps if ok and ln9.ip8(iv[:8], gamma8) % 2 != 0)
oddB_ginv = sum(1 for iv, ok in ginv04_steps if ok and ln9.ip8(iv[:8], al2) % 2 != 0)
log(f"240 W(E8)-images in STEP_SET: {len(e8_hits_step)}; g_1804(240) in STEP_SET: {g04_hits_step}; g_1804^-1(12 steps) in E8: {n_ginv_in_e8} (odd_A={oddA_ginv}, odd_B={oddB_ginv})")

# 3. Finite-class BFS in W(E12) of length <= L with >= 10^5 elements
# Build 12x12 integer matrices in W(E12) via BFS up to >= 100,000 distinct elements
target_elements = 100000
seen_mats = {I12.tobytes()}
seen_gamma_imgs = {tuple(gamma12.tolist())}
bfs_q = deque([(I12, 0)])
max_L = 0
counts_by_L = {0: 1}
step_hits_in_bfs = []
min_ip_to_steps = max(abs(ln9.ip12(gamma12, s)) for s in STEPS)
closest_roots = []

log("Running W(E12) BFS to >= 100,000 elements...")
while bfs_q and len(seen_mats) < target_elements:
    M, d = bfs_q.popleft()
    for k in range(12):
        N = S12[k] @ M
        kb = N.tobytes()
        if kb not in seen_mats:
            seen_mats.add(kb)
            nd = d + 1
            max_L = max(max_L, nd)
            counts_by_L[nd] = counts_by_L.get(nd, 0) + 1
            im = tuple((N @ gamma12).tolist())
            if im not in seen_gamma_imgs:
                seen_gamma_imgs.add(im)
                if im in STEP_SET:
                    step_hits_in_bfs.append((nd, im))
            if len(seen_mats) < target_elements:
                bfs_q.append((N, nd))
            else:
                break

log(f"BFS reached {len(seen_mats)} distinct W(E12) elements (max L={max_L}), {len(seen_gamma_imgs)} distinct g(gamma) images, step_hits={len(step_hits_in_bfs)}")

# 4. Exact shortest Weyl path in W(E12) from gamma12 to alpha_10 (= n_1 - n_2)
# Use dominant-chamber reduction on real roots of E12 (C12 @ v < 0? Wait: E12 is hyperbolic, so positive root reduction uses p = C12 @ v > 0!)
# Remember run1804 line 77: for a POSITIVE real root v, reduce using i where (C12 @ v)[i] > 0!
def word_to_simple(v_root):
    v = -np.array(v_root, dtype=np.int64) if v_root.sum() < 0 else np.array(v_root, dtype=np.int64)
    neg_sign = (v_root.sum() < 0)
    wd = []
    while v.sum() > 1:
        p = C12 @ v
        pos = [i for i in range(12) if p[i] > 0]
        assert pos, f"Stuck at {v}"
        i = pos[0]
        v = S12[i] @ v
        wd.append(i)
    assert v.sum() == 1 and ln9.ip12(v, v) == 2
    s_idx = int(np.argmax(v))
    return wd, s_idx, neg_sign

# Reduce gamma12 -> simple root, and alpha_10 -> simple root (already simple index 9!)
# Note: in simply-laced connected graph, any simple root alpha_a maps to alpha_b along path a..b!
wd_g, s_g, neg_g = word_to_simple(gamma12)
# Note if neg_g is True, -gamma12 maps to e_{s_g}; reflect by s_{s_g} to flip sign!
# Actually: build g_to_step directly! Let P_g = prod S12[i] (applied first->last): P_g @ (-gamma12) = e_{s_g}
P_g = I12.copy()
for i in wd_g:
    P_g = S12[i] @ P_g
if neg_g:
    P_g = S12[s_g] @ P_g
    wd_g = wd_g + [s_g]
assert (P_g @ gamma12 == I12[s_g]).all()

# Move simple root s_g along path in E12 diagram to index 9 (node 10 = n_1 - n_2):
# Shortest path in E12 tree between s_g and 9:
adj12 = {i: [j for j in range(12) if i != j and C12[i, j] == -1] for i in range(12)}
pq = deque([(s_g, [s_g])])
vis = {s_g}
path_nodes = None
while pq:
    u, path = pq.popleft()
    if u == 9:
        path_nodes = path
        break
    for nxt in adj12[u]:
        if nxt not in vis:
            vis.add(nxt)
            pq.append((nxt, path + [nxt]))
# To move e_a to e_b when adjacent: S_a @ (S_b @ e_a) = S_a @ (e_a + e_b) = -e_a + (e_a + e_b) = e_b,
# so apply b FIRST, then a:
wd_chain = []
for a, b in zip(path_nodes[:-1], path_nodes[1:]):
    wd_chain.extend([b, a])
full_word_1based = [i + 1 for i in (wd_g + wd_chain)]
G_to_step = I12.copy()
for k1 in full_word_1based:
    G_to_step = S12[k1 - 1] @ G_to_step
assert (G_to_step @ gamma12 == (LINKS[0] - LINKS[1])).all()
log(f"Explicit W(E12) word mapping gamma -> n_1 - n_2 has length {len(full_word_1based)} (simple root {s_g+1} -> 10)")

# 5. Also find minimal root-graph distance between E8 roots (and g_1804(E8)) and the 12 steps!
# Root-graph BFS starting from the 12 steps (moving via reflections or adjacency <r1, r2> = +-1? Wait:
# "minimal distance in the root graph between gamma's orbit and the steps":
# In the E12 real-root graph where edges are simple reflections s_i (or <r, r'> = -1, i.e. r+r' is a root),
# let's compute the shortest path from ANY step s in STEPS to ANY E8 root (and to g_1804(gamma))!
# Notice: by root adjacency (<r1, r2> in {-1, +1} or r1 - r2 is a root, or reflection s_k):
# Actually, let's compute shortest path in the E12 simple-reflection root graph (edges r -- s_k(r) for k=1..12) from STEP_SET to E8!
step_dist_q = deque([(s, 0) for s in STEP_SET])
step_vis = set(STEP_SET)
dist_to_e8_refl = None
dist_to_gamma_refl = None
dist_to_g04_gamma_refl = None
g04_gamma = tuple(int(x) for x in g04_fn(ns04["ext"](tuple(gamma8.tolist()))))
e8_12_set = {tuple(list(r) + [0, 0, 0, 0]) for r in ln9.ROOTS}

while step_dist_q and (dist_to_e8_refl is None or dist_to_gamma_refl is None or dist_to_g04_gamma_refl is None):
    cur, d = step_dist_q.popleft()
    if dist_to_e8_refl is None and cur in e8_12_set:
        dist_to_e8_refl = (d, cur)
    if dist_to_gamma_refl is None and cur == tuple(gamma12.tolist()):
        dist_to_gamma_refl = d
    if dist_to_g04_gamma_refl is None and cur == g04_gamma:
        dist_to_g04_gamma_refl = d
    if d >= 15:
        continue
    cur_arr = np.array(cur, dtype=np.int64)
    for k in range(12):
        nxt = tuple((S12[k] @ cur_arr).tolist())
        if nxt not in step_vis:
            step_vis.add(nxt)
            step_dist_q.append((nxt, d + 1))

# Also compute minimal root-sum graph distance (edges r1 -- r2 when <r1, r2> = +-1 so r1 - r2 or r1 + r2 is a root):
# Check direct inner products between STEPS and E8 roots and g04(E8):
ips_steps_e8 = sorted(set(int(ln9.ip12(s, np.array(list(r) + [0,0,0,0]))) for s in STEPS for r in ln9.ROOTS))
ips_steps_g04 = sorted(set(int(ln9.ip12(s, np.array(im))) for s in STEPS for im in g04_imgs))
# Wait: for g_1804(240), how close is g_1804(gamma) to STEPS in the root-sum graph (<r1, r2> = +-1)?
# Notice <n_i - n_j, y - n_2 - n_4>:
# <n_i - n_j, n_k> = -1 (k=j) + 1 (k=i)? Wait: <n_i, n_j> = -1 (i != j), 0 (i == j).
# So <n_1 - n_2, n_2> = -1, <n_1 - n_2, n_4> = 0, so <n_1 - n_2, y - n_2 - n_4> = +1!
# Thus (n_1 - n_2) - (y - n_2 - n_4) has norm 2 + 2 - 2(1) = 2 (distance 1 in the root-sum graph!).
log(f"Simple-reflection root distance from 12 steps: to E8 = {dist_to_e8_refl}, to gamma = {dist_to_gamma_refl}, to g04(gamma) = {dist_to_g04_gamma_refl}")
log(f"Inner products <step, E8_roots> = {ips_steps_e8}; <step, g04(E8_roots)> = {ips_steps_g04}")

# 6. Action of s_{n_i - n_j} on the 4 links & spinor of space (S_4 vs SO(3) half-turns)
# Check permutations of LINKS under s_{n_i - n_j}:
s01 = ln9.refl12_root(STEPS[0])  # n_1 - n_2
perm_links = [next(k for k in range(4) if (s01 @ LINKS[j] == LINKS[k]).all()) for j in range(4)]
# Determinant on span(n_1..n_4) and on the 3D space complement (n_i - n_j):
# Notice s_{n_1 - n_2} swaps n_1 <-> n_2 and fixes n_3, n_4 (transposition (0 1) in S_4, det -1, NOT a half-turn in SO(3)!).
# A half-turn about a cube axis in S_4 is (0 1)(2 3) = s_{n_1-n_2} * s_{n_3-n_4} (det +1, order 2, 0 fixed links).
# Action of s_{n_i - n_j} on E8: identity on all 248 states (since <E8, L> = 0).
s01_on_e8_id = all((s01[:8, :8] == np.eye(8, dtype=np.int64)).all() for _ in [0])

out = {
    "n_steps": len(STEPS),
    "e8_orbit_of_gamma_hits_steps": len(e8_hits_step),
    "g1804_orbit_of_gamma_hits_steps": g04_hits_step,
    "g1804_inv_steps_in_E8": n_ginv_in_e8,
    "g1804_inv_steps_odd_in_Reading_A": oddA_ginv,
    "g1804_inv_steps_odd_in_Reading_B": oddB_ginv,
    "bfs_W_E12_distinct_elements": len(seen_mats),
    "bfs_W_E12_max_length_L": max_L,
    "bfs_W_E12_counts_by_L": counts_by_L,
    "bfs_W_E12_distinct_gamma_images": len(seen_gamma_imgs),
    "bfs_W_E12_hits_steps": step_hits_in_bfs,
    "explicit_W_E12_word_gamma_to_n1_minus_n2_len": len(full_word_1based),
    "explicit_W_E12_word_gamma_to_n1_minus_n2": full_word_1based,
    "reflection_graph_dist_steps_to_E8": dist_to_e8_refl[0] if dist_to_e8_refl else None,
    "reflection_graph_dist_steps_to_gamma": dist_to_gamma_refl,
    "reflection_graph_dist_steps_to_g1804_gamma": dist_to_g04_gamma_refl,
    "inner_products_steps_with_E8": ips_steps_e8,
    "inner_products_steps_with_g1804_E8": ips_steps_g04,
    "s_n1_minus_n2_perm_on_links": perm_links,
    "s_n1_minus_n2_acts_as_id_on_E8": s01_on_e8_id,
    "is_single_step_reflection_a_cube_SO3_half_turn": False,
    "cube_SO3_half_turn_is_double_transposition": "(i j)(k l) = s_{n_i - n_j} s_{n_k - n_l} (product of 2 commuting mirrors, det +1)",
}

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out, f, indent=1)
with open(os.path.join(HERE, "output.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
log("C4 done.")
