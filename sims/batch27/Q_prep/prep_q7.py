"""Verify Q4, Q5, Q7 exact data for Lean formalization."""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from physics.e8 import CARTAN, I8, S, THETA, ROOTS, word
from physics.tick import STANDARD_ORDER, tick_matrix, rings

# Extract all 256 acyclic orientations from Batch9/NoFamilySafeTickFrame or compute by graph acyclic orientations of E9
# Actually E9 has 9 nodes {0..8} with 8 tree edges!
# So every acyclic orientation has an edge orientation bitmask of 8 bits (256 orientations).
# Edges of E9: (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (8,0)
EDGES9 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)]

# Wait: in Batch9, how does bitmask -> order work? Let's just check all 256 acyclic orientations
# as topological sorts of the 8-edge tree! Any two topological sorts of the same orientation
# yield the SAME Coxeter element word(ord) (commuting adjacent disjoint reflections).
def topo_order(orient_bits: int) -> list[int]:
    adj = {i: [] for i in range(9)}
    indeg = {i: 0 for i in range(9)}
    for idx, (u, v) in enumerate(EDGES9):
        # if bit==0: u before v; else v before u
        a, b = (u, v) if ((orient_bits >> idx) & 1) == 0 else (v, u)
        adj[a].append(b)
        indeg[b] += 1
    q = sorted(i for i in range(9) if indeg[i] == 0)
    ord_list = []
    while q:
        x = q.pop(0)
        ord_list.append(x)
        for y in adj[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                q.append(y)
                q.sort()
    assert len(ord_list) == 9
    return ord_list

# In standard order (7, 5, 3, 1, 8, 6, 4, 2, 0), node 7 < 5? Let's check exact W_std matrix and find all 256 conjugators
W_std = np.array(tick_matrix(), dtype=np.int64)
M_std = word(STANDARD_ORDER)
print("M_std == W_std?", np.array_equal(M_std, W_std))

#BFS on <-s0, s1..s7> to find conjugators? Wait: conjugating W_ord by s_k flips node k between sink and source!
# Wait: does EVERY acyclic orientation connect to STANDARD_ORDER via sink/source flips WITHOUT flipping node 8?!
# Wait: E9 is a tree! If you fix node 8 (root of the tree!), wait: you CANNOT flip node 8 unless you hold it fixed!
# Wait: in a tree rooted at node 8, any sink/source at any OTHER node != 8 can be flipped, EXCEPT wait:
# can you reach ALL 256 orientations of an 8-edge tree by ONLY flipping nodes in {0,1,2,3,4,5,6,7} (never node 8)?
# YES!! Root the tree at node 8! To orient edge (a, b) with b farther from 8 than a:
# at depth d descending from leaves inward? Wait: in a tree, the subgraph of descendants of b ONLY touches edge (a,b)!
# Flipping ALL nodes in the subtree under b reverses ONLY the edge (a, b) and leaves every internal edge of the subtree touched twice (unchanged)!!
# THEREFORE every edge orientation bitmask is reached by subset sums of subtrees, using ONLY {0..7} (never node 8)!!
# Wait: let's test that! Build orientation vector for STANDARD_ORDER and test subtree flips!

def get_orient_vec(order):
    pos = {x: i for i, x in enumerate(order)}
    return tuple(0 if pos[u] < pos[v] else 1 for (u, v) in EDGES9)

std_ov = get_orient_vec(STANDARD_ORDER)
print("STANDARD_ORDER orient_vec:", std_ov)

# Actually let's compute the exact sequence of reflections in <-s0, s1..s7> that conjugates W(ord) -> W(STANDARD_ORDER)
# Remember: if node k is FIRST in `order` (`[k] + rest`), then s_k @ W([k] + rest) @ s_k = s_k (rest_prod @ s_k) s_k = rest_prod @ s_k?
# Wait: word(L) = S[L[-1]] @ ... @ S[L[0]].
# So word([k] + rest) = word(rest) @ S[k], and S[k] @ word([k] + rest) @ S[k] = S[k] @ word(rest) = word(rest + [k])!
# And if k == 0: (-S[0]) @ M @ (-S[0]) = S[0] @ M @ S[0] = word(rest + [0]) AND (-S[0]) @ THETA == THETA!
# Let's build an exact solver for all 256 orientations!
th = np.array(THETA, dtype=np.int64)
S_fix_theta = [(-S[0]) if k == 0 else S[k] for k in range(8)]
assert all(np.array_equal(m @ th, th) for m in S_fix_theta)

# Wait: target W_std has orient_vec std_ov. For any ov in {0,1}^8, compare edge-by-edge away from root 8:
# Actually tree BFS from root 8: in any tree rooted at 8, for edge (p, c) with p closer to 8,
# if target needs edge flipped, we want to flip ALL nodes in subtree(c).
# Better yet, topological BFS with allowed flips in {0..7} directly on the 256 orientations!
from collections import deque
# Each node of state space is ov in range(256)
def ov_of_bits(mask):
    return tuple((mask >> i) & 1 for i in range(8))

def bits_of_ov(ov):
    return sum((ov[i] << i) for i in range(8))

def flip_vertex(ov, k):
    # Check if k is source or sink in ov; return new ov if so, else None
    inc_out = []
    inc_in = []
    ov_l = list(ov)
    for idx, (u, v) in enumerate(EDGES9):
        a, b = (u, v) if ov[idx] == 0 else (v, u)
        if a == k:
            inc_out.append(idx)
        elif b == k:
            inc_in.append(idx)
    if inc_out and inc_in:
        return None
    for idx in range(8):
        if k in EDGES9[idx]:
            ov_l[idx] ^= 1
    return tuple(ov_l)

visited = {std_ov: []}
q = deque([std_ov])
while q:
    cur = q.popleft()
    for k in range(8): # ONLY 0..7, NEVER 8!
        nxt = flip_vertex(cur, k)
        if nxt is not None and nxt not in visited:
            visited[nxt] = visited[cur] + [k]
            q.append(nxt)

print("Q7 reachable from std using only {0..7}:", len(visited), "max word len:", max(len(v) for v in visited.values()))
# Verify for all 256: if G = S_fix[p[-1]] ... S_fix[p[0]], then G @ W(nxt) @ G^{-1} == W_std and G @ THETA == THETA!
for mask in range(256):
    ov = ov_of_bits(mask)
    path = visited[ov]
    # Forward from std: wait nxt was reached from std by flipping p[0], then p[1], ...
    # If std_M = word(std_ord), flipping a source k (moved to end) or sink k:
    # Let's check directly whether G @ W(topo_order(mask)) @ G^{-1} == W_std!
    # Wait: let's test orientation conjugation!
    G = I8.copy()
    for k in path:
        G = S_fix_theta[k] @ G
    W_ord = word(topo_order(mask))
    assert np.array_equal(G @ th, th)
    # Wait does G @ W_ord @ G^{-1} == W_std, or G^{-1} @ W_ord @ G == W_std? Let's check which sign!
    if mask == 0:
        print("Check conj mask=0: G W_ord G^T?", np.array_equal(G @ W_ord @ np.linalg.inv(G).astype(np.int64), W_std),
              "G^T W_ord G?", np.array_equal(G.T @ W_ord @ G if False else np.linalg.inv(G).astype(np.int64) @ W_ord @ G, W_std))
print("Wait let's verify all 256!")
ok_fwd = 0
ok_rev = 0
for mask in range(256):
    ov = ov_of_bits(mask)
    path = visited[ov]
    G = I8.copy()
    for k in path:
        G = S_fix_theta[k] @ G
    Ginv = I8.copy()
    for k in reversed(path):
        Ginv = S_fix_theta[k] @ Ginv
    assert np.array_equal(G @ Ginv, I8)
    W_ord = word(topo_order(mask))
    if np.array_equal(G @ W_ord @ Ginv, W_std):
        ok_fwd += 1
    if np.array_equal(Ginv @ W_ord @ G, W_std):
        ok_rev += 1
print("ok_fwd:", ok_fwd, "ok_rev:", ok_rev)
