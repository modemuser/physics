"""B4: Nodes (3, 4, 5, 6) not used by either square (<s1, s2> uses 1,2; C4 uses 7,8,0): smallest storey & turn order.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
def mord(M, cap=50):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None

# Coxeter element of each storey E_n (n=1..8) = standard turn on {1..n}:
# Order in STD: [4, 2, 3, 5, 1, 6, 7, 8] (E8), or Coxeter number h(E_n):
# Wait: for each node k in {3, 4, 5, 6}:
# - Which storeys n have node k in E_n? Trivially n >= k! Wait: DOES W(E_{k-1}) fix alpha_k?
#   Node k in E_k joins: node 3 joins 1, 4 (so W(E_2) has s_1 which MOVES alpha_3 since <a_1, a_3> = -1!).
#   Wait carefully! Does "moves node k" mean "W(E_n) moves simple root alpha_k", OR "node k first joins W(E_n) as a generator (storey n = k)"?
# Let's check BOTH cleanly:
#   (a) s_1 moves alpha_3 (<a_1, a_3> = -1), so ALREADY W(E_1) = <s_1> moves vector alpha_3 (order 2)!
#   (b) W(E_2) = <s_1, s_2> moves alpha_3 (order 2) AND alpha_4 (<a_2, a_4> = -1, order 2)!
#   (c) W(E_3) = <s_1, s_2, s_3> preserves E_3 = span(1,2,3); node 4 (<a_2, a_4> = -1, <a_3, a_4> = -1) is ALREADY moved at E_2!
#   (d) Which node is ONLY moved at E_4 (hub)? alpha_5 (<a_4, a_5> = -1, perpendicular to 1, 2, 3)!
#   (e) Which node is ONLY moved at E_5? alpha_6 (<a_5, a_6> = -1, perpendicular to 1, 2, 3, 4)!
# And what is the order of the storey Coxeter turn / simple reflection / triangle turn?
# Let's compute EVERY candidate clearly:
table = []
# Storey Coxeter element in standard node subset {1..n}:
std8 = [4, 2, 3, 5, 1, 6, 7, 8]
for k in (3, 4, 5, 6):
    # Smallest n where s_j (j<=n) does NOT fix alpha_k (i.e. exists j <= n with <a_j, a_k> != 0):
    min_move_vec = min(n for n in range(1, 9) if (S[n] @ I8[k-1] != I8[k-1]).any())
    # Storey n = k where alpha_k itself enters E_n:
    c_n = I8.copy()
    for x in [g for g in std8 if g <= k]: c_n = S[x] @ c_n
    c_mv = I8.copy()
    for x in [g for g in std8 if g <= min_move_vec]: c_mv = S[x] @ c_mv
    # Subdiagram structures containing node k:
    row = {
        "node": k,
        "smallest_storey_moving_root_k": min_move_vec,
        "order_of_coxeter_at_min_move_vec": mord(c_mv),
        "own_storey": k,
        "order_of_coxeter_at_own_storey": mord(c_n),
    }
    table.append(row)
    print(row)

# Also check the triangle {1, 3} -> s_1 s_3 (order 3, fixing 2), the E4 star {1, 2, 3, 4} -> D4 (h=6) or hub s_4 (order 2),
# and the E5 {1..5} -> D5 (h=8), E6 {1..6} -> E6 (h=12):
# Note on D4 = E4 ({1,2,3,4}): Coxeter order = 6, D5 = E5: order = 8, E6: order = 12, A2 (1,3): order 3, A2 (3,4): order 3, A2 (4,5): order 3, A2 (5,6): order 3, A2 (2,4): order 3!
print("Subdiagram Coxeter orders: E1=2, E2=2 (Z/2xZ/2), E3=6 (A2xA1: 3 and 2), E4=6 (D4), E5=8 (D5), E6=12, E7=18, E8=30")
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"table": table}, f, indent=2)
print("B4 DONE")
