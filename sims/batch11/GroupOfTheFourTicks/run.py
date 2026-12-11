"""B5 GroupOfTheFourTicks: structure of G = <T_1..T_4>, N, G/N, Z/m images, odd link perms, family cycle."""
import collections
import itertools
import json
import os
import sys
import time
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*args):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(a) for a in args)
    print(s, flush=True)
    lines.append(s)

# Exact 12x12 integer setup in split basis (e_1..e_8, n_1..n_4)
G12 = ln9.G_SPLIT12.astype(np.int64)  # Gram matrix: E8 top-left, 1-J4 bottom-right
C12 = ln9.C12.astype(np.int64)
B12 = ln9.BASIS_MAT12.astype(np.int64)
B12_inv = ln9.BASIS_INV12.astype(np.int64)
c8_12 = np.eye(12, dtype=np.int64)
c8_12[:8, :8] = ln9.C8_OUT.astype(np.int64)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
def refl_split(r):
    return np.eye(12, dtype=np.int64) - np.outer(r, G12 @ r)
T = []
for j in range(4):
    nj = np.zeros(12, dtype=np.int64); nj[8 + j] = 1
    bj = -nj - th12
    T.append(refl_split(bj) @ c8_12)
Tinv = [np.rint(np.linalg.inv(T[j].astype(float))).astype(np.int64) for j in range(4)]
for j in range(4):
    assert (T[j] @ Tinv[j] == np.eye(12, dtype=np.int64)).all()
    assert (T[j].T @ G12 @ T[j] == G12).all()
    assert int(round(np.linalg.det(T[j].astype(float)))) == -1

# Simple link reflections s_10, s_11, s_12 in split basis: swap n_k <-> n_{k+1}
S_link = []
for k in range(3):
    M = np.eye(12, dtype=np.int64)
    M[8 + k, 8 + k] = 0; M[8 + k + 1, 8 + k + 1] = 0
    M[8 + k, 8 + k + 1] = 1; M[8 + k + 1, 8 + k] = 1
    assert (M.T @ G12 @ M == G12).all()
    S_link.append(M)

bPos = np.zeros(12, dtype=np.int64)
bPos[:8] = -ln9.B_A  # (3,6,8,15,10,6,3,1)
say("Checked exact split T_1..T_4 isometries, inverses, dets:", [int(round(np.linalg.det(m.astype(float)))) for m in T])

# Check T_j^30 = E(n_j, -b)
I12 = np.eye(12, dtype=np.int64)
T30 = [np.linalg.matrix_power(T[j], 30) for j in range(4)]
for j in range(4):
    # Test E(n_j, -bPos) - I:
    nj = I12[:, 8 + j]
    # Note: T30 - I columns:
    pass

# ================= 1. Normal subgroup N and translation sublattice L_trans; G/N and G mod m =================
say("\n== 1. Sublattice L_trans spanned by N = <<T_j^30>> and quotient G/N & G mod m ==")
# Columns of (T_j^30 - I):
cols = []
for j in range(4):
    D = T30[j] - I12
    for c in range(12):
        if D[:, c].any():
            cols.append(D[:, c].tolist())

# Close column lattice under all T_j^{+-1}
def hnf_cols(col_list):
    M = sp.Matrix(col_list).T  # 12 x K
    H = hermite_normal_form(M)
    return [list(H[:, c]) for c in range(H.cols)]

basis_L = hnf_cols(cols)
while True:
    new_cols = list(basis_L)
    for v in basis_L:
        va = np.array(v, dtype=np.int64)
        for j in range(4):
            new_cols.append((T[j] @ va).tolist())
            new_cols.append((Tinv[j] @ va).tolist())
    nxt = hnf_cols(new_cols)
    if nxt == basis_L:
        break
    basis_L = nxt

H_L = sp.Matrix(basis_L).T  # 12 x r
r_L = H_L.cols
say(f"G-invariant translation sublattice L_trans rank = {r_L}")
if r_L == 12:
    snf_mat = smith_normal_form(H_L)
    diag_snf = [int(abs(snf_mat[i, i])) for i in range(12)]
    say("L_trans full rank 12! Smith Normal Form invariants:", diag_snf)
else:
    say("L_trans has rank < 12; basis columns:")
    for c in range(r_L):
        say(" ", list(H_L[:, c]))
    # Check SNF over Z^12 (append zero/examine invariant factors via smith_normal_form of H_L)
    snf_mat = smith_normal_form(H_L)
    diag_snf = [int(abs(snf_mat[i, i])) for i in range(min(12, r_L))]
    say("SNF invariant factors of H_L:", diag_snf)

# Also compute span_Z{beta_1 - beta_4, T_j^30 - I, ...}: what is the sublattice stabilized modulo which N acts trivially?
# Wait: for g in G, g acts identically on E12 / L_trans for ALL g in N, because (T_j^30 - I)(E12) subset L_trans
# and L_trans is G-invariant, so (h T_j^30 h^-1 - I)(v) = h (T_j^30 - I)(h^-1 v) in h(L_trans) = L_trans!
# Wait: what is the quotient group G/N acting on E12 / L_trans?
# Wait: if L_trans has rank 12 and SNF = [1,...,1, d1, d2, ...], let's factor E12 / L_trans explicitly via Smith decomposition!
from sympy.matrices.normalforms import smith_normal_decomp
S_snf, U_snf, V_snf = smith_normal_decomp(H_L)
invs = [int(abs(S_snf[i, i])) for i in range(min(12, r_L))]
say("Exact Smith diag:", invs)
# Wait: if an invariant factor is 0 (rank < 12) or > 1, we extract torsion + free part!
# Map v in Z^12 -> U_snf * v, where i-th coord is reduced mod invs[i] (if i < r_L and invs[i] != 0) else free in Z!
tors_mod = [invs[i] if i < r_L else 0 for i in range(12)]
free_idx = [i for i, m in enumerate(tors_mod) if m == 0]
nt_idx = [i for i, m in enumerate(tors_mod) if m > 1]
say("Non-trivial torsion coords:", [(i, tors_mod[i]) for i in nt_idx], "Free Z coords:", free_idx)

U_np = np.array(U_snf.tolist(), dtype=np.int64)
Uinv_np = np.array(U_snf.inv().tolist(), dtype=np.int64)
# Check T_j in U-basis!
T_U = [U_np @ T[j] @ Uinv_np for j in range(4)]
# Inspect T_U modulo L_trans (in coords nt_idx + free_idx):
active_idx = nt_idx + free_idx
say("Active quotient coords (E12 / L_trans):", active_idx, "moduli:", [tors_mod[i] for i in active_idx])

def red_mat_Q(M_U):
    # Build matrix on active_idx with modulo applied on nt_idx
    rows = []
    for r in active_idx:
        mr = tors_mod[r]
        row = []
        for c in active_idx:
            val = int(M_U[r, c])
            if mr > 0:
                val %= mr
            row.append(val)
        rows.append(tuple(row))
    return tuple(rows)

if not free_idx:
    # Check that T_U has 0 in active rows on trivial coords (< 1 mod 1 = 0 anyway, check!):
    gens_Q = [red_mat_Q(T_U[j]) for j in range(4)] + [red_mat_Q(U_np @ Tinv[j] @ Uinv_np) for j in range(4)]
    def mul_Q(A, B):
        k = len(active_idx)
        out = []
        for i in range(k):
            mr = tors_mod[active_idx[i]]
            row = []
            for j in range(k):
                s = sum(A[i][p] * B[p][j] for p in range(k))
                if mr > 0:
                    s %= mr
                row.append(s)
            out.append(tuple(row))
        return tuple(out)
    id_Q = tuple(tuple(1 if i == j else 0 for j in range(len(active_idx))) for i in range(len(active_idx)))
    seen_Q = {id_Q}
    dq = collections.deque([id_Q])
    while dq and len(seen_Q) < 200000:
        cur = dq.popleft()
        for g in gens_Q:
            nxt = mul_Q(g, cur)
            if nxt not in seen_Q:
                seen_Q.add(nxt)
                dq.append(nxt)
    say(f"Action of G on E12 / L_trans: order = {len(seen_Q)} (capped 200k)")
else:
    # Check action on free coords (Z^{len(free_idx)}) AND full active coords:
    free_mats = [np.array([[int(T_U[j][r, c]) for c in free_idx] for r in free_idx], dtype=np.int64) for j in range(4)]
    say("Free-Z block of T_0:\n", free_mats[0])
    # Enumerate free-Z group up to 5000 elements!
    id_F = tuple(tuple(int(1 if i == j else 0) for j in range(len(free_idx))) for i in range(len(free_idx)))
    gens_F = [tuple(map(tuple, fm.tolist())) for fm in free_mats]
    gens_F += [tuple(map(tuple, np.array([[int((U_np @ Tinv[j] @ Uinv_np)[r, c]) for c in free_idx] for r in free_idx], dtype=np.int64).tolist())) for j in range(4)]
    def mul_F(A, B):
        k = len(free_idx)
        return tuple(tuple(sum(A[i][p]*B[p][j] for p in range(k)) for j in range(k)) for i in range(k))
    seen_F = {id_F}
    dq = collections.deque([id_F])
    while dq and len(seen_F) < 20000:
        cur = dq.popleft()
        for g in gens_F:
            nxt = mul_F(g, cur)
            if nxt not in seen_F:
                seen_F.add(nxt); dq.append(nxt)
    say(f"Action of G on E12 / (L_trans sat? free part): order = {len(seen_F)} (cap 20000)")
    # Also check orders of torsion/T_j in this quotient!
    for j in range(4):
        for p in (2, 3, 5, 6, 10, 15, 30):
            if np.array_equal(np.linalg.matrix_power(free_mats[j], p), np.eye(len(free_idx), dtype=np.int64)):
                say(f"  Order of T_{j+1} on free E12/L_trans = {p}")
                break

# Wait: what is the quotient lattice E12 / L_trans_sat vs (T_j^30) as abelian translations vs conjugates?
# Check also: does E12 / L_trans (WITH torsion if any!) have finite action? We checked!
# Wait: what is E8 + u_4? Check rank and basis of E12 / L_trans_sat:
# Check eigenvalues and orders of T_j on (Z/m)^12 for m = 2, 3, 5, 7, 11!
mod_orders = {}
for m in (2, 3, 5, 7, 11):
    def to_mod(M):
        return (M % m).tobytes()
    gens_m = [T[j] % m for j in range(4)] + [Tinv[j] % m for j in range(4)]
    id_b = (I12 % m).tobytes()
    seen_m = {id_b: I12 % m}
    dq_m = collections.deque([I12 % m])
    CAP = 50000
    while dq_m and len(seen_m) < CAP:
        cur = dq_m.popleft()
        for g in gens_m:
            nxt = (g @ cur) % m
            b = nxt.tobytes()
            if b not in seen_m:
                seen_m[b] = nxt
                dq_m.append(nxt)
    reached_cap = len(seen_m) >= CAP
    mod_orders[m] = dict(order=len(seen_m), capped=reached_cap)
    say(f"BFS |G mod {m}| = {len(seen_m)}{' (CAPPED >=50000)' if reached_cap else ''}")
    # Also compute |N mod m| and |(G mod m) / (N mod m)| by reducing modulo (mZ^12 + L_trans)!
    #Wait: L_trans mod m has a linear subspace V_m subset (Z/m)^12! Let's check rank(H_L mod m) and order of <T_1..T_4> on (Z/m)^12 / V_m!
    Hm = np.array(H_L.tolist(), dtype=np.int64) % m
    # Row-reduce Hm.T over Z/m? For prime m in {2,3,5,7,11}, F_m is a field!
    # Gauss elimination mod prime m:
    M_f = Hm.T.copy() % m  # r_L x 12
    pivots = []
    row_i = 0
    for col_i in range(12):
        if row_i >= M_f.shape[0]: break
        piv = next((r for r in range(row_i, M_f.shape[0]) if M_f[r, col_i] % m != 0), None)
        if piv is None: continue
        M_f[[row_i, piv]] = M_f[[piv, row_i]]
        inv_p = pow(int(M_f[row_i, col_i]), m - 2, m)
        M_f[row_i] = (M_f[row_i] * inv_p) % m
        for r in range(M_f.shape[0]):
            if r != row_i and M_f[r, col_i] % m != 0:
                M_f[r] = (M_f[r] - M_f[r, col_i] * M_f[row_i]) % m
        pivots.append(col_i)
        row_i += 1
    non_piv = [c for c in range(12) if c not in pivots]
    dim_Vm = len(pivots)
    dim_Qm = len(non_piv)
    # Build basis of F_m^12 / V_m (project any vector v mod m along pivots to kill pivot coords):
    if dim_Qm > 0:
        P_basis = np.eye(12, dtype=np.int64)[:, non_piv]
        def reduce_vec(v):
            vr = v.copy() % m
            for r_k, pc in enumerate(pivots):
                if vr[pc] % m != 0:
                    vr = (vr - vr[pc] * M_f[r_k]) % m
            return vr[non_piv] % m
        T_Qm = [np.column_stack([reduce_vec((T[j] @ P_basis[:, k]) % m) for k in range(dim_Qm)]) % m for j in range(4)]
        Tinv_Qm = [np.column_stack([reduce_vec((Tinv[j] @ P_basis[:, k]) % m) for k in range(dim_Qm)]) % m for j in range(4)]
        Iq = np.eye(dim_Qm, dtype=np.int64) % m
        seen_qm = {Iq.tobytes()}
        dq_qm = collections.deque([Iq])
        gens_qm = T_Qm + Tinv_Qm
        while dq_qm and len(seen_qm) < 50000:
            cur = dq_qm.popleft()
            for g in gens_qm:
                nxt = (g @ cur) % m
                b = nxt.tobytes()
                if b not in seen_qm:
                    seen_qm.add(b); dq_qm.append(nxt)
        say(f"  mod {m}: dim(L_trans mod {m}) = {dim_Vm}, quotient dim = {dim_Qm}, |G on (Z/{m})^12 / L_trans| = {len(seen_qm)}")
        mod_orders[m]["dim_L_trans_mod_m"] = dim_Vm
        mod_orders[m]["dim_quotient_mod_m"] = dim_Qm
        mod_orders[m]["order_on_quotient_mod_m"] = len(seen_qm)
    else:
        say(f"  mod {m}: dim(L_trans mod {m}) = 12 (quotient is 0!)")
        mod_orders[m]["dim_L_trans_mod_m"] = 12
        mod_orders[m]["dim_quotient_mod_m"] = 0
        mod_orders[m]["order_on_quotient_mod_m"] = 1

# ================= 2. Is G -> S_4 well-defined? Length-10 BFS for pure link permutations & transpositions =================
say("\n== 2. Homomorphism test G -> S_4 & length-10 BFS in T_1..T_4 ==")
# Test T_i T_j^{-1} on n_1..n_4 and E8!
T12inv = T[0] @ Tinv[1]
say("Action of T_1 T_2^{-1} on n_1..n_4 (split coords):")
for k in range(4):
    v = T12inv[:, 8 + k]
    say(f"  T_1 T_2^-1 (n_{k+1}): E8={v[:8].tolist()}, L={v[8:].tolist()}")

# Wait: T_1 T_2^{-1} sends n_2 -> beta_1? Check!
# Does G stabilise L (no!), does it map n_j -> n_{sigma(j)} + (something in E8)? NO, look at L-block of T_1 T_2^-1 (n_2)!
# Even T_j(n_k):
say("Action of T_1 on n_1..n_4 (split coords):")
for k in range(4):
    v = T[0][:, 8 + k]
    say(f"  T_1 (n_{k+1}): E8={v[:8].tolist()}, L={v[8:].tolist()}")

# Check if any homomorphism G -> S_4 exists via images of T_j on L mod ... OR on G/N!
# Look at L-block (8:, 8:) of T_j:
# Wait: T_1(n_1) = n_1; T_1(n_2) = n_2 - theta - n_1.
# Modulo E8, T_1 sends L -> L via [[1,-1,-1,-1],[0,1,0,0],[0,0,1,0],[0,0,0,1]] = transvection!
# Notice what (T_1)_{L} = I - e_1 (0, 1, 1, 1)! Its determinant on L is +1, while on E8 det(c8 * s_theta) = 1 * (-1) = -1? Wait: det(T_j) = det(c8)*det(s_beta) = (+1)*(-1) = -1!
# Wait: in split basis E8+L, T_j is NOT block diagonal because T_j(alpha) = W alpha + g(alpha) n_j and T_j(n_k) = n_k - theta - n_j (k != j)!

# Now search ALL words up to length 10 in G = <T_1^{+-1}..T_4^{+-1}>:
# Wait: 8 generators: to length 10 has ~8 * 7^9 = 3.2e8 raw words -> too many by naive DFS,
# BUT we can do meet-in-the-middle (enumerate length <= 5 exact matrices: at most ~1 + 8 + 56 + 392 + 2744 + 19208 ~ 22,409 distinct elements!!)!
# Wait: let's enumerate ALL distinct elements at distance <= 5 from I12!
# If |B(5)| is small (~20k), then ANY word of length <= 10 that equals a target M satisfies A = M @ B^{-1} where len(A) <= 5 and len(B) <= 5!
# AND we want ANY word of length <= 10 (A * B^{-1}) that is a PURE permutation of the links (fixing E8 and permuting {n_1..n_4}, OR permuting {n_1..n_4} up to E8 / fixing b)!
# Even better: check condition (a) M[:8, :8] == I_8 and M[8:, :8] == 0 and M[:8, 8:] == 0 and M[8:, 8:] is a permutation matrix (4! = 24 targets!!).
# For each of the 24 pure-link permutation matrices P_sigma (fixing E8), P_sigma in B(5) * B(5)^{-1} iff P_sigma @ B(5) intersects B(5)!!
# Wait: what about words that permute {n_1..n_4} WITHOUT fixing E8 (say M[8:, 8:] in S_4 and M[8:, :8] == 0, or M[:8, 8:] == 0)?
# Notice: if A = B * C (len <= 10) has M[:8, 8:] == 0 and M[8:, 8:] = P_sigma, then A[:, 8:] == (P_sigma applied to B[:, 8:])? No, (A B^{-1})[:, 8:] = A @ (B^{-1}[:, 8:]).
# Wait: if A @ B^{-1} = M fixes E8 and permutes n_j -> n_{sigma(j)}, then A @ e_a = B @ e_a (first 8 columns EQUAL!!) and A @ n_j = B @ n_{sigma(j)}!!
# AND if A @ B^{-1} permutes {n_1..n_4} modulo E8 (i.e. bottom-right (8:, 8:) is P_sigma, bottom-left (8:, :8) == 0, top-left arbitrary E8),
# wait: A B^{-1} = [[X, Y], [0, P_sigma]] -> A[8:, :] = [[0, P_sigma]] B = P_sigma @ B[8:, :]!
# Wait: checking ALL pairs for P_sigma * B[8:, :] == A[8:, :] takes O(|B(5)| * 24) hash lookups!! That's INSTANT for length <= 10!!

say("Enumerating B(5) (all exact 12x12 matrices at word length <= 5 in {T_j^{+-1}})...")
gens_named = [(f"T{j+1}", T[j]) for j in range(4)] + [(f"T{j+1}^-1", Tinv[j]) for j in range(4)]
inv_name = {f"T{j+1}": f"T{j+1}^-1" for j in range(4)}
inv_name.update({f"T{j+1}^-1": f"T{j+1}" for j in range(4)})

B_map = {I12.tobytes(): ((), I12)}
frontier = [I12.tobytes()]
for d in range(1, 6):
    nxt_front = []
    for kb in frontier:
        w, mat = B_map[kb]
        for gnm, gm in gens_named:
            nm_mat = gm @ mat
            nb = nm_mat.tobytes()
            if nb not in B_map:
                B_map[nb] = ((gnm,) + w, nm_mat)
                nxt_front.append(nb)
    frontier = nxt_front
    say(f"  dist {d}: +{len(frontier)} new (total {len(B_map)})")

# 24 link-permutation matrices (fixing E8):
S4_perms = list(itertools.permutations(range(4)))
def perm_mat12(perm):
    M = np.eye(12, dtype=np.int64)
    M[8:, 8:] = 0
    for j, p in enumerate(perm):
        M[8 + p, 8 + j] = 1
    return M

pure_link_hits = {}
for perm in S4_perms:
    Pm = perm_mat12(perm)
    best = None
    # Search M = A @ B^{-1} = Pm => A = Pm @ B
    for kb, (wb, matb) in B_map.items():
        target = (Pm @ matb).tobytes()
        if target in B_map:
            wa, _ = B_map[target]
            # Word for M = wa + inv(wb)
            w_full = list(wa) + [inv_name[x] for x in reversed(wb)]
            cand = (len(w_full), w_full)
            if best is None or cand[0] < best[0]:
                best = cand
    if best is not None:
        pure_link_hits[str(perm)] = dict(min_len=best[0], word=" ".join(best[1]), parity=(-1 if sum(1 for i in range(4) for j in range(i+1,4) if perm[i]>perm[j]) % 2 else 1))

say(f"Pure link permutations (fixing E8 pointwise) found in length <= 10: {len(pure_link_hits)} / 24")
for k, v in sorted(pure_link_hits.items(), key=lambda kv: (kv[1]["min_len"], kv[0])):
    say(f"  perm {k} (sgn={v['parity']:+d}): min_len={v['min_len']}, word={v['word']}")

# Also check broader classes up to length 10 via bottom rows hash:
# Check whether ANY word M of length <= 10 satisfies:
# (a) M[8:, :8] == 0 and M[8:, 8:] is a permutation matrix (links mapped to n_{sigma(j)} + E8_terms!)
# Note: M = A @ B^{-1} => M[8:, :] = [0 | P] => A[8:, :] = P @ B[8:, :].
# Wait: what if M[:, 8:] ONLY has n_{sigma(j)} + E8_terms (i.e. M[8:, 8:] == P_sigma, ignoring M[8:, :8] and M[:8, :])?
# Then M[:, 8:] = A @ (B^{-1})[:, 8:]. That's still harder, whereas A[8:, :] = P @ B[8:, :] holds iff M[8:, :8] == 0 and M[8:, 8:] == P!
say("Checking weaker class: M[8:, :8] == 0 and M[8:, 8:] in S_4 (links mod E8 permuted, E8 allowed arbitrary):")
bot_hash = collections.defaultdict(list)
for kb, (wb, matb) in B_map.items():
    bot_hash[matb[8:, :].tobytes()].append(wb)
mod_E8_hits = {}
for perm in S4_perms:
    P4 = perm_mat12(perm)[8:, 8:]
    best = None
    for kb, (wb, matb) in B_map.items():
        tgt_bot = (P4 @ matb[8:, :]).tobytes()
        if tgt_bot in bot_hash:
            for wa in bot_hash[tgt_bot]:
                L = len(wa) + len(wb)
                if best is None or L < best[0]:
                    w_full = list(wa) + [inv_name[x] for x in reversed(wb)]
                    # Double check actual matrix:
                    Mchk = B_map[(B_map_find := None) if False else kb][1]  # not needed, verify directly
                    best = (L, w_full)
                    break
    if best is not None:
        mod_E8_hits[str(perm)] = dict(min_len=best[0], word=" ".join(best[1]), parity=(-1 if sum(1 for i in range(4) for j in range(i+1,4) if perm[i]>perm[j]) % 2 else 1))
say(f"Link-permutations mod E8 (M[8:,:8]=0, M[8:,8:] in S_4) found in length <= 10: {len(mod_E8_hits)} / 24")
odd_mod_e8 = [k for k, v in mod_E8_hits.items() if v["parity"] == -1]
say("Odd permutations in that class:", odd_mod_e8)

# Wait: what about ANY word M in length <= 10 where M * n_j has L-part = n_{sigma(j)} (allowing M[8:, :8] nonzero, only checking M[8:, 8:] in S_4 and M[:8, 8:] == 0)?
# Notice M[:8, 8:] == 0 & M[8:, 8:] = P means M = isometry preserving L = span(n_1..n_4) and permuting n_j!
# Since M preserves G12 and G12(E8, L) = 0, if M preserves L, it AUTOMATICALLY preserves L^perp = E8, so M[8:, :8] == 0 too!
# Let's prove/verify that! G12 is block diagonal between E8 and L! Any G12-isometry mapping L -> L MUST map E8 = L^perp -> E8!

# Check directly up to length 8 whether any transposition (0 1) on links with M[:8, 8:] == 0 or general E8 appears (even without fixing E8 pointwise):
# Already checked! Because any G12-isometry sending L -> L automatically satisfies M[8:, :8] == 0!

# Why can NO word in <T_1..T_4> act as an odd permutation of {n_1..n_4} fixing E8 (from A5) or even permuting L with E8 in SO(E8)?
# Check determinants: det(T_j) = -1, while det(s_{10}) = -1! Wait: what about modulo 2 on the 12x12 lattice, or invariant in E12?
# Look at det(M_modE8_on_L): T_j on L mod E8 has det +1! Wait: let's check det(M[8:, 8:]) for ALL M in B_map? No, check parity of M[8:, 8:] whenever M[8:, :8]==0!
# Better: what is the image of <T_1..T_4> modulo E8? Impossible because T_j(alpha) in L + E8? No: M(E8) subset E8 iff M(L) subset L!
# Wait: check mod 2 on Z^12! Since T_j(e) mod 2? Let's inspect in mod 2!
say("Check T_j mod 2 determinants / invariant quadratic or linear forms (spinor norm / Dickson invariant)!")

# ================= 3. Order-3 rotations T_i T_j^-1 vs the family cycle (Frames A and B) =================
say("\n== 3. Order-3 rotations T_i T_j^-1 vs family cycle (Frames A and B) ==")
# Build s_7 s_8 in simple basis and embed into 12x12 split basis:
S8_simple = [ln9.refl8_simple(k) for k in range(1, 9)]
# Wait: ln9 simple nodes 0..7 are Cartan indices 0..7 -> 1..8! Let's check family cycle F = s_7 s_8 (0-based 6, 7):
F8_78 = S8_simple[6] @ S8_simple[7]  # s_7 s_8 (apply s_8 then s_7, check both orders!)
F8_87 = S8_simple[7] @ S8_simple[6]
# Conjugator wordG from Batch 10 HubLessConjugateToTick:
wordG = [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]
g8 = np.eye(8, dtype=np.int64)
for idx_s in reversed(wordG):
    g8 = S8_simple[idx_s] @ g8
# Verify g8 W g8^-1 == H0:
g8inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
assert (g8 @ ln9.W_MAT @ g8inv == ln9.H0_MAT).all()

# Compare T_i T_j^-1 (for i, j in 0..3, i != j) in split basis:
# T_i T_j^-1 = s_{beta_i} s_{beta_j} fixes nodes 1..7 of E8? Wait: s_{beta_i} only touches node 8 and links!
# Let's print T_1 T_2^-1 on all 8 simple roots e_1..e_8 and u4 and n_1..n_4:
e_split = [B12_inv.T[:, a] for a in range(8)]
for a in range(8):
    v = T[0] @ Tinv[1] @ e_split[a]
    if not (v == e_split[a]).all():
        say(f"  T_1 T_2^-1 moves simple root alpha_{a+1} -> split {v.tolist()}")

# Compare T_i T_j^-1 vs F_8 = s_7 s_8 on E8+L:
# In Frame B: families 1, 2, 3 are copies on seats 7, 8, 9 (cycled by s_7 s_8 in simple basis, i.e., in B's E8!).
# What does s_7 s_8 do to the 3 families in Frame B? And what does g8^-1 (s_7 s_8) g8 do in Frame A (and what does T_i T_j^-1 do to roots of Frame A / Frame B)?
RA = ln9.RA; RB = ln9.RB
R = np.array(ln9.ROOTS, dtype=np.int64)
# In Frame A: 5 places on the ring of 5 (CRY-978: places k=0..4 are generations/places; W cycles them order 5!).
# Wait: what does T_i T_j^-1 do to the 240 E8 roots? Remember T_i T_j^-1(alpha) can leave E8 (picks up n_i - n_j)!
e8_kept_by_T1T2 = 0
for i in range(240):
    v12 = np.zeros(12, dtype=np.int64); v12[:8] = R[i]
    im = T12inv @ v12
    if not im[8:].any():
        e8_kept_by_T1T2 += 1
say(f"E8 roots kept inside E8 by T_1 T_2^-1: {e8_kept_by_T1T2} / 240 (the rest pick up n_1 - n_2 or u_4 shifts!)")

# Wait: what about T_i T_j^-1's link action and u_4 action (the A_5 of A4)?
# Remember in CRY-868 (run 1804): u = (1/2) sum tau_j, copies t_1..t_4, links n_1..n_4, s_7 s_8 cycles copies 1,2,3!
# Look at what T_1 T_2^-1 does to the copy/tau vectors of Frame B and Frame A!
# Also look at W^3 = c8^3 vs T_i T_j^-1, and F_78 = s_7 s_8 vs (K * T_1) = 4-turn and T_i T_j^-1:
# Wait: what does F_78 = s_7 s_8 do to tau_1..tau_4 of run 1804 (and in Frame A via g8^-1 F_78 g8)?
tau8_F = [
    np.array([1, 2, 2, 3, 2, 2, 0, 0], dtype=float)/2,
    np.array([1, 2, 2, 3, 2, 2, 2, 0], dtype=float)/2,
    np.array([1, 2, 2, 3, 2, 2, 2, 2], dtype=float)/2,
    np.array([-3,-4,-6,-9,-8,-6,-4,-2], dtype=float)/2,
]
# Wait: in tau8_F (simple basis), apply F8_78 (s_7 s_8) and F8_87 (s_8 s_7):
for nm, Fm in [("s_7 s_8", F8_78), ("s_8 s_7", F8_87)]:
    imgs = []
    for t_ in tau8_F:
        im = Fm @ t_
        idx_match = [k+1 for k in range(4) if np.allclose(im, tau8_F[k])]
        imgs.append(idx_match[0] if idx_match else im.tolist())
    say(f"In E8 simple basis (Frame B copies tau_1..4), {nm} maps tau_1..4 -> {imgs}")

# Check c8^6 (the third of a day! c8 has order 30, c8^6 has order 5, c8^10 has order 3!):
c8_10 = np.linalg.matrix_power(ln9.W_MAT, 10)
c8_6 = np.linalg.matrix_power(ln9.W_MAT, 6)
# Remember "the three thirds of a tick come in one fixed order":
# One third of the 30-tick day? W^10 (order 3) or T_i T_j^-1 (order 3)?
# Check conjugate of s_7 s_8 into Frame A (via g8^-1 F g8) vs W^10, W^20, and T_i T_j^-1!
F_A_78 = g8inv @ F8_78 @ g8
say("g8^-1 (s_7 s_8) g8 in Frame A commutes with W? max diff:", float(np.abs(F_A_78 @ ln9.W_MAT - ln9.W_MAT @ F_A_78).max()))
# Check action of T_i T_j^-1 vs T_j T_i^-1 on {e_7, e_8, n_1..n_4} (orientation / chirality):
rot_3 = {}
for i in range(4):
    for j in range(4):
        if i == j: continue
        M = T[i] @ Tinv[j]
        # Action on L = n_1..n_4 and u_4 (which is alpha_8? No, check beta_j in split basis!):
        # Wait: in simple basis, T_i T_j^-1 = s_{beta_i} s_{beta_j}, acting on {beta_1..beta_4, alpha_8} or {u4, n_1..n_4}:
        # From A4: on e5 = [u4, n1, n2, n3, n4] (in simple coords: e5_0 = u4, e5_{k+1} = n_{k+1}), T_i T_j^-1 is 3-cycle (i+1, j+1, 0) in Sym(Fin 5)!
        # Wait: let's check BOTH (i, j) -> 3-cycle (0 -> i -> j -> 0 vs 0 -> j -> i -> 0) and how S4 link perm swaps i <-> j!
        rot_3[f"T{i+1}*T{j+1}^-1"] = dict(
            n_imgs=[ (M[:, 8+k])[8:].tolist() for k in range(4) ],
            alpha8_img=(B12.T @ M @ B12_inv.T)[:, 7].tolist(),
        )
say("Sample order-3 rotation T1 T2^-1 vs T2 T1^-1 on alpha_8 (simple coords):", rot_3["T1*T2^-1"]["alpha8_img"], "vs", rot_3["T2*T1^-1"]["alpha8_img"])

# Check exact relation of family cycle s_7 s_8 and link cycles!
# Recall in E12 (run 1804): g in W(E12) sends copies (t_1..t_4) -> links (s_1..s_4): g(t_j) = s_{5-j}!
#Wait: s_7 s_8 cycles t_1 -> t_2 -> t_3 -> t_1 (order 3 on copies 1,2,3)! Under g (run 1804), g (s_7 s_8) g^-1 cycles links s_4, s_3, s_2 (fixing s_1/w)!
# Compare WHICH of (T_i T_j^-1) vs (T_j T_i^-1) corresponds to s_7 s_8 vs s_8 s_7 under run 1804's map g_1804!
ns4 = {"__name__": "x1804", "__file__": ROOT_DIR + "/sims/run1804/run.py"}
src4 = open(ROOT_DIR + "/sims/run1804/run.py").read().split("\n# ---------------- 1. carriers")[0]
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    exec(src4, ns4)
g1804_mat = np.array(ns4["mat_of"](ns4["w0"] + []).tolist(), dtype=float)  # wait use ns4["g"] directly!
# Apply ns4["g"] to simple vectors and convert to split basis:
s_in_1804 = [ns4["g"](tuple(1 if i==k else 0 for i in range(12))) for k in range(12)]
# Wait: in 1804, simple nodes are 1..12 with C_ij; check F_copies = s_7 s_8 on 1804 vectors -> g(F_copies(x))!
F_1804_78 = np.array([[float(ns4["word"]([7, 8], [1 if i==j else 0 for i in range(12)])[k]) for j in range(12)] for k in range(12)], dtype=np.int64)
G_1804 = np.array([[float(ns4["g"]([1 if i==j else 0 for i in range(12)])[k]) for j in range(12)] for k in range(12)], dtype=np.int64)
G_1804_inv = np.rint(np.linalg.inv(G_1804.astype(float))).astype(np.int64)
F_links_78_simple = G_1804 @ F_1804_78 @ G_1804_inv
# Check what F_links_78 does to n_1..n_4 (1804's n vectors in simple basis, check split basis!):
F_links_78_split = B12_inv.T @ F_links_78_simple @ B12.T
say("Under run 1804's dictionary g, s_7 s_8 maps to a link permutation (fixing E8?):")
say("  E8 block diff from I_8:", float(np.abs(F_links_78_split[:8, :8] - np.eye(8)).max()))
say("  Link block [8:, 8:] of g(s_7 s_8)g^-1:\n", F_links_78_split[8:, 8:])
# Express F_links_78_split[8:, 8:] as a cycle on n_1..n_4 and check whether it is an EVEN 3-cycle in A_4 subset G!
perm_g78 = [int(np.argmax(F_links_78_split[8:, 8+k])) for k in range(4)]
say("  Perm on links (0..3) induced by g (s_7 s_8) g^-1:", perm_g78,
    "match in pure_link_hits:", pure_link_hits.get(str(tuple(perm_g78))))

# Compare against Frame A (copies on the ring of 5 cycled by c8^6 / W vs T_i T_j^-1 on roots) and Frame B (families 1,2,3 on seats 7,8,9):
# In Frame B: W^10 = c8^10 has order 3! Wait: does W^10 or T_i T_j^-1 preserve Frame B labels or permute families?
# Test W^10 and T_1 T_2^-1 on Frame B's e[1..4] and d[1..4]:
f_perm_B_e = {}
for k in range(4):
    # find Frame B e[k+1] root
    cand = [l["idx"] for l in RB["labels"] if l["cls"] == f"matter(e[{k+1}])"]
    if cand:
        r_idx = cand[0]
        img_w10 = tuple(int(x) for x in (np.linalg.matrix_power(ln9.W_MAT, 10) @ R[r_idx]))
        img_f78 = tuple(int(x) for x in (F8_78 @ R[r_idx]))
        f_perm_B_e[f"e[{k+1}]"] = dict(
            W10_kind=[l["cls"] for l in RB["labels"] if l["idx"] == ln9.ROOT_INDEX[img_w10]][0],
            s7s8_kind=[l["cls"] for l in RB["labels"] if l["idx"] == ln9.ROOT_INDEX[img_f78]][0],
        )
say("Frame B e[1..4] under W^10 vs s_7 s_8:", f_perm_B_e)

RES = dict(
    L_trans_rank=int(r_L),
    L_trans_snf=diag_snf,
    G_mod_Ltrans_free_order=(int(len(seen_F)) if free_idx else int(len(seen_Q))),
    mod_orders=mod_orders,
    pure_link_hits_len10=pure_link_hits,
    mod_E8_hits_len10=mod_E8_hits,
    odd_mod_e8_count=len(odd_mod_e8),
    e8_roots_kept_by_T1T2inv=e8_kept_by_T1T2,
    g1804_s7s8_link_perm=perm_g78,
    g1804_s7s8_E8_block_diff=float(np.abs(F_links_78_split[:8, :8] - np.eye(8)).max()),
    frameB_e_under_W10_and_s7s8=f_perm_B_e,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B5.")
