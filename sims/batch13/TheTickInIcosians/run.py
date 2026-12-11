#!/usr/bin/env python3
"""B2: Explicit icosian ring model for E8 from [G5, G5] = SL(2,5)
and Hurwitz unit model on D4^perp from <W^10, H^10> = SL(2,3)."""
import collections, json, sys
from pathlib import Path
import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as Gm, GI as Gim, perm_of
sys.path.insert(0, "<local-path>")
from lib_batch9 import B_A
ALPHA2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=np.int64)

D = Path(__file__).resolve().parent
lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

def mat_pow(M, k):
    res = np.eye(8, dtype=np.int64)
    for _ in range(k): res = res @ M
    return res

def enum_mats(gens):
    id_k = tuple(np.eye(8, dtype=np.int64).ravel().tolist())
    seen = {id_k: np.eye(8, dtype=np.int64)}
    q = collections.deque([seen[id_k]])
    while q:
        c = q.popleft()
        for g in gens:
            n = g @ c
            nk = tuple(n.ravel().tolist())
            if nk not in seen:
                seen[nk] = n
                q.append(n)
    return list(seen.values())

def inv_mat(M):
    return np.linalg.inv(M.astype(np.float64)).round().astype(np.int64)

W6 = mat_pow(Wm, 6); H6 = mat_pow(Hm, 6)
W10 = mat_pow(Wm, 10); H10 = mat_pow(Hm, 10)
W15 = mat_pow(Wm, 15); H15 = mat_pow(Hm, 15)
W6i = inv_mat(W6); H6i = inv_mat(H6)

# 1. Build G5 and D5 = [G5, G5]
c1 = W6 @ H6 @ W6i @ H6i
c2 = W6 @ c1 @ W6i
c3 = H6 @ c1 @ H6i
D5 = enum_mats([c1, c2, c3, inv_mat(c1), inv_mat(c2), inv_mat(c3)])
say(f"|D5| = {len(D5)}")
assert len(D5) == 120

# Orbits of D5 on the 240 roots
D5_perms = [perm_of(M) for M in D5]
seen_r = set(); d5_orbs = []
for i in range(240):
    if i in seen_r: continue
    orb = sorted({int(p[i]) for p in D5_perms})
    seen_r.update(orb)
    d5_orbs.append(orb)
say(f"D5 orbits on 240 roots: {[len(o) for o in d5_orbs]}")
assert [len(o) for o in d5_orbs] == [120, 120]

# Find central order-5 z5 in G5
ab = W6 @ H6
ab3 = mat_pow(ab, 3)
z5 = ab3 @ ab3
assert np.array_equal(mat_pow(z5, 5), np.eye(8, dtype=np.int64))
assert np.array_equal(z5 @ W6, W6 @ z5) and np.array_equal(z5 @ H6, H6 @ z5)

# Verify Span_Q(D5) has dim 8 and find its centre Z(A) = Q(sqrt 5)
D5_Q = [sp.Matrix(M.tolist()) for M in D5]
M64 = sp.Matrix([list(m) for m in D5_Q]) # 120 x 64
rref_A, pivots_A = M64.T.rref()
assert len(pivots_A) == 8
basis_D5 = [D5_Q[i] for i in pivots_A] # 8 rational 8x8 matrices spanning A
say(f"dim_Q Span_Q(D5) = {len(pivots_A)}")

# Express any 8x8 matrix in basis_D5 (or return None if not in A)
B_cols = sp.Matrix.hstack(*[m.reshape(64, 1) for m in basis_D5]) # 64 x 8
def to_A_coords(M):
    sol, params = B_cols.gauss_jordan_solve(sp.Matrix(M).reshape(64, 1))
    # wait check residual
    if B_cols * sol != sp.Matrix(M).reshape(64, 1):
        return None
    return sol

# Find commutant of D5 inside A: solve [sum c_k B_k, d] = 0
eqs = []
for g in [sp.Matrix(c1.tolist()), sp.Matrix(c2.tolist())]:
    cols = [(bk * g - g * bk).reshape(64, 1) for bk in basis_D5]
    eqs.append(sp.Matrix.hstack(*cols))
Z_ns = sp.Matrix.vstack(*eqs).nullspace()
assert len(Z_ns) == 2
say(f"dim_Q Z(Span_Q(D5)) = {len(Z_ns)}")
# Find S5 in Z(A) with trace(S5) == 0 and S5^2 == 5 I_8
z0 = sum((Z_ns[0][k] * basis_D5[k] for k in range(8)), sp.zeros(8, 8))
z1 = sum((Z_ns[1][k] * basis_D5[k] for k in range(8)), sp.zeros(8, 8))
# Remove trace part to get traceless element
tr_mat = z1 - (z1.trace() / 8) * sp.eye(8)
if tr_mat.is_zero_matrix:
    tr_mat = z0 - (z0.trace() / 8) * sp.eye(8)
sq = (tr_mat * tr_mat)[0, 0]
assert tr_mat * tr_mat == sq * sp.eye(8)
# Notice sq = a/b > 0; check sqrt(5 / sq) is rational!
ratio = sp.Rational(5) / sq
sf = sp.sqrt(ratio)
assert sf.is_Rational, f"Not rational: {ratio}"
S5_mat = sf * tr_mat
assert S5_mat * S5_mat == 5 * sp.eye(8)
phi_mat = (sp.eye(8) + S5_mat) / 2
assert phi_mat * phi_mat == phi_mat + sp.eye(8)
say("Found exact S5_mat (S5^2 = 5 I) and phi_mat (phi^2 = phi + 1) in Z(A).")

# Fix orientation of phi_mat by choosing a Q8 inside D5
q4_els = [m for m in D5_Q if m != sp.eye(8) and m * m == -sp.eye(8)]
say(f"Elements of order 4 in D5 (pure unit quaternions in I): {len(q4_els)}")
i_mat = q4_els[0]
j_mat = [m for m in q4_els if m * i_mat == -i_mat * m][0]
k_mat = i_mat * j_mat
assert i_mat**2 == -sp.eye(8) and j_mat**2 == -sp.eye(8) and k_mat**2 == -sp.eye(8)
assert i_mat * j_mat * k_mat == -sp.eye(8)

# Verify {1, i, j, k, phi, phi*i, phi*j, phi*k} is a Q-basis of A (dim 8)
H_basis_mats = [
    sp.eye(8), i_mat, j_mat, k_mat,
    phi_mat, phi_mat * i_mat, phi_mat * j_mat, phi_mat * k_mat
]
H_cols = sp.Matrix.hstack(*[m.reshape(64, 1) for m in H_basis_mats])
assert H_cols.rank() == 8
say("Verified {1, i, j, k, phi, phi*i, phi*j, phi*k} is a Q-basis of A = Span_Q(D5)!")

def A_to_Hcoords(M):
    sol, _ = H_cols.gauss_jordan_solve(sp.Matrix(M).reshape(64, 1))
    assert H_cols * sol == sp.Matrix(M).reshape(64, 1)
    # returns 4 pairs (a, b) representing a + b*phi on [1, i, j, k]
    return [(sol[m], sol[m + 4]) for m in range(4)]

# Choose base root v0 in orb[0] (default orb[0][0]) and check evaluation map E_{v0}
def analyze_for_base_root(r0_idx, verbose=True):
    v0 = sp.Matrix(R[r0_idx].tolist())
    eval_cols = sp.Matrix.hstack(*[m * v0 for m in H_basis_mats]) # 8 x 8
    det_ev = eval_cols.det()
    assert det_ev != 0
    ev_inv = eval_cols.inv()
    # Embed R^8 -> Q(phi)^4: v -> H_coords
    def vec_to_H(v):
        c = ev_inv * sp.Matrix(v.tolist())
        return [(c[m], c[m + 4]) for m in range(4)]
    def H_to_mat(q):
        return sum(((q[m][0] * sp.eye(8) + q[m][1] * phi_mat) * H_basis_mats[m] for m in range(4)), sp.zeros(8, 8))
    # Check ring multiplication closure on E8 (simple roots)
    Z_closed = True
    denoms = set()
    for a in range(8):
        ea = np.zeros(8, dtype=np.int64); ea[a] = 1
        Ma = H_to_mat(vec_to_H(ea))
        for b in range(8):
            eb = sp.Matrix([1 if m == b else 0 for m in range(8)])
            prod = Ma * eb
            for x in prod:
                denoms.add(x.q)
                if x.q != 1: Z_closed = False
    # Quaternion helpers over Q(phi)
    def q_mul(q1, q2):
        def pmul(x, y):
            return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
        def padd(x, y): return (x[0]+y[0], x[1]+y[1])
        def psub(x, y): return (x[0]-y[0], x[1]-y[1])
        a0,a1,a2,a3 = q1; b0,b1,b2,b3 = q2
        c0 = psub(psub(psub(pmul(a0,b0), pmul(a1,b1)), pmul(a2,b2)), pmul(a3,b3))
        c1 = psub(padd(padd(pmul(a0,b1), pmul(a1,b0)), pmul(a2,b3)), pmul(a3,b2))
        c2 = padd(psub(padd(pmul(a0,b2), pmul(a2,b0)), pmul(a1,b3)), pmul(a3,b1))
        c3 = psub(padd(padd(pmul(a0,b3), pmul(a3,b0)), pmul(a1,b2)), pmul(a2,b1))
        return [c0, c1, c2, c3]
    def q_conj(q): return [q[0], (-q[1][0], -q[1][1]), (-q[2][0], -q[2][1]), (-q[3][0], -q[3][1])]
    def q_norm(q): return q_mul(q, q_conj(q))[0]
    def q_gal(q): return [(a + b, -b) for (a, b) in q]

    # Check trace bilinear form: u_trace depends on whether r0 is in O0 or O1
    norms_o0 = collections.Counter()
    norms_o1 = collections.Counter()
    tr_u_ok = True
    def pmul_qp(x, y):
        return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
    u_trace = (sp.Rational(6, 5), sp.Rational(-2, 5)) if r0_idx in d5_orbs[0] else (sp.Rational(4, 5), sp.Rational(2, 5))
    for oi, orb in enumerate(d5_orbs):
        for ri in orb:
            q = vec_to_H(R[ri])
            nq = q_norm(q)
            unq = pmul_qp(u_trace, nq)
            if 2 * unq[0] + unq[1] != 2: tr_u_ok = False
            if oi == 0: norms_o0[nq] += 1
            else: norms_o1[nq] += 1
    # Verify on all 8 x 8 simple root pairs
    for a in range(8):
        ea = np.zeros(8, dtype=np.int64); ea[a] = 1
        qa = vec_to_H(ea)
        for b in range(8):
            eb = np.zeros(8, dtype=np.int64); eb[b] = 1
            qb = vec_to_H(eb)
            prod_q = q_mul(qa, q_conj(qb))[0]
            uprod = pmul_qp(u_trace, prod_q)
            assert 2 * uprod[0] + uprod[1] == int(C8[a, b])
    if verbose:
        u_str = "(6 - 2*phi)/5" if r0_idx in d5_orbs[0] else "(4 + 2*phi)/5"
        say(f"Base root idx={r0_idx} (det_ev={det_ev}): Z^8 closed={Z_closed} (denoms={sorted(denoms)})")
        say(f"  Exact bilinear form <x, y>_E8 == Tr({u_str} * x * y*) on all 8x8 basis & 240 roots? {tr_u_ok}")
        say(f"  O0 norms: {dict(norms_o0)}, O1 norms: {dict(norms_o1)}")

    # Check coordinates of all 240 roots for 1/2 Z[phi] pattern
    coord_denoms_o0 = sorted({x.q for ri in d5_orbs[0] for pair in vec_to_H(R[ri]) for x in pair})
    coord_denoms_o1 = sorted({x.q for ri in d5_orbs[1] for pair in vec_to_H(R[ri]) for x in pair})

    # Build linear operator templates on Q^8 (in the basis eval_cols):
    # Right mul R(e_m), conjugation K, Galois sigma
    def R_op(q_rhs):
        # matrix in Q^8 sending v -> (H_to_mat(vec_to_H(v)) * H_to_mat(q_rhs)) * v0
        cols = [(H_to_mat(vec_to_H(np.array([1 if a==b else 0 for a in range(8)]))) * H_to_mat(q_rhs)) * v0 for b in range(8)]
        return sp.Matrix.hstack(*cols)
    K_mat = sp.Matrix.hstack(*[H_to_mat(q_conj(vec_to_H(np.array([1 if a==b else 0 for a in range(8)])))) * v0 for b in range(8)])
    Sig_mat = sp.Matrix.hstack(*[H_to_mat(q_gal(vec_to_H(np.array([1 if a==b else 0 for a in range(8)])))) * v0 for b in range(8)])
    assert K_mat * K_mat == sp.eye(8) and Sig_mat * Sig_mat == sp.eye(8)
    assert K_mat * Sig_mat == Sig_mat * K_mat

    # Precompute the 16 L(b_m) R(b_n) matrices over Q (where b_m in H_basis_mats[0..3] with phi split via 8x8!)
    # Actually L(u) R(w) where u, w in H(Q(phi)): the algebra generated by {L(1,i,j,k,phi), R(1,i,j,k,phi)}
    # Notice L(phi) == R(phi) == phi_mat! So {L(e_a) R(e_b)}_{a,b in 0..3} span 16-dim over Q(phi), 32-dim over Q!
    L4 = [sp.eye(8), i_mat, j_mat, k_mat]
    R4 = [R_op([(sp.Integer(1 if r == m else 0), sp.Integer(0)) for r in range(4)]) for m in range(4)]
    # Check [L4[a], R4[b]] == 0!
    for La in L4:
        for Rb in R4:
            assert La * Rb == Rb * La
    LR32 = [La * Rb for La in L4 for Rb in R4] + [phi_mat * La * Rb for La in L4 for Rb in R4]
    LR32_cols = sp.Matrix.hstack(*[m.reshape(64, 1) for m in LR32])
    assert LR32_cols.rank() == 32
    Full64_cols = sp.Matrix.hstack(LR32_cols, sp.Matrix.hstack(*[(m * Sig_mat).reshape(64, 1) for m in LR32]))
    from sympy.polys.matrices import DomainMatrix
    inv64 = DomainMatrix.from_Matrix(Full64_cols).to_field().inv().to_Matrix()
    assert Full64_cols * inv64 == sp.eye(64)

    def sym_to_pair(expr):
        expr = sp.expand(expr)
        u = expr.subs(sp.sqrt(5), 0)
        v = (expr - u).subs(sp.sqrt(5), 1)
        return (sp.Rational(u - v), sp.Rational(2) * v)

    def normalize_lr_unit(l_vec, r_vec):
        phi_sym = (1 + sp.sqrt(5)) / 2
        nl_s = sp.simplify(sum(x*x for x in l_vec))
        for s_cand in [sp.Integer(1), phi_sym/2, (phi_sym-1)/2, phi_sym, phi_sym-1, sp.Rational(1,2), 1/phi_sym, -1]:
            if sp.simplify(nl_s / (s_cand**2)) == 1:
                l_new = [sym_to_pair(sp.simplify(x / s_cand)) for x in l_vec]
                r_new = [sym_to_pair(sp.simplify(x * s_cand)) for x in r_vec]
                return l_new, r_new
        return [sym_to_pair(x) for x in l_vec], [sym_to_pair(x) for x in r_vec]

    def decompose_op(T_mat):
        best = {}
        phi_sym = (1 + sp.sqrt(5)) / 2
        for tag, post in [("id", sp.eye(8)), ("conj", K_mat), ("gal", Sig_mat), ("gal_conj", Sig_mat * K_mat)]:
            M = T_mat * post
            sol64 = inv64 * M.reshape(64, 1)
            if any(sol64[k, 0] != 0 for k in range(32, 64)):
                continue
            sol = sol64[:32, :]
            C_pairs = [[(sol[4*a + b, 0], sol[16 + 4*a + b, 0]) for b in range(4)] for a in range(4)]
            C_sym = sp.Matrix(4, 4, lambda a, b: C_pairs[a][b][0] + C_pairs[a][b][1] * phi_sym)
            rk = int(C_sym.rank())
            rec = {"type": tag, "Qphi_tensor_rank": rk}
            if rk == 1:
                nz_r = [a for a in range(4) if any(C_sym[a, b] != 0 for b in range(4))][0]
                nz_c = [b for b in range(4) if C_sym[nz_r, b] != 0][0]
                l_vec = [sp.simplify(C_sym[a, nz_c]) for a in range(4)]
                r_vec = [sp.simplify(C_sym[nz_r, b] / l_vec[nz_r]) for b in range(4)]
                lp, rp = normalize_lr_unit(l_vec, r_vec)
                rec["l"] = [[str(x) for x in p] for p in lp]
                rec["r"] = [[str(x) for x in p] for p in rp]
                rec["norm_l"] = [str(x) for x in q_norm(lp)]
                rec["norm_r"] = [str(x) for x in q_norm(rp)]
            best[tag] = rec
        if not best:
            sol64 = inv64 * T_mat.reshape(64, 1)
            def part_info(offset):
                C_sym = sp.Matrix(4, 4, lambda a, b: sol64[offset + 4*a + b, 0] + sol64[offset + 16 + 4*a + b, 0] * phi_sym)
                return int(C_sym.rank())
            rk_id, rk_gal = part_info(0), part_info(32)
            sol64k = inv64 * (T_mat * K_mat).reshape(64, 1)
            def part_info_k(offset):
                C_sym = sp.Matrix(4, 4, lambda a, b: sol64k[offset + 4*a + b, 0] + sol64k[offset + 16 + 4*a + b, 0] * phi_sym)
                return int(C_sym.rank())
            rk_k_id, rk_k_gal = part_info_k(0), part_info_k(32)
            T_np = np.array(T_mat.tolist(), dtype=np.int64)
            tp = perm_of(T_np)
            o0_set, o1_set = set(d5_orbs[0]), set(d5_orbs[1])
            o0_img = (sum(1 for i in d5_orbs[0] if int(tp[i]) in o0_set), sum(1 for i in d5_orbs[0] if int(tp[i]) in o1_set))
            best["mixed_64"] = {
                "det": int(T_mat.det()),
                "commutes_with_phi": bool(T_mat * phi_mat == phi_mat * T_mat),
                "anticommutes_with_S5": bool(T_mat * S5_mat == -S5_mat * T_mat),
                "rank_id_gal": [rk_id, rk_gal],
                "rank_conj_galconj": [rk_k_id, rk_k_gal],
                "O0_goes_to_(O0,O1)": list(o0_img),
            }
        return best

    gamma_v = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
    ops = {
        "a5=W^6": sp.Matrix(W6.tolist()),
        "b5=H^6": sp.Matrix(H6.tolist()),
        "z5": sp.Matrix(z5.tolist()),
        "a3=W^10": sp.Matrix(W10.tolist()),
        "b3=H^10": sp.Matrix(H10.tolist()),
        "a2=s_gamma": sp.Matrix(W15.tolist()),
        "b2=s_alpha2": sp.Matrix(H15.tolist()),
        "W": sp.Matrix(Wm.tolist()),
        "H": sp.Matrix(Hm.tolist()),
        "g": sp.Matrix(Gm.tolist()),
        "-1": -sp.eye(8),
    }
    op_res = {}
    for name, T in ops.items():
        op_res[name] = decompose_op(T)
    vecs = {
        "bW": vec_to_H(np.array(B_A, dtype=np.int64)),
        "bH": vec_to_H(Gm @ np.array(B_A, dtype=np.int64)),
        "gamma": vec_to_H(gamma_v),
        "alpha2": vec_to_H(np.array(ALPHA2, dtype=np.int64)),
    }
    vecs_fmt = {k: [[str(x) for x in p] for p in v] for k, v in vecs.items()}
    return {
        "r0_idx": r0_idx,
        "r0_vec": R[r0_idx].tolist(),
        "det_ev": int(det_ev) if det_ev.is_Integer else str(det_ev),
        "Z_closed": Z_closed,
        "denoms": [int(x) for x in denoms],
        "tr_norm_eq_E8": tr_u_ok,
        "norms_o0": {str(k): v for k, v in norms_o0.items()},
        "norms_o1": {str(k): v for k, v in norms_o1.items()},
        "coord_denoms_o0": [int(x) for x in coord_denoms_o0],
        "coord_denoms_o1": [int(x) for x in coord_denoms_o1],
        "operators": op_res,
        "vectors": vecs_fmt,
    }

res_o0_a = analyze_for_base_root(d5_orbs[0][0], verbose=True)
say("Operators for base root in O0:", json.dumps({k: v for k, v in res_o0_a["operators"].items()}, indent=2))
say("Vectors for base root in O0:", json.dumps(res_o0_a["vectors"], indent=2))
res_o0_b = analyze_for_base_root(d5_orbs[0][7], verbose=False)
res_o1_a = analyze_for_base_root(d5_orbs[1][0], verbose=True)
say("Base dependence O0[7] det_ev:", res_o0_b["det_ev"], "W form:", res_o0_b["operators"]["W"])
say("Base dependence O1[0] det_ev:", res_o1_a["det_ev"], "W form:", res_o1_a["operators"]["W"])

# 6. Now do p=3 Hurwitz units on D4^perp!
W10_sp = sp.Matrix(W10.tolist()); H10_sp = sp.Matrix(H10.tolist())
fixed_basis = (sp.Matrix.vstack(W10_sp - sp.eye(8), H10_sp - sp.eye(8))).nullspace()
assert len(fixed_basis) == 4
C8_sp = sp.Matrix(C8.tolist())
F_mat = sp.Matrix.hstack(*fixed_basis) # 8 x 4
U_basis = (F_mat.T * C8_sp).nullspace()
assert len(U_basis) == 4
U_mat = sp.Matrix.hstack(*U_basis) # 8 x 4

# Roots in fixed D4 and in U = D4^perp
roots_fixed = [i for i in range(240) if np.array_equal(W10 @ R[i], R[i]) and np.array_equal(H10 @ R[i], R[i])]
roots_U = [i for i in range(240) if all(int(R[i] @ C8 @ R[j]) == 0 for j in roots_fixed)]
say(f"p=3 spaces: |roots_fixed(D4)| = {len(roots_fixed)}, |roots_U(D4^perp)| = {len(roots_U)}")
assert len(roots_fixed) == 24 and len(roots_U) == 24

# Restrict a3 = W10 and b3 = H10 to U (4x4 rational matrices in basis U_mat)
def restrict_U(M8):
    # M8 * U_mat = U_mat * M4 => M4 = (U^T C8 U)^-1 U^T C8 M8 U
    G_U = U_mat.T * C8_sp * U_mat
    return G_U.inv() * U_mat.T * C8_sp * M8 * U_mat

a3_U = restrict_U(W10_sp); b3_U = restrict_U(H10_sp)
assert a3_U**3 == sp.eye(4) and b3_U**3 == sp.eye(4)

# Build G4 = <a3_U, b3_U> (order 24) and its derived subgroup Q8 (order 8)
def enum_sp4(gens):
    id4 = sp.eye(4)
    s = {tuple(id4): id4}; q = collections.deque([id4])
    while q:
        c = q.popleft()
        for g in gens:
            n = g * c; k = tuple(n)
            if k not in s: s[k] = n; q.append(n)
    return list(s.values())

G4_U = enum_sp4([a3_U, b3_U])
q8_c1 = a3_U * b3_U * a3_U**2 * b3_U**2
q8_c2 = a3_U * q8_c1 * a3_U**2
Q8_U = enum_sp4([q8_c1, q8_c2])
say(f"|G4_U| = {len(G4_U)}, |Q8_U| = {len(Q8_U)}")
assert len(G4_U) == 24 and len(Q8_U) == 8

# Pick iH, jH in Q8_U and u0 in roots_U
q8_ord4 = [m for m in Q8_U if m != sp.eye(4) and m * m == -sp.eye(4)]
iH = q8_ord4[0]; jH = [m for m in q8_ord4 if m * iH == -iH * m][0]; kH = iH * jH
u0_idx = roots_U[0]
# Express u0 in U_mat coords
G_U = U_mat.T * C8_sp * U_mat
u0_U = G_U.inv() * U_mat.T * C8_sp * sp.Matrix(R[u0_idx].tolist())
H3_basis = [sp.eye(4), iH, jH, kH]
evU = sp.Matrix.hstack(*[m * u0_U for m in H3_basis])
assert evU.det() != 0
evU_inv = evU.inv()
def U_to_Hur(v8):
    vU = G_U.inv() * U_mat.T * C8_sp * sp.Matrix(v8.tolist())
    return list(evU_inv * vU)

hur_coords_24 = [U_to_Hur(R[i]) for i in roots_U]
say(f"24 roots in D4^perp as Hurwitz units (sample 6): {[ [str(x) for x in c] for c in hur_coords_24[:6] ]}")
# Verify these 24 are EXACTLY the 24 Hurwitz units {+-1,+-i,+-j,+-k,(+-1+-i+-j+-k)/2}!
hur_set_expected = set()
for a in range(4):
    for sgn in (1, -1):
        v = [sp.Integer(0)]*4; v[a] = sp.Integer(sgn); hur_set_expected.add(tuple(v))
for s0 in (1, -1):
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                hur_set_expected.add((sp.Rational(s0,2), sp.Rational(s1,2), sp.Rational(s2,2), sp.Rational(s3,2)))
assert set(tuple(c) for c in hur_coords_24) == hur_set_expected
say("Verified 24 roots in D4^perp == EXACT 24 Hurwitz units {+-1,+-i,+-j,+-k,(+-1+-i+-j+-k)/2}!")

# Decompose a3_U, b3_U in Hurwitz L(p) R(r) over Q!
def Hur_R_op(r_vec):
    # (u * r_vec) via left-eval matrix
    def hm(q): return q[0]*sp.eye(4) + q[1]*iH + q[2]*jH + q[3]*kH
    cols = []
    for m in range(4):
        em = [sp.Integer(1 if a==m else 0) for a in range(4)]
        cols.append(hm(em) * hm(r_vec) * u0_U) # Note: hm(em)*hm(r)*u0 is evU * hm(em)*r
    # Wait: v -> phi(v)*r => evU * coords(phi(v)*r), in U_mat coords:
    cols2 = []
    for m in range(4):
        # m-th col of U_mat basis -> Hurwitz q -> q * r -> evU * (q*r)
        qm = list(evU_inv[:, m])
        prod_q = list(evU * (hm(qm) * sp.Matrix(r_vec)))
        # hm(qm) * sp.Matrix(r_vec) == qm * r_vec! Wait hm maps (q0,q1,q2,q3) to matrix; hm(qm)*r doesn't equal qm*r without matrix of R!
        # Simpler: right mul matrix of q=(q0,q1,q2,q3) on H:
    R_mat = lambda r: sp.Matrix([
        [r[0], -r[1], -r[2], -r[3]],
        [r[1],  r[0],  r[3], -r[2]],
        [r[2], -r[3],  r[0],  r[1]],
        [r[3],  r[2], -r[1],  r[0]],
    ])
    # Wait check (i) * (r): [0,1,0,0] * r -> [-r1, r0, r3, -r2]? Check: i*(r0+r1 i + r2 j + r3 k) = r0 i - r1 + r2 k - r3 j = (-r1, r0, -r3, r2)!
    R_mat = lambda r: sp.Matrix([
        [r[0], -r[1], -r[2], -r[3]],
        [r[1],  r[0], -r[3],  r[2]],
        [r[2],  r[3],  r[0], -r[1]],
        [r[3], -r[2],  r[1],  r[0]],
    ])
    # Wait column m is em * r! i*r = (-r1, r0, -r3, r2) -> col 1 is [-r1, r0, -r3, r2]! Transpose!
    R_mat = lambda r: sp.Matrix([
        [r[0], -r[1], -r[2], -r[3]],
        [r[1],  r[0],  r[3], -r[2]],
        [r[2], -r[3],  r[0],  r[1]],
        [r[3],  r[2], -r[1],  r[0]],
    ]) # Verify: col 1 (i*r) = [-r1, r0, -r3, r2] matches! Wait: row 2 col 1 is -r3, row 3 col 1 is r2 -> matches!
    return evU * R_mat(r_vec) * evU_inv

Hur_R4 = [Hur_R_op([1 if a==m else 0 for a in range(4)]) for m in range(4)]
Hur_LR16 = [L * Rt for L in H3_basis for Rt in Hur_R4]
Hur_cols16 = sp.Matrix.hstack(*[m.reshape(16, 1) for m in Hur_LR16])
assert Hur_cols16.rank() == 16

def decomp_Hur(T4):
    sol, _ = Hur_cols16.gauss_jordan_solve(T4.reshape(16, 1))
    assert Hur_cols16 * sol == T4.reshape(16, 1)
    C = sp.Matrix(4, 4, lambda a, b: sol[4*a + b])
    rk = C.rank()
    assert rk == 1
    nz_r = [a for a in range(4) if any(C[a, b] != 0 for b in range(4))][0]
    nz_c = [b for b in range(4) if C[nz_r, b] != 0][0]
    l = [C[a, nz_c] for a in range(4)]
    r = [C[nz_r, b] / l[nz_r] for b in range(4)]
    # Normalize so norm(l) == 1
    nl = sum(x*x for x in l)
    sf_l = sp.sqrt(nl)
    if sf_l.is_Rational:
        l = [x / sf_l for x in l]
        r = [x * sf_l for x in r]
    return {"l": [str(x) for x in l], "r": [str(x) for x in r], "norm_l": str(sum(x*x for x in l)), "norm_r": str(sum(x*x for x in r))}

hur_a3 = decomp_Hur(a3_U)
hur_b3 = decomp_Hur(b3_U)
say(f"p=3 Hurwitz decomposition: a3 = {hur_a3}, b3 = {hur_b3}")

# 7. Compare D4^perp (U) with CopiesAsQuaternions span(tau) (CRY-869)
# In CopiesAsQuaternions.lean line 38: D4 simple roots are [-alpha_7, -alpha_8, theta, rPlusInt 2 3]
e_a7 = sp.Matrix([0,0,0,0,0,0,1,0])
e_a8 = sp.Matrix([0,0,0,0,0,0,0,1])
theta_v = sp.Matrix([2,3,4,6,5,4,3,2])
# Project e_a7, e_a8, theta onto U (4D) and fixed (4D):
def proj_norms(v):
    pF = F_mat * (F_mat.T * C8_sp * F_mat).inv() * (F_mat.T * C8_sp * v)
    pU = U_mat * G_U.inv() * (U_mat.T * C8_sp * v)
    return (str((pF.T * C8_sp * pF)[0,0]), str((pU.T * C8_sp * pU)[0,0]), str((v.T * C8_sp * v)[0,0]))

say("Overlap of CopiesAsQuaternions (CRY-869: -alpha_7, -alpha_8, theta in span(tau)) with (fixed_D4, U=D4^perp):")
say("  -alpha_7 (norm2=2): (norm2_in_D4_fixed, norm2_in_U) =", proj_norms(-e_a7))
say("  -alpha_8 (norm2=2): (norm2_in_D4_fixed, norm2_in_U) =", proj_norms(-e_a8))
say("  theta    (norm2=2): (norm2_in_D4_fixed, norm2_in_U) =", proj_norms(theta_v))

OUT = {
    "D5_order": len(D5),
    "D5_orbits_on_240": [len(o) for o in d5_orbs],
    "icosian_base_O0": res_o0_a,
    "icosian_base_O0_alt": {"r0_idx": res_o0_b["r0_idx"], "det_ev": res_o0_b["det_ev"], "W_op": res_o0_b["operators"]["W"]},
    "icosian_base_O1": {"r0_idx": res_o1_a["r0_idx"], "det_ev": res_o1_a["det_ev"], "Z_closed": res_o1_a["Z_closed"], "norms_o0": res_o1_a["norms_o0"], "norms_o1": res_o1_a["norms_o1"], "W_op": res_o1_a["operators"]["W"]},
    "p3_hurwitz": {
        "n_fixed_D4": len(roots_fixed),
        "n_U_roots": len(roots_U),
        "G4_order": len(G4_U),
        "Q8_order": len(Q8_U),
        "a3_U_hurwitz": hur_a3,
        "b3_U_hurwitz": hur_b3,
    },
    "cry869_overlap": {
        "neg_alpha7": proj_norms(-e_a7),
        "neg_alpha8": proj_norms(-e_a8),
        "theta": proj_norms(theta_v),
    },
}
(D / "results.json").write_text(json.dumps(OUT, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
