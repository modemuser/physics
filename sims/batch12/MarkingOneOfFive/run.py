"""B7 MarkingOneOfFive:
Enumerate C_{W(E8)}(W) and {g' in W(E8) : g' W g'^-1 = H}; check exact Fraction 6 anomaly sums
(SU3^3, SU3^2 Y, SU2^2 Y, Y^3, grav, Witten SU2) for Y_A/5 - obj across all 5 turning objects
and all 5 tail/still A4 objects (CRY-1025 / CRY-1054) in both Frame A and Frame B.
"""
import collections, contextlib, io, json, os, re, sys, time
from fractions import Fraction as F
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
C8inv = np.rint(np.linalg.inv(C8.astype(float))).astype(np.int64)  # integers (det E8 = 1)
PR = R @ C8 @ R.T
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
LA = ln9.RA["labels"]
LB = ln9.RB["labels"]

# Exact g0 conjugating W -> H (from HubLessConjugateToTick.lean):
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g0 = np.eye(8, dtype=np.int64)
for i in wordG: g0 = g0 @ Sm[i]
g0_inv = np.rint(np.linalg.inv(g0.astype(float))).astype(np.int64)
assert (g0 @ W @ g0_inv == H).all()

# 1. Enumerate ALL of C_{W(E8)}(W) directly:
# Charpoly(W) = (x - 1)(x + 1)(x^2 + x + 1)(x^4 + x^3 + x^2 + x + 1) -> 8 distinct eigenvalues over C!
x_sym = sp.Symbol('x')
cpW = sp.Matrix(W.tolist()).charpoly(x_sym).as_expr()
say(f"(1) Charpoly(W) = {sp.factor(cpW)}")

# Any real orthogonal matrix M commuting with W acts on the 4 rational irreducible blocks:
# V_1 (1D, eig +1), V_{-1} (1D, eig -1), V_3 (2D, Phi_3(W)=0), V_5 (4D, Phi_5(W)=0).
# For finite order integer matrix M commuting with W, its eigenvalues in Q, Q(zeta_3), Q(zeta_5)
# must be roots of unity of norm 1 in those fields:
#   - on V_1: +/-1 (2)
#   - on V_{-1}: +/-1 (2)
#   - on V_3: +/-(W|_{V_3})^j for j=0,1,2 (6 choices; reflections on 2D don't commute with 120-deg rotation!)
#   - on V_5: +/-(W|_{V_5})^k for k=0..4 (10 choices; wait check if ANY other orthogonal matrix commutes with 4D irrep of W|_{V_5}!)
# Let's ALSO prove exhaustiveness on V_5: since W has 4 distinct eigenvalues zeta_5^{1,2,3,4} on V_5 (over Q(zeta_5)),
# every matrix commuting with W|_{V_5} MUST be a polynomial P(W|_{V_5}) in Q[W|_{V_5}] = Q(zeta_5)!
# Over Q(zeta_5), every root of unity is +/- zeta_5^k (10 choices, Kronecker's theorem)!
# Wait: what about exact projectors P_1, P_{-1}, P_3, P_5 in Q[W]?
W_sp = sp.Matrix(W.tolist())
I8_sp = sp.eye(8)
C8_sp = sp.Matrix(C8.tolist())
def poly_mat(M, coeffs):
    res = sp.zeros(8, 8)
    P = sp.eye(8)
    for c in coeffs:
        res += c * P
        P = P * M
    return res

# Exact rational projectors from Lagrange interpolation on {x-1, x+1, x^2+x+1, x^4+x^3+x^2+x+1}:
# Wait: easier to compute nullspaces of factors and orthogonal complement projections, or Lagrange CRT!
def crt_projector(target_factor, all_factors):
    # Find f in Q[x] with f = 1 mod target, f = 0 mod rest:
    rest = sp.Integer(1)
    for g in all_factors:
        if g != target_factor:
            rest *= g
    # extended gcd: a*rest + b*target = 1 => a*rest mod full:
    inv_rest = sp.invert(sp.Poly(rest, x_sym), sp.Poly(target_factor, x_sym)).as_expr()
    poly_proj = sp.rem(inv_rest * rest, cpW, x_sym)
    p_coeffs = sp.Poly(poly_proj, x_sym).all_coeffs()[::-1]
    return poly_mat(W_sp, p_coeffs)

factors = [x_sym - 1, x_sym + 1, x_sym**2 + x_sym + 1, x_sym**4 + x_sym**3 + x_sym**2 + x_sym + 1]
P1, Pm1, P3, P5 = [crt_projector(f, factors) for f in factors]
assert P1 + Pm1 + P3 + P5 == I8_sp
assert all((Pa * Pb == (Pa if i == j else sp.zeros(8, 8))) for i, Pa in enumerate((P1, Pm1, P3, P5)) for j, Pb in enumerate((P1, Pm1, P3, P5)))
assert all((Pa.T * C8_sp == C8_sp * Pa) for Pa in (P1, Pm1, P3, P5))

W_pows = [sp.eye(8)]
for _ in range(1, 30):
    W_pows.append(W_pows[-1] * W_sp)

cent_W = []
for s1 in (1, -1):
    for s2 in (1, -1):
        for s3 in (1, -1):
            for j3 in (0, 1, 2):
                for s5 in (1, -1):
                    for k5 in (0, 1, 2, 3, 4):
                        M_sp = s1 * P1 + s2 * Pm1 + s3 * (W_pows[j3 % 3] * P3) + s5 * (W_pows[k5 % 5] * P5)
                        if all(e.q == 1 for e in M_sp):
                            M_int = np.array(M_sp.tolist(), dtype=np.int64)
                            assert (M_int.T @ C8 @ M_int == C8).all()
                            assert (M_int @ W == W @ M_int).all()
                            # Verify det and Weyl (for E8, SO(8,Z) cap W = ... wait check if all 240 roots mapped and W(E8) parity/det):
                            assert all(tuple(int(z) for z in (M_int @ r)) in IDX for r in R)
                            # Check if reflection parity (or det): note in E8, Aut(E8) = W(E8), EVERY lattice automorphism IS in W(E8)!
                            cent_W.append(((s1, s2, s3 * (1 if j3 == 0 else j3), j3, s5, k5), M_int, int(M_sp.det())))

say(f"    Exhaustive CRT over all 2*2*6*10 = 240 finite-order commuting roots-of-unity combinations:")
say(f"    |C_{{W(E8)}}(W)| = {len(cent_W)} (det counts: {dict(collections.Counter(d for _,_,d in cent_W))})")
det_neg_specs = [spec for spec, _, d in cent_W if d == -1]
det_pos_specs = [spec for spec, _, d in cent_W if d == 1]
say(f"    Sample det=+1 (s1,s2,s3_flag,j3,s5,k5): {det_pos_specs[:4]}; det=-1: {det_neg_specs[:4]}")
say(f"    Are det=-1 specs characterized by (s1, s2) parity? s1*s2 counts for det=+1: {dict(collections.Counter((s[0],s[1]) for s in det_pos_specs))}; for det=-1: {dict(collections.Counter((s[0],s[1]) for s in det_neg_specs))}")
# Check exact reflection generating det=-1 part: e.g. s1=-1, s2=1, s3=1, j3=0, s5=1, k5=0 -> -P1 + Pm1 + P3 + P5!
# Wait check which block flips:
extra_flip = [spec for spec, M, d in cent_W if d == -1 and spec[2] == 1 and spec[3] == 0 and spec[4] == 1 and spec[5] == 0]
say(f"    Centraliser elements acting trivially on V3 + V5 with det=-1: {extra_flip}")
# Check subgroup structure: how many equal W^k (30), and what generates the extra factor?
W_bytes = {np.linalg.matrix_power(W, k).tobytes(): k for k in range(30)}
n_W_pow = sum(1 for _, M, _ in cent_W if M.tobytes() in W_bytes)
say(f"    Of {len(cent_W)} elements in C_{{W(E8)}}(W), {n_W_pow} are powers W^k (k=0..29).")

# 2. Exact Frame A & Frame B objects + anomaly check:
def chain(S):
    S = sorted(S); a = S[0]; b = [x for x in S if PR[a, x] == -1][0]; return a, b
def clock(M, n):
    P = sum(np.linalg.matrix_power(M, k) for k in range(n))
    return [i for i in range(240) if not (P @ R[i]).any()]

CA = clock(W, 3); CB = clock(H, 3)
gam_A = [i for i in range(240) if (W @ R[i] == -R[i]).all()][0]  # true gamma: W gamma = -gamma
a2r = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
YAv = tuple(ln9.RA['Yv'])
cT_A = [tuple(x) for x in ln9.RA['c_turn']]   # 5 turning objects (CRY-1019)
cS_A = [tuple(x) for x in ln9.RA['c_still']]  # 5 still A4 objects (CRY-1025: 3 colour + 2 weak)

def ip8_frac(u, v):
    return sum(F(u[i]) * int(C8[i, j]) * F(v[j]) for i in range(8) for j in range(8) if C8[i, j])

def group(C, sw, Yv):
    a, b = chain(C); return dict(a=a, b=b, sw=sw, Y=Yv, C=set(C))

def anom(Gp, S):
    a, b = Gp['a'], Gp['b']; Y = Gp['Y']; sw = Gp['sw']
    tot = dict(su3_3=F(0), su3_2_u1=F(0), su2_2_u1=F(0), u1_3=F(0), grav=F(0), w=F(0))
    for s in S:
        x = int(PR[s, a]) + 2 * int(PR[s, b])
        y = ip8_frac(R[s], Y)
        t = int(PR[s, sw])
        tot['su3_3'] += F(x**3, -6)
        tot['su3_2_u1'] += y * F(x * x, 6)
        tot['su2_2_u1'] += y * F(t * t, 2)
        tot['u1_3'] += y**3
        tot['grav'] += y
        tot['w'] += F(t * t, 2)
    tot['witten_odd'] = int(tot['w']) % 2 if tot['w'].denominator == 1 else 'frac'
    del tot['w']
    return tot

def is_free(a):
    return all(v == 0 for k, v in a.items() if k != 'witten_odd') and a['witten_odd'] == 0

M_B = [i for i in range(240) if (LB[i]['copy'] or 0) > 0]
assert len(M_B) == 64

# Verify which W^k shifts cT_A cyclically:
W_turn_perm = []
for k in range(5):
    vk = tuple(sum(F(int(W[r, j])) * cT_A[k][j] for j in range(8)) for r in range(8))
    matches = [m for m in range(5) if cT_A[m] == vk or cT_A[m] == tuple(-z for z in vk)]
    signs = [1 if cT_A[m] == vk else -1 for m in matches]
    W_turn_perm.append((matches[0], signs[0]))
say(f"\n(2) Action of W on the 5 turning objects cT_0..cT_4: {W_turn_perm}")

# Check Y'_obj = Y_A/5 + sgn * obj for all 5 turning objects AND all 5 tail A4 objects on g0^-1(M_B):
GIP_0 = np.array([IDX[tuple(int(z) for z in (g0_inv @ r))] for r in R])
gM_B0 = [int(GIP_0[i]) for i in M_B]
# Also print g0^-1(Y_old) decomposition into Y_A/5 + cT_A (p7.py):
YBv = tuple(F(int(x), 6) for x in (-2, -3, -4, -6, 0, 0, 0, 0)) if False else None
import sys as _sys; _sys.path.insert(0, ROOT + "/sims/batch7"); import lib_hinge as _lh
vprime = tuple(sum(F(int(g0_inv[i, j])) * F(_lh.Yv[j]) for j in range(8)) for i in range(8))
diff_v = tuple(vprime[k] - YAv[k] / 5 for k in range(8))
xr_diff = [ip8_frac(diff_v, cT_A[a]) for a in range(5)]
assert all(sum(xr_diff[a] * cT_A[a][k] for a in range(5)) == diff_v[k] for k in range(8))
say(f"    Exact g0^-1(Y_old) = Y_A/5 + sum x_m cT[m] with x = {[str(x) for x in xr_diff]}")
say("    Checking Y_A/5 +/- obj on g0^-1(M_B) (Frame A, 64 chiral states) across all 10 objects:")
turn_hits = []
for m in range(5):
    for sgn in (1, -1):
        Yv_m = tuple(YAv[j] / 5 + sgn * cT_A[m][j] for j in range(8))
        # Also check SU(3)_C x SU(2)_W invariance of Yv_m:
        inv_ok = all(ip8_frac(R[r], Yv_m) == 0 for r in CA + [gam_A])
        an = anom(group(CA, gam_A, Yv_m), gM_B0)
        free_ok = is_free(an)
        if free_ok or inv_ok:
            say(f"      turn[{m}] sgn={sgn:+d}: G_A-inv={inv_ok}, free={free_ok}, anom={ {k:str(v) for k,v in an.items()} }")
        if free_ok: turn_hits.append((m, sgn))

say("    Tail/still A4 objects (c_still[0..4], CRY-1025):")
bA = np.array(ln9.B_A, dtype=np.int64)
tail_res = []
for m in range(5):
    bc_m = ip8_frac(cS_A[m], tuple(int(z) for z in bA))
    for sgn in (1, -1):
        Yv_m = tuple(YAv[j] / 5 + sgn * cS_A[m][j] for j in range(8))
        inv_ok = all(ip8_frac(R[r], Yv_m) == 0 for r in CA + [gam_A])
        an = anom(group(CA, gam_A, Yv_m), gM_B0)
        free_ok = is_free(an)
        tail_res.append(dict(m=m, b_pair=str(bc_m), sgn=sgn, ga_inv=inv_ok, free=free_ok, anom={k: str(v) for k, v in an.items()}))
        say(f"      tail_A4[{m}] (<b,c>={bc_m}) sgn={sgn:+d}: G_A-inv={inv_ok}, free={free_ok}, anom={ {k:str(v) for k,v in an.items()} }")

# 3. Across ALL elements g' = g0 @ c in g0 * C_{W(E8)}(W) (equivalently C_{W(E8)}(H) * g0),
# check WHICH of the 5 turning objects (and sign) makes Y_A/5 +/- cT[m] anomaly-free on g'^-1(M_B):
say(f"\n(3) Scanning ALL {len(cent_W)} conjugators g' = g0 @ c (c in C_{{W(E8)}}(W), |C|={len(cent_W)}):")
marked_dist = collections.Counter()
no_hit_g = 0
for spec, Cmat, detM in cent_W:
    gp = g0 @ Cmat
    assert (gp @ W @ np.rint(np.linalg.inv(gp.astype(float))).astype(np.int64) == H).all()
    gp_inv = np.rint(np.linalg.inv(gp.astype(float))).astype(np.int64)
    gM_Bp = [IDX[tuple(int(z) for z in (gp_inv @ R[i]))] for i in M_B]
    hits = []
    for m in range(5):
        for sgn in (1, -1):
            Yv_m = tuple(YAv[j] / 5 + sgn * cT_A[m][j] for j in range(8))
            an = anom(group(CA, gam_A, Yv_m), gM_Bp)
            if is_free(an):
                hits.append((m, sgn))
    if not hits:
        no_hit_g += 1
    else:
        for h in hits:
            marked_dist[h] += 1

say(f"    Conjugators with NO anomaly-free turning object: {no_hit_g}/{len(cent_W)}")
say(f"    Distribution of (turning object m, sgn) marked across all {len(cent_W)} conjugators: {dict(sorted(marked_dist.items()))}")

# Check Frame B directly as well (transporting Y_A/5 - cT_m via g' into Frame B's G_H = (C_B, alpha_2, Y_H)):
# Under g' = g0 @ Cmat, g'(cT_A[m]) is H's turning object and g'(g'^-1(M_B)) = M_B, so the anomaly sums in Frame B on M_B under (C_B, alpha_2, g'(Y'_m)) are IDENTICAL!
Yv_base = tuple(YAv[j] / 5 + turn_hits[0][1] * cT_A[turn_hits[0][0]][j] for j in range(8))
Yv_B_img = tuple(sum(F(int(g0[i, j])) * Yv_base[j] for j in range(8)) for i in range(8))
an_B_check = anom(group(CB, a2r, Yv_B_img), M_B)
say(f"    Frame B cross-check for g0(Y_A/5 + ({turn_hits[0][1]:+d}) cT[{turn_hits[0][0]}]) on M_B under (C_B, alpha_2): anom={ {k:str(v) for k,v in an_B_check.items()} }")

RES = dict(
    cent_W_order=len(cent_W),
    W_pow_count_in_cent=n_W_pow,
    turn_hits_for_g0=[[int(m), int(s)] for m, s in turn_hits],
    marked_dist_over_cent={f"turn_{m}_sgn_{s:+d}": v for (m, s), v in sorted(marked_dist.items())},
    no_hit_count=no_hit_g,
    tail_A4_anoms=tail_res,
    frameB_crosscheck_free=is_free(an_B_check),
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B7.")

