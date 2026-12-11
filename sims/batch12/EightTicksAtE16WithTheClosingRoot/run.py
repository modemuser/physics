"""B6 EightTicksAtE16WithTheClosingRoot:
Replace theta with the closing root gamma' (Frame A: gamma with W; Frame B: g8(gamma)=-alpha_2 with H)
in the eight ticks T'_j at E16 = E8 + L_8:
- Exact 16x16 integer matrices in split basis (E8, L_8), exact G16 isometry
- Gain g'(alpha) = <M_tick alpha, gamma'> histogram (1, 56, 126, 56, 1) and expression in A4 still objects & 8 objects
- S9/A9 tail structure T'_i T'_j^-1 and S8 link permutation equivariance
- phi-equivariance tests on E7_L (= theta^perp) and on gamma'^perp under T_j vs T'_j, W, and c_7.
"""
import collections, contextlib, io, json, os, re, sys, time
from fractions import Fraction as F
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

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
PR = R @ C8 @ R.T
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
th = np.array(ln9.THETA8, dtype=np.int64)
# True weak/closing root with W^15 r = -r and W r = -r (note ln9.GAMMA0 is [2,3,4,6,4,3,2,1], NOT gamma!):
gamA = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)
assert (W @ gamA == -gamA).all()
bA = np.array(ln9.B_A, dtype=np.int64)
assert int(gamA @ C8 @ bA) == 0

# Get exact g8 from HubLessConjugateToTick.lean:
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
m_re = re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S)
wordG = [int(x) for x in m_re.group(1).replace('\n', ' ').split(',')]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
assert (g8 @ W @ g8_inv == H).all()
gamB = g8 @ gamA  # -alpha_2 in Frame B
thB = g8 @ th
bB = g8 @ bA

# Split Gram G16 = diag(C8, I_8 - J_8):
G8_L = -np.ones((8, 8), dtype=np.int64)
np.fill_diagonal(G8_L, 0)
G16 = np.zeros((16, 16), dtype=np.int64)
G16[:8, :8] = C8
G16[8:, 8:] = G8_L
Id16 = np.eye(16, dtype=np.int64)

def build_T_prime(r_close, M_tick, j):
    """Exact 16x16 integer matrix in split basis (E8, L_8):
    T'(r_close, M_tick, j) = S_{(r_close, e_j)} @ diag(s_{r_close} M_tick, I_8).
    When (r_close, M_tick) = (theta, W), this is IDENTICAL to run1848's split16(T_j)."""
    u = np.zeros(16, dtype=np.int64); u[:8] = r_close; u[8 + j] = 1
    S_u = Id16 - np.outer(u, G16 @ u)
    s_rc = np.eye(8, dtype=np.int64) - np.outer(r_close, C8 @ r_close)
    D = Id16.copy(); D[:8, :8] = s_rc @ M_tick
    return S_u @ D

# 1. Cross-check (theta, W) matches all 8 run1848 matrices identically over Z:
C16 = np.zeros((16, 16), dtype=np.int64)
for i in range(16): C16[i, i] = 2
for a, b in [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)] + [(m, m+1) for m in range(8, 16)]:
    C16[a-1, b-1] = C16[b-1, a-1] = -1
thv16 = np.zeros(16, dtype=np.int64); thv16[:8] = th
nl16 = [-(thv16 + sum(Id16[8:8+j+1])) for j in range(8)]
Bs16 = np.vstack([Id16[:8]] + [x[None, :] for x in nl16])
Bt16 = Bs16.T.astype(float); Bti16 = np.linalg.inv(Bt16)
C8w = Id16.copy()
for kk in ln9.OUT_ORDER_8: C8w = (Id16 - np.outer(Id16[kk-1], C16 @ Id16[kk-1])) @ C8w
for j in range(8):
    beta_j = -nl16[j] - thv16
    SBj = Id16 - np.outer(beta_j, C16 @ beta_j)
    Mj_1848 = np.rint(Bti16 @ (SBj @ C8w) @ Bt16).astype(np.int64)
    assert (Mj_1848 == build_T_prime(th, W, j)).all()
say("(1) Exact 16x16 match of build_T_prime(theta, W, j) == run1848 split16(T_j) for all j=0..7.")

# 2. Check T'_j for Frame A (gamma, W) and Frame B (g8(gamma)=-alpha_2, H) + signs:
def analyze_frame(name, r_c, M_t, b_vec):
    Ts = [build_T_prime(r_c, M_t, j) for j in range(8)]
    iso_all = all((M.T @ G16 @ M == G16).all() for M in Ts)
    # Action on E8 roots: T'_j(alpha, 0) == (M_t alpha, <M_t alpha, r_c> e_j)?
    bad_root_act = 0
    gains = []
    for r in R:
        v = np.zeros(16, dtype=np.int64); v[:8] = r
        w = Ts[0] @ v
        g = int(r_c @ C8 @ (M_t @ r))
        gains.append(g)
        if not (w[:8] == (M_t @ r)).all() or int(w[8]) != g or (w[9:] != 0).any():
            bad_root_act += 1
    hist = dict(sorted(collections.Counter(gains).items()))
    # Check T'_i (T'_j)^-1 = S_{(r_c, e_i)} S_{(r_c, e_j)} and A9 on 9 objects (r_c + N_8...):
    TiTj_ok = True
    S_u = []
    for j in range(8):
        u = np.zeros(16, dtype=np.int64); u[:8] = r_c; u[8 + j] = 1
        S_u.append(Id16 - np.outer(u, G16 @ u))
    for i in range(8):
        Tinv_j = np.rint(np.linalg.inv(Ts[i].astype(float))).astype(np.int64)
        for j in range(8):
            if i != j:
                Tinv_i = np.rint(np.linalg.inv(Ts[i].astype(float))).astype(np.int64)
                # wait T_j T_i^-1:
                if not ((Ts[j] @ Tinv_i == S_u[j] @ S_u[i]).all()):
                    TiTj_ok = False
    # Check S8 symmetry of T'_j under link transpositions sigma_ij (swapping L_8 coords):
    s8_eq = True
    for i in range(7):
        P16 = Id16.copy(); P16[[8+i, 8+i+1]] = P16[[8+i+1, 8+i]]
        for j in range(8):
            pj = i+1 if j == i else (i if j == i+1 else j)
            if not (P16 @ Ts[j] @ P16 == Ts[pj]).all():
                s8_eq = False
    # Express g'(alpha) = <alpha, M_t^-1 r_c> in A4 objects and E8 pairs:
    Mt_inv = np.rint(np.linalg.inv(M_t.astype(float))).astype(np.int64)
    gvec = Mt_inv @ r_c  # so g'(alpha) = <alpha, gvec>
    say(f"  [{name}] iso={iso_all}, root_act_bad={bad_root_act}, TiTj^-1=SuSj={TiTj_ok}, S8_symm={s8_eq}, gain_hist={hist}, gvec={gvec.tolist()}, <r_c,b>={int(r_c @ C8 @ b_vec)}, <gvec,b>={int(gvec @ C8 @ b_vec)}")
    return dict(iso=iso_all, bad_root_act=bad_root_act, TiTj_eq_SuSj=TiTj_ok, s8_equiv=s8_eq, gain_hist=hist, gvec=gvec.tolist(), r_c=r_c.tolist(), Ts=Ts)

say("\n(2) Checking T'_j at E16 with closing root gamma':")
fa = analyze_frame("FrameA_gam_W", gamA, W, bA)
fb = analyze_frame("FrameB_g8gam_H", gamB, H, bB)
fa_neg = analyze_frame("FrameA_neg_gam_W", -gamA, W, bA)
fb_neg = analyze_frame("FrameB_neg_g8gam_H", -gamB, H, bB)
# Verify conjugate equality between Frame A and Frame B: diag(g8, I_8) T'_j^A diag(g8^-1, I_8) == T'_j^B:
G16_conj = Id16.copy(); G16_conj[:8, :8] = g8
G16_conji = Id16.copy(); G16_conji[:8, :8] = g8_inv
ab_conj_ok = all((G16_conj @ fa['Ts'][j] @ G16_conji == fb['Ts'][j]).all() for j in range(8))
say(f"  Frame equivalence diag(g8, I_8) T'^A_j diag(g8^-1, I_8) == T'^B_j (j=0..7): {ab_conj_ok}")

# 3. Express g'(alpha) in A4 still objects (M_t^6 r = r) and 8 objects e_0..e_7:
def A4_analysis(name, r_c, M_t, b_vec):
    M6 = np.linalg.matrix_power(M_t, 6)
    M_inv = np.rint(np.linalg.inv(M_t.astype(float))).astype(np.int64)
    gvec = M_inv @ r_c
    still = [i for i in range(240) if (M6 @ R[i] == R[i]).all()]
    assert len(still) == 20
    # Find canonical ordered A4 chain in still:
    # Use deterministic weight on first nonzero simple coords:
    import random; rng = random.Random(1849)
    wv = np.array([rng.randint(1, 10**6) for _ in range(8)], dtype=np.int64)
    pos = [i for i in still if int(R[i] @ wv) > 0]
    pset = set(pos)
    simp = [p for p in pos if not any(IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in pset for q in pos if q != p)]
    ends = [s for s in simp if sum(1 for t in simp if PR[s, t] == -1) == 1]
    ch = [ends[0]]
    while len(ch) < 4:
        ch.append([t for t in simp if PR[ch[-1], t] == -1 and t not in ch][0])
    c5 = [sum((5 - (k + 1)) * R[ch[k]] for k in range(4))]
    for i in range(4): c5.append(c5[-1] - 5 * R[ch[i]])
    c5 = np.array(c5, dtype=np.int64)  # 5 * c_i
    bc = [F(int(x), 5) for x in (c5 @ C8 @ b_vec)]
    if sorted(bc) == [-2, -2, -2, 3, 3]:
        c5 = -c5; bc = [-x for x in bc]
    # Order objects so colour (b=2) are indices 0,1,2 and weak (b=-3) are 3,4:
    col_idx = [i for i in range(5) if bc[i] == 2]
    wk_idx = [i for i in range(5) if bc[i] == -3]
    perm = col_idx + wk_idx
    c5 = c5[perm]; bc = [bc[i] for i in perm]
    # Check decomposition of r_c and gvec onto A4 vs A4^perp (= E8[A4_perp], actually D4/A4! Wait rank 4 orthogonal complement = A4):
    # Projection onto span(A4): sum_i <v, c_i> c_i (Wait <c_i, c_j> = delta_ij - 1/5, sum c_i = 0, so proj(v) = sum_i <v, c_i> c_i!)
    rc_c = [F(int(x), 5) for x in (c5 @ C8 @ r_c)]
    gv_c = [F(int(x), 5) for x in (c5 @ C8 @ gvec)]
    th_c = [F(int(x), 5) for x in (c5 @ C8 @ (th if name.startswith("FrameA") else thB))]
    # Check norm^2 of projection onto A4: sum x_i^2 (since sum x_i = 0):
    n2_rc_A4 = sum(x * x for x in rc_c)
    n2_gv_A4 = sum(x * x for x in gv_c)
    n2_th_A4 = sum(x * x for x in th_c)
    # What is <alpha, c_i> pattern for gvec (root in E8) vs theta vs M_t^-1 theta?
    say(f"  [{name}] b on A4 c1..c5 = {[str(x) for x in bc]}")
    say(f"    <gamma', c_i>   = {[str(x) for x in rc_c]} (norm^2 in A4 = {n2_rc_A4} / 2)")
    say(f"    <M^-1 gamma',c> = {[str(x) for x in gv_c]} (norm^2 in A4 = {n2_gv_A4} / 2)")
    say(f"    <theta, c_i>    = {[str(x) for x in th_c]} (norm^2 in A4 = {n2_th_A4} / 2)")
    return dict(bc=[str(x) for x in bc], rc_on_c=[str(x) for x in rc_c], gv_on_c=[str(x) for x in gv_c], th_on_c=[str(x) for x in th_c],
                n2_rc_A4=str(n2_rc_A4), n2_gv_A4=str(n2_gv_A4), n2_th_A4=str(n2_th_A4))

say("\n(3) Projection of closing root gamma' and gain vector M^-1 gamma' on A4 still objects:")
a4_A = A4_analysis("FrameA", gamA, W, bA)
a4_B = A4_analysis("FrameB", gamB, H, bB)

# 4. phi-equivariance tests on E7_L:
say("\n(4) phi-equivariance on E7_L:")
std_chain = [
    IDX[(-2,-2,-3,-4,-3,-2,-1,0)],
    IDX[(1,0,0,0,0,0,0,0)], IDX[(0,0,1,0,0,0,0,0)], IDX[(0,0,0,1,0,0,0,0)],
    IDX[(0,0,0,0,1,0,0,0)], IDX[(0,0,0,0,0,1,0,0)], IDX[(0,0,0,0,0,0,1,0)]
]
e8_rows = [sum((8 - (k + 1)) * R[std_chain[k]] for k in range(7))]
for i in range(7): e8_rows.append(e8_rows[-1] - 8 * R[std_chain[i]])
E8_obj = np.array(e8_rows, dtype=np.int64)  # each row = 8 * e_i (in simple root coords)
# Note phi(r)[i] = <r, e_i> = (r @ C8 @ E8_obj.T)[i] / 8
E7L = [i for i in range(240) if int(R[i] @ C8 @ th) == 0]
E7L_set = set(E7L)
E7gamA = [i for i in range(240) if int(R[i] @ C8 @ gamA) == 0]
E7gamB = [i for i in range(240) if int(R[i] @ C8 @ gamB) == 0]

# Check A: Does W preserve E7_L or E7(gamA)?
W_pres_E7L = sum(1 for i in E7L if IDX[tuple(int(x) for x in (W @ R[i]))] in E7L_set)
W_pres_E7g = sum(1 for i in E7gamA if IDX[tuple(int(x) for x in (W @ R[i]))] in set(E7gamA))
say(f"  W(E7_L) cap E7_L size = {W_pres_E7L}/126 (intersects D6+A1? W theta = {(W@th).tolist()}); W(E7(gam)) cap E7(gam) = {W_pres_E7g}/126 (W gam = {(W@gamA).tolist()})")

# Check B: What about on the 8 objects stdEightE themselves: how does W act on e_0..e_7?
# Notice e_i in E7_L, so W e_i has <W e_i, theta> = <e_i, W^-1 theta>. Check if W permutes e_i mod theta or not!
We_coeffs = (E8_obj @ W.T @ C8 @ E8_obj.T)  # 64 <W e_i, e_j>
We_on_th = (E8_obj @ W.T @ C8 @ th)  # 8 <W e_i, theta>
say(f"  8 <W e_i, theta> = {We_on_th.tolist()}")
# Check how many e_i stay in E7_L under W:
say(f"  objects e_i orthogonal to W^-1 theta: {sum(1 for x in We_on_th if x == 0)}/8")

# Check C: Test phi-intertwining for T'_j|_{E8} (= M_t on E8) vs T_j(theta) on E7_L AND on full E16:
# On E7_L, does phi(T'_j(alpha)_{E8}) = phi(W alpha) map E7_L into E7_S?
# On E7_L cap W^-1(E7_L) (how many roots? 72!), compare phi(W alpha) against S_8 images of phi(alpha):
L_both = [i for i in E7L if IDX[tuple(int(x) for x in (W @ R[i]))] in E7L_set]
say(f"  E7_L cap W^-1(E7_L) size = {len(L_both)}")
# Check if phi on L_both is carried by ANY sigma in S_8 (checking signed permutations +-S_8 too):
import itertools
phi_L = {i: tuple((R[i] @ C8 @ E8_obj.T).tolist()) for i in E7L}
phi_W_L = {i: tuple(((W @ R[i]) @ C8 @ E8_obj.T).tolist()) for i in L_both}
phi_T_E16 = {} # T'_0(alpha, 0)_{L8} for alpha in E7_L! Wait: T'_0(alpha) has L_8 part <W alpha, gamma'> n_0, NOT phi(alpha)!
# Wait: compare phi(W alpha) vs phi(alpha) for alpha in L_both over all 8! perms (and +/-1):
# Note a signed perm exists iff multiset of values matches for all i in L_both!
mset_mismatch = sum(1 for i in L_both if sorted(phi_W_L[i]) != sorted(phi_L[i]))
mset_abs_mismatch = sum(1 for i in L_both if sorted(abs(x) for x in phi_W_L[i]) != sorted(abs(x) for x in phi_L[i]))
say(f"  On L_both ({len(L_both)} roots): multiset(phi(W alpha)) == multiset(phi(alpha)) fails on {mset_mismatch}/{len(L_both)} roots; abs-multiset fails on {mset_abs_mismatch}/{len(L_both)}!")
# What about Phi: E16 -> E16 (standard Phi from run1849) conjugating T'_j vs T_j?
# Recall T'_j = S_{(gamma', e_j)} o diag(s_{gamma'} M_t, I_8). Note Phi sends E7_L <-> E7_S, theta <-> theta, N8 <-> N8!
# Compute Phi * T'_0 * Phi^-1 in the (E7_L | theta | E7_S | N_8) decomposition basis!
vec16 = lambda a=None, c=None: sp.Matrix([sp.Rational(x) for x in (list(a) if a is not None else [0]*8)] + [sp.Rational(x) for x in (list(c) if c is not None else [0]*8)])
La = [vec16(a=[int(z) for z in R[c_]]) for c_ in std_chain]
Sa = [vec16(c=[(1 if k == i else (-1 if k == i+1 else 0)) for k in range(8)]) for i in range(7)]
thv = vec16(a=[int(z) for z in th]); Nv = vec16(c=[1]*8)
Bm = sp.Matrix.hstack(*(La + [thv] + Sa + [Nv]))
Bp = sp.Matrix.hstack(*(Sa + [thv] + La + [Nv]))
Phi = Bp * Bm.inv()
Bdi = Bm.inv()
def blk_counts(M_sp):
    Mp = Bdi * M_sp * Bm
    names = ['E7_L', 'theta', 'E7_S', 'N8']; rngs = [range(0,7), range(7,8), range(8,15), range(15,16)]
    return {f"{names[a]}<-{names[b]}": sum(1 for i in rngs[a] for j in rngs[b] if Mp[i, j] != 0)
            for a in range(4) for b in range(4) if any(Mp[i, j] != 0 for i in rngs[a] for j in rngs[b])}

T0_th_sp = sp.Matrix(build_T_prime(th, W, 0).tolist())
T0_gam_sp = sp.Matrix(fa['Ts'][0].tolist())
say(f"  Block counts of T_0(theta):         {blk_counts(T0_th_sp)}")
say(f"  Block counts of Phi T_0(theta) Phi: {blk_counts(Phi * T0_th_sp * Phi)}")
say(f"  Block counts of T'_0(gamma):        {blk_counts(T0_gam_sp)}")
say(f"  Block counts of Phi T'_0(gamma)Phi: {blk_counts(Phi * T0_gam_sp * Phi)}")

# 5. Also check c_7 (E7's own Coxeter turn, fixing theta) vs S_8 / phi-equivariance & E8 equivariant map phi_gamma on E7(gamma):
# What IS W|_{E7_L}? Notice W has NO invariant E7_L, whereas E7(gamma') has W(E7(gamma')) != E7(gamma') too.
# Wait: does W map E7_L onto (W theta)^perp? Look: for W^t(alpha_8) vs phi! Wait: is phi_A (on E7_L) equivariant with phi_B (on g8(E7_L) = (g8 theta)^perp)?
# Check g8-equivariance: phi_B(g8 alpha) = <g8 alpha, g8 e_i> = <alpha, e_i> = phi_A(alpha)!
# Check c_7 from run1849 (fixes theta -> preserves E7_L!): does phi(c_7 alpha) permute links? (run1849 found NO, it changes 9 A7s).
# What subgroup of S_8 = Stab(e_0..e_7) lies in W(E7_L)? Check how many of 70 fours / 56 steps T'_j preserves in E16!
E16_e7s_vectors = [vec16(c=[int(z) for z in ([1 if k==i else (-1 if k==j else 0) for k in range(8)])]) for i in range(8) for j in range(8) if i != j]
e7s_kept_by_T0_gam = sum(1 for v in E16_e7s_vectors if all(x == 0 for x in (T0_gam_sp * v)[:8]))
e7s_kept_by_T0_th = sum(1 for v in E16_e7s_vectors if all(x == 0 for x in (T0_th_sp * v)[:8]))
say(f"  56 steps n_i - n_j kept inside L_8 by T_0(theta): {e7s_kept_by_T0_th}/56; by T'_0(gamma): {e7s_kept_by_T0_gam}/56 (Wait: n_i - n_j with i,j != 0 stay fixed! C_8*3+... = 7*6 = 42!)")

# Check D: W-equivariance on E7(gamA) = gamA^perp (126 roots!) using A3's W-stable (5)(3) eight objects e_0..e_7!
# Load A3's e8_objs_times_8 from DataDump/data.json:
A3_objs = np.array(json.load(open(ROOT + "/sims/batch12/DataDump/data.json"))["A3"]["e8_objs_times_8"], dtype=np.int64)
assert (A3_objs @ C8 @ gamA == 0).all()
# Check how W permutes A3_objs:
A3_W_perm = []
for i in range(8):
    wrow = W @ A3_objs[i]
    matches = [j for j in range(8) if (A3_objs[j] == wrow).all()]
    assert len(matches) == 1
    A3_W_perm.append(matches[0])
# phi_gamma(alpha)_i = <alpha, A3_e_i> = (alpha @ C8 @ A3_objs.T) / 8:
phi_gam_all_ok = (W_pres_E7g == 126)
phi_gam_eq_ok = True
for i in E7gamA:
    wi = IDX[tuple(int(x) for x in (W @ R[i]))]
    v = (R[i] @ C8 @ A3_objs.T).tolist()
    wv = (R[wi] @ C8 @ A3_objs.T).tolist()
    # Notice <W alpha, e_{sigma(j)}> = <W alpha, W e_j> = <alpha, e_j>!! So wv[sigma(j)] == v[j] for all j!
    if any(wv[A3_W_perm[j]] != v[j] for j in range(8)):
        phi_gam_eq_ok = False
# And for alpha in E7(gamA), T'_j(alpha, 0) = (W alpha, <W alpha, gamA> n_j) = (W alpha, 0):
E7gamA_gain_zero = all(int(gamA @ C8 @ (W @ R[i])) == 0 for i in E7gamA)
say(f"  [E7(gamma) with A3's W-stable objects] W perm = {A3_W_perm}, W(E7(gam))=E7(gam)? {phi_gam_all_ok}, phi_gam(W alpha) == perm(phi_gam(alpha)) on all 126? {phi_gam_eq_ok}, T'_j link gain on E7(gam)==0? {E7gamA_gain_zero}")

RES = dict(
    match_run1848_all8=True,
    ab_conjugate_exact=bool(ab_conj_ok),
    FrameA=dict(iso=fa['iso'], bad_root_act=fa['bad_root_act'], TiTj_eq_SuSj=fa['TiTj_eq_SuSj'], s8_equiv=fa['s8_equiv'], gain_hist=fa['gain_hist'], gvec=fa['gvec'], a4=a4_A),
    FrameB=dict(iso=fb['iso'], bad_root_act=fb['bad_root_act'], TiTj_eq_SuSj=fb['TiTj_eq_SuSj'], s8_equiv=fb['s8_equiv'], gain_hist=fb['gain_hist'], gvec=fb['gvec'], a4=a4_B),
    W_pres_E7L=W_pres_E7L,
    W_pres_E7gamA=W_pres_E7g,
    L_both_size=len(L_both),
    phi_W_mset_mismatch=mset_mismatch,
    phi_W_absmset_mismatch=mset_abs_mismatch,
    A3_W_perm=A3_W_perm,
    phi_gam_equivariant_126=phi_gam_eq_ok,
    E7gamA_gain_zero=E7gamA_gain_zero,
    blocks_T0_th=blk_counts(T0_th_sp),
    blocks_Phi_T0_th_Phi=blk_counts(Phi * T0_th_sp * Phi),
    blocks_T0_gam=blk_counts(T0_gam_sp),
    blocks_Phi_T0_gam_Phi=blk_counts(Phi * T0_gam_sp * Phi),
    steps56_kept_in_L8_by_T0_th=e7s_kept_by_T0_th,
    steps56_kept_in_L8_by_T0_gam=e7s_kept_by_T0_gam,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B6.")
