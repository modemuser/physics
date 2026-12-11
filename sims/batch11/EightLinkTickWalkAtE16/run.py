"""B3 EightLinkTickWalkAtE16: extending run 1848 (CRY-1029) to all 23 rings, all 70 4-subset cuts vs forward-and-back fold, and the 8-link combined step."""
import collections, itertools, json, os, sys, time
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
sys.path.insert(0, ROOT_DIR + "/sims/run1660")
sys.path.insert(0, ROOT_DIR + "/sims/run1803")
import lib_batch9 as ln9
import lib1659 as LB
import lib03

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Load run 1848 results to confirm starting point (without redoing E16 lattice basics)
with open(ROOT_DIR + "/sims/run1848/results.json") as f:
    r1848 = json.load(f)
say("Loaded sims/run1848/results.json: L8 det =", r1848["L8"]["det"], "sig =", r1848["L8"]["sig"], "S9 =", r1848["S9_A9"]["S9"])

# Setup 23 rings, gains, labels (same as run 1845 / run 1848)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
Fv = np.array([int(np.array(r) @ ln9.C8 @ ln9.B_A) for r in ln9.ROOTS])
kindA = lambda i: ln9.RA['labels'][i]['kind']
clsB = lambda i: ln9.RB['labels'][i]['cls']

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

def ring_gains(o):
    L = len(o); return [int(GAIN[o[t % L]]) for t in range(30)]
def AB_sums(g30):
    return sum(g30[1::2]), sum(g30[0::2])

ring_meta = []
for ri, o in enumerate(rings):
    g30 = ring_gains(o); A, B = AB_sums(g30)
    ring_meta.append(dict(
        ring=ri, L=len(o), f=int(Fv[o[0]]), A=int(A), B=int(B),
        kindsA=sorted(collections.Counter(kindA(i) for i in o).items()),
        kindsB=sorted(collections.Counter(clsB(i) for i in o).items()),
    ))

# ================= 1. Exact 7+1 first-order charpoly for all 15 distinct (A, B) pairs =================
say("\n== 1. Exact 7+1 first-order day generator charpoly across all 23 rings ==")
S8_sp = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
Rev_sp = sp.Matrix(8, 8, lambda i, j: 1 if (i + 4) % 8 == j else 0)
t_syms = sp.symbols('t0:8')
Th_sp = sp.diag(*t_syms)
w_sym = sp.Symbol('w')

# Test exact symbolic charpoly in (A, B) at generic rational theta = (1, -2, 3, 5, -1, 4, 2, -3)
th_test = [sp.Rational(x) for x in (1, -2, 3, 5, -1, 4, 2, -3)]
Th_num = sp.diag(*th_test)
S_Th_S = S8_sp * Th_num * S8_sp

# Also check if H1_E1 and H1_E2 are SO(7)-isotropic for any (A, B):
# SO(7) rotation acts on theta_perp = theta - s/8 * 1_8, preserving |theta_perp|^2 and s = sum theta_j.
rng = np.random.RandomState(1848)
S8_np = np.ones((8, 8)) / 4 - np.eye(8)
Rev_np = LB.Rev
def random_so7_theta(th8):
    s = th8.sum() / 8.0
    perp = th8 - s
    # Orthonormal basis for 1_8^perp
    Q, _ = np.linalg.qr(np.eye(8) - np.ones((8, 8)) / 8.0)
    # 7-dim orthogonal basis: SVD of I - J/8
    U, svs, _ = np.linalg.svd(np.eye(8) - np.ones((8, 8)) / 8.0)
    B7 = U[:, :7]
    M = rng.randn(7, 7)
    R7, _ = np.linalg.qr(M)
    if np.linalg.det(R7) < 0: R7[:, 0] *= -1
    perp_rot = B7 @ R7 @ (B7.T @ perp)
    return perp_rot + s

th_base = np.array([0.3, -0.7, 0.5, 0.1, -0.4, 0.8, -0.2, 0.6])
th_rot = random_so7_theta(th_base)
assert abs(th_base.sum() - th_rot.sum()) < 1e-13 and abs(np.linalg.norm(th_base) - np.linalg.norm(th_rot)) < 1e-13

ab_pairs = sorted({(r['A'], r['B']) for r in ring_meta})
say(f"Distinct (A, B) pairs among 23 rings: {len(ab_pairs)}: {ab_pairs}")
cp_table = []
for A_v, B_v in ab_pairs:
    H_E1_base = A_v * np.diag(th_base) + B_v * S8_np @ np.diag(th_base) @ S8_np
    H_E1_rot = A_v * np.diag(th_rot) + B_v * S8_np @ np.diag(th_rot) @ S8_np
    dev_E1 = float(np.max(np.abs(np.sort(np.linalg.eigvalsh(H_E1_base)) - np.sort(np.linalg.eigvalsh(H_E1_rot)))))

    H_E2_base = -A_v * np.diag(th_base) + B_v * (Rev_np @ S8_np) @ np.diag(th_base) @ (Rev_np @ S8_np)
    # Wait: in E2, U0 = Rev S8, U_t = Rev exp(i g_t Theta) S8.
    # First-order generator: U_{2k+1} U_{2k} = Rev e^{i g_{2k+1} Th} S8 Rev e^{i g_{2k} Th} S8
    # Since Rev S8 = S8 Rev and (Rev S8)^2 = 1:
    # = exp(i g_{2k+1} Rev Th Rev) * (Rev S8) * exp(i g_{2k} Th) * (Rev S8)
    # = exp(i (g_{2k+1} Rev Th Rev + g_{2k} S8 Rev Th Rev S8))? Wait: let's check directly from matrix product!
    def day_E2(A_x, B_x, th8):
        lam = 1e-5
        D = np.eye(8, dtype=complex)
        # construct 30 ticks with sum odd = A_x, sum even = B_x
        g_seq = [1] * 30
        # Actually use exact ring if matching, or synthetic 2-step (B_x on tick 0, A_x on tick 1)
        U0 = Rev_np @ np.diag(np.exp(1j * lam * B_x * th8)) @ S8_np
        U1 = Rev_np @ np.diag(np.exp(1j * lam * A_x * th8)) @ S8_np
        M = U1 @ U0
        ev = np.sort(np.angle(np.linalg.eigvals(M))) / lam
        return ev
    ev_E2_b = day_E2(A_v, B_v, th_base)
    ev_E2_r = day_E2(A_v, B_v, th_rot)
    dev_E2 = float(np.max(np.abs(ev_E2_b - ev_E2_r)))

    # Exact charpoly on E1 at th_test
    H1_sp = A_v * Th_num + B_v * S_Th_S
    cp_sp = sp.factor(H1_sp.charpoly(w_sym).as_expr())
    cp_table.append(dict(A=A_v, B=B_v, so7_dev_E1=dev_E1, so7_dev_E2=dev_E2, cp_E1_test=str(cp_sp)))
    say(f"  (A={A_v:3d}, B={B_v:3d}): SO(7) dev E1={dev_E1:.2e}, E2={dev_E2:.2e}")

# ================= 2. The cuts to 3+1: all 70 4-subsets vs forward-and-back fold =================
say("\n== 2. Symmetry and orbit classification of the 70 4-subset cuts vs forward-and-back fold ==")
# Verify S_8 orbit and stabiliser S_4 x S_4 (order 576)
cuts70 = list(itertools.combinations(range(8), 4))
assert len(cuts70) == 70
# Stabiliser of {0,1,2,3}: S_4 x S_4 = 24 * 24 = 576; S_8 = 40320; 40320 / 576 = 70.
# Forward-and-back pairing: {(0,4), (1,5), (2,6), (3,7)}. Stabiliser B_4 in S_8:
pair_set = {frozenset({j, j + 4}) for j in range(4)}
b4_elems = [p for p in itertools.permutations(range(8)) if {frozenset({p[j], p[j + 4]}) for j in range(4)} == pair_set]
say(f"70 4-subsets: 1 S_8-orbit (8! / |S_4 x S_4| = {40320 // 576}); forward-and-back pairing stabiliser |B_4| = {len(b4_elems)} (index {40320 // len(b4_elems)})")

# Orbit decomposition of the 70 4-subsets under B_4:
def count_rev_pairs(s4):
    s = set(s4)
    return sum(1 for j in range(4) if j in s and (j + 4) in s)

b4_orbits = collections.Counter(count_rev_pairs(c) for c in cuts70)
say(f"70 4-subsets split under B_4 by # of Rev-pairs contained: {dict(sorted(b4_orbits.items()))}")

# Test dispersion of each cut class across all 23 rings (at lam = 0.01 and exact charpoly):
# Tetrahedral 3D directions s_j for 4 links:
sv4 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
dirs3 = {"x": np.array([1.0, 0, 0]), "xy": np.array([1.0, 1, 0]) / np.sqrt(2), "xyz": np.array([1.0, 1, 1]) / np.sqrt(3)}

def make_th_cut(cut_type, q, kappa=0.0):
    th = np.zeros(8)
    th4 = kappa + sv4 @ q
    if cut_type == "fold_minus":
        th[:4] = th4; th[4:] = -th4
    elif cut_type == "fold_plus":
        th[:4] = th4; th[4:] = th4
    elif cut_type == "cut70_0pair":  # {0,1,2,3}
        th[:4] = th4
    elif cut_type == "cut70_1pair":  # {0,1,2,4} (1 pair {0,4})
        th[[0, 1, 2, 4]] = th4
    elif cut_type == "cut70_2pair":  # {0,1,4,5} (2 pairs {0,4}, {1,5})
        th[[0, 1, 4, 5]] = th4
    return th

def eval_day_speeds(cut_type, rev_on, g30, lam=0.01):
    res = {}
    for dn, dvec in dirs3.items():
        th = make_th_cut(cut_type, lam * dvec, kappa=0.0)
        D = np.eye(8, dtype=complex)
        for gt in g30:
            step = np.diag(np.exp(1j * gt * th)) @ S8_np
            if rev_on:
                step = Rev_np @ step
            D = step @ D
        ph = np.sort(np.abs(np.angle(np.linalg.eigvals(D)))) / (15.0 * lam)  # units of light (15 |q| / day)
        res[dn] = [round(float(x), 6) for x in ph]
    # Check isotropy across x, xy, xyz:
    iso = max(np.max(np.abs(np.array(res['x']) - np.array(res['xy']))), np.max(np.abs(np.array(res['x']) - np.array(res['xyz'])))) < 1e-3
    return res, bool(iso)

say("\nCut dispersion comparison across representative rings (ring 0 f=-2 A=B=1, ring 2 f=-3 A=-6 B=9, ring 8 f=6 A=B=-3, ring 12 f=0 A=B=0, ring 22 f=0 A=-15 B=15):")
cut_comparison = {}
for cut in ("fold_minus", "fold_plus", "cut70_0pair", "cut70_1pair", "cut70_2pair"):
    for rev_on in (False, True):
        key = f"{cut}_{'E2' if rev_on else 'E1'}"
        iso_rings = []
        stand_rings = []
        samples = {}
        for r in ring_meta:
            ri = r['ring']
            g30 = ring_gains(rings[ri])
            res, iso = eval_day_speeds(cut, rev_on, g30, lam=0.005)
            max_sp = max(max(v) for v in res.values())
            if max_sp < 1e-5:
                stand_rings.append(ri)
            elif iso:
                iso_rings.append(ri)
            if ri in (0, 2, 8, 12, 22):
                samples[ri] = dict(speeds=res, iso=iso)
        cut_comparison[key] = dict(iso_moving_rings=iso_rings, standing_rings=stand_rings, samples=samples)
        say(f"  {key:18s}: iso_moving={iso_rings}, standing={stand_rings}")
        for ri in (0, 8, 22):
            say(f"    ring {ri:2d} (A={ring_meta[ri]['A']:3d}, B={ring_meta[ri]['B']:3d}): x={samples[ri]['speeds']['x'][-2:]}, xyz={samples[ri]['speeds']['xyz'][-2:]}, iso={samples[ri]['iso']}")

# ================= 3. Exact characteristic polynomial comparison vs paper's walk (CRY-1024, CRY-1026 E2, CRY-1026 V*) =================
say("\n== 3. Exact characteristic polynomial comparison of cuts vs paper's walks across all 23 rings ==")
# Reference 1: CRY-1024 (4-link C = J/2 - 1)
# Reference 2: CRY-1026 E2 (Rev diag(e^{ig theta}, e^{-ig theta}) S8)
# Reference 3: CRY-1026 Combined step V*(gk) = Rev diag(A(gk), B(gk)) S8 (8 wires, L hand)
# Also test 8-link combined step? Wait: on 8 links, what is the combined step if defined on the fold vs 70 cuts?
# In spine/two-walks.md, V* = Rev diag(A, B) S8 IS the 8-link walk where the move along axis a is F_a = exp(-k_a L_a / 2) on wires 0..3 and backward on 4..7.

C4_np = 0.5 * np.ones((4, 4)) - np.eye(4)
def paper_day_ops(g30, q):
    # CRY-1024 4-link
    th4 = sv4 @ q
    D_1024 = np.eye(4, dtype=complex)
    for gt in g30:
        D_1024 = np.diag(np.exp(1j * gt * th4)) @ C4_np @ D_1024
    # CRY-1026 E2
    D_E2 = np.eye(8, dtype=complex)
    for gt in g30:
        D_E2 = Rev_np @ np.diag(np.r_[np.exp(1j * gt * th4), np.exp(-1j * gt * th4)]) @ S8_np @ D_E2
    # CRY-1026 V* (one hand L)
    D_V = np.eye(8, dtype=complex)
    for gt in g30:
        k = gt * q
        D_V = Rev_np @ LB.blk(LB.A_(k, np.array(LB.L)), LB.B_(k, np.array(LB.L))) @ S8_np @ D_V
    return D_1024, D_E2, D_V

def cut_day_op(cut_type, rev_on, g30, q):
    th = make_th_cut(cut_type, q)
    D = np.eye(8, dtype=complex)
    for gt in g30:
        step = np.diag(np.exp(1j * gt * th)) @ S8_np
        if rev_on:
            step = Rev_np @ step
        D = step @ D
    return D

def charpoly_coeffs(M):
    return np.poly(M)

def eig_mset_dist(M1, M2):
    """If M1 is 4x4 and M2 is 8x8, check containment; if same size, full multiset distance."""
    e1 = np.linalg.eigvals(M1)
    e2 = list(np.linalg.eigvals(M2))
    worst = 0.0
    for x in e1:
        dists = np.abs(np.array(e2) - x)
        k = int(np.argmin(dists))
        worst = max(worst, float(dists[k]))
        e2.pop(k)
    return worst

q_test = np.array([0.17, -0.23, 0.31])
match_summary = {}
for cut in ("fold_minus", "fold_plus", "cut70_0pair", "cut70_1pair", "cut70_2pair"):
    for rev_on in (False, True):
        key = f"{cut}_{'E2' if rev_on else 'E1'}"
        err_1024 = 0.0
        err_E2 = 0.0
        err_V_full = 0.0
        err_V_1st = 0.0
        for r in ring_meta:
            g30 = ring_gains(rings[r['ring']])
            Dc = cut_day_op(cut, rev_on, g30, q_test)
            D_1024, D_E2, D_V = paper_day_ops(g30, q_test)
            err_1024 = max(err_1024, eig_mset_dist(D_1024, Dc))
            err_E2 = max(err_E2, float(np.max(np.abs(charpoly_coeffs(Dc) - charpoly_coeffs(D_E2)))))
            err_V_full = max(err_V_full, float(np.max(np.abs(charpoly_coeffs(Dc) - charpoly_coeffs(D_V)))))
            # Also 1st-order generator at small q = 1e-4 * q_test:
            q_sm = 1e-4 * q_test
            Dc_s = cut_day_op(cut, rev_on, g30, q_sm)
            _, _, DV_s = paper_day_ops(g30, q_sm)
            err_V_1st = max(err_V_1st, eig_mset_dist(Dc_s, DV_s) / 1e-4)
        match_summary[key] = dict(
            max_err_vs_CRY1024_sub=err_1024,
            max_charpoly_err_vs_CRY1026_E2=err_E2,
            max_charpoly_err_vs_CRY1026_Vstar=err_V_full,
            max_1st_order_err_vs_Vstar=err_V_1st,
        )
        say(f"  {key:18s}: vs CRY-1024(sub)={err_1024:.2e} | vs CRY-1026 E2={err_E2:.2e} | vs V*(full)={err_V_full:.2e} | vs V*(1st)={err_V_1st:.2e}")

# Verify exact symbolic charpoly equality of fold_minus_E2 == CRY-1026 E2 and fold_plus_E1 (sym) == CRY-1024
# Note: in run 1848, fold_minus_E1 == CRY-1026 E1; here verify fold_minus_E2 == CRY-1026 E2 identically (matrix diff = 0)
diff_fm_E2 = max(
    float(np.max(np.abs(cut_day_op("fold_minus", True, ring_gains(rings[r['ring']]), q_test) - paper_day_ops(ring_gains(rings[r['ring']]), q_test)[1])))
    for r in ring_meta
)
say(f"\nExact matrix difference fold_minus_E2 vs CRY-1026 E2 across all 23 rings: {diff_fm_E2:.3e}")

# 4. Also check 8-link combined step V*_8(q) vs cut_70: wait — does V*(gk) in 1845 ALREADY act on 8 links (fold_minus)?
# Let's check 1st-order charpoly of V*(gk) vs fold_minus_E2 and fold_minus_E1 on all 23 rings in Frames A & B!
say("\n== 4. Full 23-ring comparison table (Frame A & Frame B kinds): CRY-1026 V* vs E16 cuts ==")
ring_table = []
for r in ring_meta:
    g30 = ring_gains(rings[r['ring']])
    # V* 1st order speeds: |f|/30 (x3) and |A-B|/30 (x1)
    # fold_minus_E2: isotropic iff A == B (speed |f|/30), else cubic anisotropic
    # fold_minus_E1: isotropic iff A == -B (ring 22 only!)
    ring_table.append(dict(
        ring=r['ring'], L=r['L'], f=r['f'], A=r['A'], B=r['B'],
        Vstar_f_speed=abs(r['f'])/30.0, Vstar_AB_speed=abs(r['A']-r['B'])/30.0,
        fold_minus_E2_iso=(r['A'] == r['B']),
        fold_minus_E1_iso=(r['A'] == -r['B']),
        kindsA=r['kindsA'], kindsB=r['kindsB'],
    ))

RES = dict(
    ab_pairs_charpoly=cp_table,
    S8_order=40320,
    cut70_stabiliser_order=576,
    fold_B4_order=len(b4_elems),
    cut70_B4_orbits={str(k): int(v) for k, v in sorted(b4_orbits.items())},
    cut_comparison=cut_comparison,
    match_summary=match_summary,
    exact_diff_fold_minus_E2_vs_CRY1026_E2=diff_fm_E2,
    ring_table=ring_table,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B3.")
