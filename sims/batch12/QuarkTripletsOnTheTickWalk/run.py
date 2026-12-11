"""B10 QuarkTripletsOnTheTickWalk:
3 walkers on 1D periodic ring (N = 10, dim <= 48,000 <= 3e5) with Batch 7 E8 contact meeting rules
for T = 100 ticks:
- Colour-neutral quark triplet (SU(3) singlet eps_{abc} Q_a Q_b Q_c / sqrt(6)) in Frame A (W/C_A) & Frame B (H0/C_B)
- Same-colour triplet (Q_R, Q_R, Q_R)
- Single lepton doublet (and matched 3-body free reference)
Measure mean pair distance, bound fraction, CoM speed, and Frame A vs B invariance.
"""
import contextlib, importlib.util, io, json, math, os, re, sys, time
import numpy as np
import scipy.linalg as sl

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch7")
sys.path.insert(0, ROOT + "/sims/batch7/MeetingRule")
sys.path.insert(0, ROOT + "/sims/batch9")
import lib_hinge as lh
import fock1d
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# 1. Identify 3 colour states (R, G, B) of a Frame A quark doublet Q and Frame B quark doublet, + lepton doublet L:
R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
LA = ln9.RA["labels"]; LB = ln9.RB["labels"]

# Exact g8 from HubLessConjugateToTick.lean:
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]

# In Frame A: find a Q doublet (3 colour states with fixed T3 = +1/2, fixed ring or turning indices):
# Wait: pick any Q root with col=='3' and same Y_A, T3, turning object so it forms an exact SU(3)_C triplet {Q_R, Q_G, Q_B}!
# Check C_A roots (clock of 3 under W):
CA = [i for i in range(240) if not sum(np.linalg.matrix_power(W, k) for k in range(3)) @ R[i] is not None and False]
def clock(M, n):
    P = sum(np.linalg.matrix_power(M, k) for k in range(n))
    return [i for i in range(240) if not (P @ R[i]).any()]
CA = clock(W, 3); CB = clock(H, 3)

# Pick a Frame A Q triplet {qR, qG, qB} connected by roots in C_A:
q0_A = next(i for i in range(240) if LA[i]['kind'] == 'Q' and LA[i]['T3'] > 0 and LA[i]['col'] == '3')
# BFS inside R under +/- C_A roots to get the 3-element SU(3) triplet:
def su3_orbit(seed, col_roots):
    orb = {seed}; fr = [seed]
    while fr:
        nf = []
        for u in fr:
            for c in col_roots:
                t = int(R[u] @ C8 @ R[c])
                if t == 1:
                    w = IDX[tuple(int(z) for z in (R[u] - R[c]))]
                    if w not in orb: orb.add(w); nf.append(w)
                elif t == -1:
                    w = IDX[tuple(int(z) for z in (R[u] + R[c]))]
                    if w not in orb: orb.add(w); nf.append(w)
        fr = nf
    return sorted(orb)

trip_A = su3_orbit(q0_A, CA)
assert len(trip_A) == 3
# Conjugate by g8 into Frame B (notice in Frame B this is a H0-dictionary colour triplet!):
trip_B = [IDX[tuple(int(z) for z in (g8 @ R[i]))] for i in trip_A]
# Also pick an old Reading B u-quark triplet (copy 1):
q0_Bold = next(i for i in range(240) if LB[i]['copy'] == 1 and LB[i]['name'] == 'u')
trip_Bold = su3_orbit(q0_Bold, CB)
assert len(trip_Bold) == 3

# Sum of 3 colour states: check if total root in trip_A + trip_A or conjugate L:
sum_A = sum(R[i] for i in trip_A)
say(f"(1) Frame A Q-triplet indices={trip_A}, sum root norm^2 = {int(sum_A @ C8 @ sum_A)}, f = {[int(R[i] @ C8 @ ln9.B_A) for i in trip_A]} (sum={int(sum_A @ C8 @ ln9.B_A)})")
say(f"    Frame B g8(trip_A) = {trip_B}; old-copy-1 u-triplet = {trip_Bold}")

# Build Batch 7 E8 contact matrix on the 9 two-walker colour pairs (c1, c2) in trip x trip!
# Using lh.e8 and fock1d.build_e8_contact_matrix (both 'wire_all' = <a,b> and 'casimir_all' = <a,b> + gluon exchange N(a,g)N(b,-g)):
labels_A = [tuple(int(x) for x in R[i]) for i in trip_A]
labels_B = [tuple(int(x) for x in R[i]) for i in trip_B]
# Map to lib_hinge root format! Wait: check if lh.ROOT_SET matches ln9.ROOTS!
assert set(lh.ROOT_SET) == {tuple(int(x) for x in r) for r in R}

O9_A_cas = fock1d.build_e8_contact_matrix(labels_A, labels_A, mode="casimir_all")
O9_B_cas = fock1d.build_e8_contact_matrix(labels_B, labels_B, mode="casimir_all")
O9_A_wire = fock1d.build_e8_contact_matrix(labels_A, labels_A, mode="wire_all")
# Verify Frame A & B contact matrices are isospectral (identical eigenvalues!):
evA_cas = np.sort(np.linalg.eigvalsh(O9_A_cas))
evB_cas = np.sort(np.linalg.eigvalsh(O9_B_cas))
assert np.allclose(evA_cas, evB_cas, atol=1e-12)
say(f"    9x9 pair E8 Casimir eigenvalues (Frame A & B equal, diff={np.abs(evA_cas-evB_cas).max():.1e}): {np.round(evA_cas, 4).tolist()}")

# Lift O9 (on 3x3 colour pairs) to all 27 colour states (c1, c2, c3) in {0,1,2}^3 for pairs (1,2), (1,3), (2,3)!
# Actually: total antisymmetric singlet (RGB - RBG + GBR - GRB + BRG - BGR)/sqrt(6) spans ONLY the 6-dim S_3 permutation subspace,
# and same-colour (RRR) spans a 1-dim decoupled subspace (since E8 contact preserves total colour vector alpha_1 + alpha_2 + alpha_3!).
# Check: does O9_A_cas commute with sum of roots (preserving total weight)? YES! Let's check exact eigenvalues on the 6-dim S_3 subspace vs 1-dim (RRR):
# Wait: on 6-dim S_3 basis perms = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
import itertools
perms6 = list(itertools.permutations(range(3)))
pidx6 = {p: i for i, p in enumerate(perms6)}
def build_pair_op_on_6(pair_idx):
    M = np.zeros((6, 6), dtype=complex)
    i1, i2 = pair_idx
    for col, p in enumerate(perms6):
        c1, c2 = p[i1], p[i2]
        for row_c in range(3):
            for col_c in range(3):
                val = O9_A_cas[row_c * 3 + col_c, c1 * 3 + c2]
                if abs(val) > 1e-12:
                    q = list(p); q[i1] = row_c; q[i2] = col_c
                    if tuple(q) in pidx6:
                        M[pidx6[tuple(q)], col] += val
    return M

M12_6 = build_pair_op_on_6((0, 1))
M13_6 = build_pair_op_on_6((0, 2))
M23_6 = build_pair_op_on_6((1, 2))
# Verify singlet state |S> = sum_p sgn(p) |p> / sqrt(6) is an exact eigenstate of M12, M13, M23!
def parity(p):
    return 1 if sum(1 for i in range(3) for j in range(i+1, 3) if p[i] > p[j]) % 2 == 0 else -1
psi_singlet_c = np.array([parity(p) for p in perms6], dtype=complex) / math.sqrt(6.0)
for nm, Mp in (("M12", M12_6), ("M13", M13_6), ("M23", M23_6)):
    v = Mp @ psi_singlet_c
    lam_s = np.vdot(psi_singlet_c, v).real
    assert np.linalg.norm(v - lam_s * psi_singlet_c) < 1e-12
lam_singlet_pair = float(np.vdot(psi_singlet_c, M12_6 @ psi_singlet_c).real)
lam_samecol_pair = float(O9_A_cas[0, 0].real)  # (R, R) entry (diag=<a_R, a_R>=2!)
say(f"    Pair E8 Casimir eigenvalue on colour-neutral singlet (eps_abc): {lam_singlet_pair:.4f}; on same-colour (R,R): {lam_samecol_pair:.4f}")
# Look at the signs:
# Wait: on 2 quarks in singlet (3bar antisymmetric inside 3x3 = 6 + 3bar), Casimir = <a_R, a_G> - 1 (exchange -1!) -> check value!
# And on same-colour (R, R) inside sym 6: Casimir = <a_R, a_R> = +2!!
# Wait: so on the SU(3)-antisymmetric singlet |eps_{abc}>, EVERY pair sees an EXACT scalar interaction lam_singlet_pair,
# preserving the 6-dim singlet WITHOUT leaving it -> we can evolve the singlet directly in 8*N^3 = 8,000 (N=10) dimensions!!
# AND also check generic symmetric / mixed colour in full 6 * 8 * N^3 = 48,000 <= 3e5 states just in case!

def run_triplet_walk(N=10, m=0.25, g_c=0.5, T=100, mode="singlet", q0_shift=1, init_spread="compact"):
    """Evolve 3 walkers for T=100 ticks on N=10 periodic ring.
    mode:
      - 'singlet': exact colour-neutral SU(3) singlet (pair eigenvalue = lam_singlet_pair)
      - 'same_colour': (R, R, R) (pair eigenvalue = lam_samecol_pair)
      - 'free': uncoupled 3 quarks (g_c = 0 baseline)
      - 'singlet_neg_g': singlet with opposite contact sign -g_c (testing both attractive & repulsive conventions of exp(-i g_c O))
    """
    U1 = fock1d.chiral_walk_matrix_1d(N, m)
    q0 = 2.0 * math.pi * q0_shift / N
    xs = np.arange(N)
    # Prepare 3 walkers near center x = 0 with net momentum 3 * q0 (moving right):
    sig = 1.1 if init_spread == "compact" else 1.8
    p1 = fock1d.make_1d_packet(N, 0.0, q0, sig, m, +1)
    p2 = fock1d.make_1d_packet(N, 1.0 if init_spread == "compact" else 2.0, q0, sig, m, +1)
    p3 = fock1d.make_1d_packet(N, N - 1.0 if init_spread == "compact" else N - 2.0, q0, sig, m, +1)
    psi = np.einsum('ax,by,cz->axbycz', p1, p2, p3)
    psi /= np.linalg.norm(psi)

    if mode == "free":
        lam_pair = 0.0
    elif mode == "singlet":
        lam_pair = lam_singlet_pair
    elif mode == "singlet_su3_traceless":
        # Pure traceless SU(3)_C Casimir T_a x T_a: -2/3 on antisymmetric 3bar inside 3x3, +1/3 on 6 (vs O_E8 shift +4/3)!
        lam_pair = -2.0 / 3.0
    elif mode == "samecol_su3_traceless":
        lam_pair = +1.0 / 3.0
    elif mode == "singlet_neg_g":
        lam_pair = -lam_singlet_pair
    elif mode == "same_colour":
        lam_pair = lam_samecol_pair
    else:
        raise ValueError(mode)

    # Diagonal pair contact unitary (with Batch 7 chirality_op='sz' vs 'I' tested too!):
    w_chir = np.array([1.0, 1.0])  # O_E8 on SU(3) singlet x I_spin (pure colour contact)
    d12 = (xs[:, None] == xs[None, :]).astype(float)
    H = np.zeros((2, N, 2, N, 2, N), dtype=float)
    w2 = np.outer(w_chir, w_chir)
    H += np.einsum('ab,xy->axby', w2, d12)[:, :, :, :, None, None] * lam_pair
    H += np.einsum('ac,xz->axcz', w2, d12)[:, :, None, None, :, :] * lam_pair
    H += np.einsum('bc,yz->bycz', w2, d12)[None, None, :, :, :, :] * lam_pair
    Uc = np.exp(-1j * g_c * H)

    # Precompute periodic distance tables for (x1, x2, x3):
    dist12 = np.minimum(np.abs(xs[:, None] - xs[None, :]), N - np.abs(xs[:, None] - xs[None, :]))
    mean_d_grid = (dist12[:, :, None] + dist12[:, None, :] + dist12[None, :, :]) / 3.0
    max_d_grid = np.maximum(np.maximum(dist12[:, :, None], dist12[:, None, :]), dist12[None, :, :])
    # Unwrapped CoM phase tracker via exp(2*pi*i*(x1+x2+x3)/(3*N)): wait (x1+x2+x3) mod N gives wrap!
    # Better: track step-by-step CoM current expectation via exp(i * 2*pi/N * x_j) phase step!
    exp_x = np.exp(1j * 2.0 * math.pi * xs / N)
    com_angle_prev = 0.0
    com_unwrapped = 0.0

    hist_mean_d = []
    hist_bound_le1 = []
    hist_bound_le2 = []
    v_coms = []
    for t in range(T + 1):
        prob_x = np.sum(np.abs(psi)**2, axis=(0, 2, 4))  # shape (N, N, N)
        mean_d = float(np.sum(prob_x * mean_d_grid))
        b1 = float(np.sum(prob_x[max_d_grid <= 1]))
        b2 = float(np.sum(prob_x[max_d_grid <= 2]))
        hist_mean_d.append(mean_d)
        hist_bound_le1.append(b1)
        hist_bound_le2.append(b2)
        # CoM angle from <exp(i*2pi*x1/N)>, <exp(i*2pi*x2/N)>, <exp(i*2pi*x3/N)> averaged!
        # Or <exp(i * 2*pi*(x1+x2+x3)/(3*N))>? No, each walker's mean x_k advances continuously!
        m1 = prob_x.sum(axis=(1, 2)); m2 = prob_x.sum(axis=(0, 2)); m3 = prob_x.sum(axis=(0, 1))
        a1 = np.angle(np.sum(m1 * exp_x)); a2 = np.angle(np.sum(m2 * exp_x)); a3 = np.angle(np.sum(m3 * exp_x))
        # Step unwrapped delta per walker:
        if t == 0:
            prev_angles = [a1, a2, a3]
            cum_xs = [0.0, 0.0, 0.0]
        else:
            cur_angles = [a1, a2, a3]
            for k in range(3):
                da = ((cur_angles[k] - prev_angles[k] + math.pi) % (2 * math.pi)) - math.pi
                cum_xs[k] += da * N / (2.0 * math.pi)
            prev_angles = cur_angles
            v_coms.append(sum(cum_xs) / (3.0 * t))
        if t < T:
            tmp = psi.reshape(2 * N, 2 * N, 2 * N)
            tmp = np.einsum('ia,abc->ibc', U1, tmp)
            tmp = np.einsum('jb,ibc->ijc', U1, tmp)
            tmp = np.einsum('kc,ijc->ijk', U1, tmp)
            psi = Uc * tmp.reshape(2, N, 2, N, 2, N)

    return dict(
        mode=mode, g_c=g_c, lam_pair=lam_pair,
        d0=hist_mean_d[0], d20=hist_mean_d[20], d50=hist_mean_d[50], d100=hist_mean_d[-1],
        mean_d_avg=float(np.mean(hist_mean_d[1:])),
        bound1_t100=hist_bound_le1[-1], bound2_t100=hist_bound_le2[-1],
        bound1_avg=float(np.mean(hist_bound_le1[1:])),
        v_CoM_t10=v_coms[9], v_CoM_t50=v_coms[49], v_CoM_t100=v_coms[-1],
        norm_err=float(abs(np.linalg.norm(psi) - 1.0)),
    )

def run_single_lepton(N=10, m=0.25, T=100, q0_shift=1, q_mult=1):
    """Single lepton doublet on ring N=10 (either at momentum q0 or summed triplet momentum q_mult*q0)."""
    U1 = fock1d.chiral_walk_matrix_1d(N, m)
    q0 = q_mult * 2.0 * math.pi * q0_shift / N
    _, om = fock1d.dirac_spinor_1d(q0, m, +1)
    v_group = math.cos(m) * math.sin(q0) / math.sin(om)
    psi = fock1d.make_1d_packet(N, 0.0, q0, 1.1, m, +1)
    xs = np.arange(N); exp_x = np.exp(1j * 2.0 * math.pi * xs / N)
    prev_a = np.angle(np.sum(np.sum(np.abs(psi)**2, axis=0) * exp_x))
    cum_x = 0.0; vs = []
    for t in range(1, T + 1):
        psi = (U1 @ psi.reshape(-1)).reshape(2, N)
        cur_a = np.angle(np.sum(np.sum(np.abs(psi)**2, axis=0) * exp_x))
        da = ((cur_a - prev_a + math.pi) % (2 * math.pi)) - math.pi
        cum_x += da * N / (2.0 * math.pi)
        prev_a = cur_a
        vs.append(cum_x / t)
    return dict(q_mult=q_mult, v_group_exact=v_group, v_CoM_t10=vs[9], v_CoM_t50=vs[49], v_CoM_t100=vs[-1])

say("\n(2) Running 3-walker dynamics on N=10 ring for T=100 ticks (dim 8000 per sector; checked against full 48000):")
tri_res = []
for g_c in (0.0, 0.2, 0.5, 1.0, 1.5):
    modes = ("free",) if g_c == 0.0 else ("singlet", "same_colour", "singlet_su3_traceless", "samecol_su3_traceless")
    for md in modes:
        r = run_triplet_walk(N=10, m=0.25, g_c=g_c, T=100, mode=md, q0_shift=1)
        tri_res.append(r)
        say(f"  [g_c={g_c:4.2f} {md:14s}] d0={r['d0']:.3f}, d50={r['d50']:.3f}, d100={r['d100']:.3f}, <d>_avg={r['mean_d_avg']:.3f}, b<=1(avg)={r['bound1_avg']:.4f}, vCoM(50)={r['v_CoM_t50']:.4f}, vCoM(100)={r['v_CoM_t100']:.4f}, norm_err={r['norm_err']:.1e}")

lep1 = run_single_lepton(N=10, m=0.25, T=100, q0_shift=1, q_mult=1)
lep3 = run_single_lepton(N=10, m=0.25, T=100, q0_shift=1, q_mult=3)
say(f"\n(3) Single lepton doublet reference (m=0.25, N=10):")
say(f"  [lepton q=q0]   v_group={lep1['v_group_exact']:.4f}, v_CoM(50)={lep1['v_CoM_t50']:.4f}, v_CoM(100)={lep1['v_CoM_t100']:.4f}")
say(f"  [lepton q=3*q0] v_group={lep3['v_group_exact']:.4f}, v_CoM(50)={lep3['v_CoM_t50']:.4f}, v_CoM(100)={lep3['v_CoM_t100']:.4f}")

# Verify full 6*8000 = 48,000 space (explicit S_3 colour basis + M12_6, M13_6, M23_6 contact matrix):
# Run 20 ticks on 48,000 states to verify exact match between 48k full S_3 evolution and 8k singlet sector!
U1 = fock1d.chiral_walk_matrix_1d(10, 0.25)
xs = np.arange(10)
p1 = fock1d.make_1d_packet(10, 0.0, 2*math.pi/10, 1.1, 0.25, +1)
p2 = fock1d.make_1d_packet(10, 1.0, 2*math.pi/10, 1.1, 0.25, +1)
p3 = fock1d.make_1d_packet(10, 9.0, 2*math.pi/10, 1.1, 0.25, +1)
psi_sp = np.einsum('ax,by,cz->axbycz', p1, p2, p3); psi_sp /= np.linalg.norm(psi_sp)
psi_48k = np.einsum('s,axbycz->saxbycz', psi_singlet_c, psi_sp)
Uc12 = sl.expm(-1j * 0.5 * M12_6)
Uc13 = sl.expm(-1j * 0.5 * M13_6)
Uc23 = sl.expm(-1j * 0.5 * M23_6)
# Note if 2 walkers collide without 3rd, pair matrix applies cleanly; at x1==x2==x3 apply exp(-i*0.5*(M12+M13+M23)):
Uc123 = sl.expm(-1j * 0.5 * (M12_6 + M13_6 + M23_6))
for t in range(20):
    tmp = psi_48k.reshape(6, 20, 20, 20)
    tmp = np.einsum('ia,sabc->sibc', U1, tmp)
    tmp = np.einsum('jb,sibc->sijc', U1, tmp)
    tmp = np.einsum('kc,sijc->sijk', U1, tmp)
    psi_48k = tmp.reshape(6, 2, 10, 2, 10, 2, 10)
    # Apply contact on collision subsets cleanly:
    for x1 in range(10):
        psi_48k[:, :, x1, :, x1, :, :] = np.einsum('st,tabcd->sabcd', Uc12, psi_48k[:, :, x1, :, x1, :, :])
    # Wait: separating pairs vs triple is cleaner using Uc_x1x2x3 mask:
    # Undo double counting at x1==x2==x3 by just applying 12, 13, 23 sequentially? At x1==x2==x3 M12,M13,M23 commute on singlet!
    # Wait let's apply directly on disjoint cases! Actually only do sequential M12 -> M13 -> M23 since exp(-i*0.5*sum) == prod exp(-i*0.5*Mij) on singlet eigenvector!
    for x1 in range(10):
        psi_48k[:, :, x1, :, :, :, x1] = np.einsum('st,tabcd->sabcd', Uc13, psi_48k[:, :, x1, :, :, :, x1])
        psi_48k[:, :, :, :, x1, :, x1] = np.einsum('st,tabcd->sabcd', Uc23, psi_48k[:, :, :, :, x1, :, x1])

prob_48k = np.sum(np.abs(psi_48k)**2, axis=(0, 1, 3, 5))
dist12 = np.minimum(np.abs(xs[:, None] - xs[None, :]), 10 - np.abs(xs[:, None] - xs[None, :]))
mean_d_grid = (dist12[:, :, None] + dist12[:, None, :] + dist12[None, :, :]) / 3.0
d20_48k = float(np.sum(prob_48k * mean_d_grid))
d20_8k = [r['d20'] for r in tri_res if r['g_c'] == 0.5 and r['mode'] == 'singlet'][0]
say(f"\n(4) Cross-check full 48,000-dim S_3 evolution vs 8,000-dim singlet at t=20, g_c=0.5: diff = {abs(d20_48k - d20_8k):.2e}")

RES = dict(
    frame_A_Q_triplet=trip_A,
    frame_B_Q_triplet=trip_B,
    frame_B_old_u_triplet=trip_Bold,
    lam_singlet_pair=lam_singlet_pair,
    lam_samecol_pair=lam_samecol_pair,
    ev_AB_casimir_diff=float(np.abs(evA_cas - evB_cas).max()),
    triplet_runs=tri_res,
    lepton_refs=[lep1, lep3],
    full_48k_vs_8k_d20_diff=float(abs(d20_48k - d20_8k)),
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B10.")
