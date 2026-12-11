#!/usr/bin/env python3
"""B2 TheLadderOnTheTriple: W_7^4-invariant mass matrices on Gen_{0,1,2}, spectra,
effective/general W_7^4-invariant circulants, and guide comparison to pre-registered PDG candidates."""
import sys, json, collections, math, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
LA = ln9.RA['labels']
KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
SET = [tuple(i for i in range(5) if abs(y[i]) in (3, 4, 5)) for y in Y5]

# Load W7_4_8 from DataDump
dumpA = json.loads((Path(ROOT) / "sims/batch14/DataDump/dump_partA.json").read_text())
W7_4 = np.array(dumpA["W7_4_8"], dtype=np.int64)
perm_W7_4 = [IDX[tuple(int(v) for v in (R[i] @ W7_4.T))] for i in range(N)]

# Build exact ad (248x248x248) and Killing form K
ad = np.zeros((248, 248, 248), dtype=np.int64)
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C @ ei)
K = np.einsum('ikm,jmk->ij', ad, ad, dtype=np.int64)

def T_trilin(a, b, h):
    return int(ad[a, :, b] @ K[:, h]) // 60 # Chevalley normalized (values 0, +-1)

# Helper: SU(5)_still SM quantum numbers
def sm_rep_key(i):
    l = LA[i]
    return (l['kind'], tuple(str(x) for x in l['w']), round(float(l['T3']), 4), round(float(l['Y']), 4))

# Inspect Gen_q for q in {0, 1, 2} (triple)
# Rule of run 1871: Gen_q = 10 at {q} and 5bar at {0,1,2} \ {q}
gen_places = {0: (1, 2), 1: (0, 2), 2: (0, 1)} # map q -> 5bar pair in {0,1,2}
all_pairs = [(i, j) for i in range(5) for j in range(i+1, 5)]

# Link orbits under W_7^4 = (0 1 2) fixing {3, 4}:
orbits = {
    'triangle': [(0, 1), (1, 2), (0, 2)],
    'cross_3': [(0, 3), (1, 3), (2, 3)],
    'cross_4': [(0, 4), (1, 4), (2, 4)],
    'fixed_34': [(3, 4)],
}
say("=== B2(a) Link orbits under W_7^4 = (0 1 2) fixing {3, 4} ===")
for name, pairs in orbits.items():
    say(f"  {name}: {pairs}")

# Enumerate Higgs roots by pair and SU(5)_still state
higgs_roots = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]
higgs_by_pair = collections.defaultdict(list)
for h in higgs_roots:
    higgs_by_pair[SET[h]].append(h)

say("\n=== E8 bracket couplings T(a, b, h) involving Gen_{0,1,2} and ANY pair Higgs ===")
# Check 1) Up-type: (Q, u^c) both in {0, 1, 2} -> a in Q_{0,1,2}, b in u^c_{0,1,2}
Q_triple = {q: [i for i in range(N) if KIND[i] == 'Q' and SET[i] == (q,)] for q in range(3)}
uc_triple = {q: [i for i in range(N) if KIND[i] == 'u^c' and SET[i] == (q,)] for q in range(3)}
dc_all = {p: [i for i in range(N) if KIND[i] == 'd^c' and SET[i] == p] for p in all_pairs}
L_all  = {p: [i for i in range(N) if KIND[i] == 'L'   and SET[i] == p] for p in all_pairs}
ec_triple = {q: [i for i in range(N) if KIND[i] == 'e^c' and SET[i] == (q,)] for q in range(3)}

# Fix one SU(5)_still component per multiplet (conjugate pair in SU(5)_still):
# Up-type: pick col_w (1,0,0), T3=+1/2 for Q and anti-col (-1,0,0) for u^c -> colour singlet + EM neutral with Lbar(T3=-1/2)
# Better: find all (a, b, h) with Q_p + uc_q + h = 0 for p,q in {0,1,2}
up_by_orbit = collections.Counter()
for p in range(3):
    for q in range(3):
        for a in Q_triple[p]:
            for b in uc_triple[q]:
                neg = tuple((-R[a] - R[b]).tolist())
                if neg in IDX:
                    h = IDX[neg]
                    if h in higgs_roots:
                        orb = [k for k, v in orbits.items() if SET[h] in v][0]
                        up_by_orbit[(p, q, SET[h], KIND[h], orb)] += 1

say("Up-type couplings (Q_p, u^c_q, H) for p,q in {0,1,2}:")
for k, cnt in sorted(up_by_orbit.items()):
    say(" ", k, "count =", cnt)

# Down-type: Q_p (p in 0..2) with d^c_pair (pair in all 10 pairs!) + H
down_triple_by_orbit = collections.Counter()
down_all_pairs_by_orbit = collections.Counter()
for p in range(3):
    for pair in all_pairs:
        for a in Q_triple[p]:
            for b in dc_all[pair]:
                neg = tuple((-R[a] - R[b]).tolist())
                if neg in IDX:
                    h = IDX[neg]
                    if h in higgs_roots:
                        orb = [k for k, v in orbits.items() if SET[h] in v][0]
                        down_all_pairs_by_orbit[(p, pair, SET[h], KIND[h], orb)] += 1
                        if pair in [(1,2), (0,2), (0,1)]:
                            down_triple_by_orbit[(p, pair, SET[h], KIND[h], orb)] += 1

say("\nDown-type couplings (Q_p, d^c_{qr}, H) inside Gen_{0,1,2}:")
for k, cnt in sorted(down_triple_by_orbit.items()):
    say(" ", k, "count =", cnt)

say("\nDown-type couplings (Q_p, d^c_pair, H) with d^c on cross/fixed pairs:")
for k, cnt in sorted(down_all_pairs_by_orbit.items()):
    if k[1] not in [(1,2), (0,2), (0,1)]:
        say(" ", k, "count =", cnt)

# Lepton: e^c_p (p in 0..2) with L_pair + H
lept_triple_by_orbit = collections.Counter()
lept_all_pairs_by_orbit = collections.Counter()
for p in range(3):
    for pair in all_pairs:
        for a in ec_triple[p]:
            for b in L_all[pair]:
                neg = tuple((-R[a] - R[b]).tolist())
                if neg in IDX:
                    h = IDX[neg]
                    if h in higgs_roots:
                        orb = [k for k, v in orbits.items() if SET[h] in v][0]
                        lept_all_pairs_by_orbit[(p, pair, SET[h], KIND[h], orb)] += 1
                        if pair in [(1,2), (0,2), (0,1)]:
                            lept_triple_by_orbit[(p, pair, SET[h], KIND[h], orb)] += 1

say("\nCharged-lepton couplings (e^c_p, L_{qr}, H) inside Gen_{0,1,2}:")
for k, cnt in sorted(lept_triple_by_orbit.items()):
    say(" ", k, "count =", cnt)

say("\nCharged-lepton couplings (e^c_p, L_pair, H) with L on cross/fixed pairs (count only):")
cross_lept = collections.Counter(k[4] for k in lept_all_pairs_by_orbit if k[1] not in [(1,2), (0,2), (0,1)])
say("  orbits used when L is off-triple:", dict(cross_lept))

# Compute explicit W_7^4 action on one SU(5)_still state per generation for Q, u^c, e^c, d^c, L
# Check phase of W_7^4 on the 3-cycle of states!
# Pick neutral component L(T3=+1/2, Y=-1/2) or colour component:
say("\n=== Explicit W_7^4 action & tree-level 3x3 matrices M_up, M_down, M_lept ===")
# Note: W7_4 fixes SU(5)_still! Let's verify W_7^4 preserves (kind, col_w, T3, Y_old)
sm_preserve = all(sm_rep_key(i) == sm_rep_key(perm_W7_4[i]) for i in range(N))
say("W_7^4 preserves all SU(5)_still quantum numbers:", sm_preserve)
assert sm_preserve

# Check 3-cycle of places (0 -> ? -> ? -> 0) under W_7^4 on Q
q0_rep = Q_triple[0][0]
q_cyc = [q0_rep, perm_W7_4[q0_rep], perm_W7_4[perm_W7_4[q0_rep]]]
say("W_7^4 cycle on Q places:", [SET[x][0] for x in q_cyc], "and back to:", SET[perm_W7_4[q_cyc[-1]]][0])

# Compute the exact 3x3 matrix M_up(c01, c12, c20) on one fixed (Q_p, uc_q) colour/weak choice,
# and check equality across all 3 colours & both T3 choices.
# Choose Higgs H_u^0 = Lbar(T3=-1/2, Y_old=+1/2) on pairs (0,1), (1,2), (0,2)
def get_higgs(kind, pair, T3_val):
    res = [i for i in range(N) if KIND[i] == kind and SET[i] == pair and abs(LA[i]['T3'] - T3_val) < 1e-6]
    assert len(res) == 1
    return res[0]

# Notice we should orient Higgs on triangle via W_7^4 orbit of h01!
h01_u = get_higgs('Lbar', (0, 1), -0.5)
h12_u = perm_W7_4[h01_u]
h20_u = perm_W7_4[h12_u]
say("W_7^4 orbit of Lbar(T3=-0.5) on triangle:", [SET[h] for h in (h01_u, h12_u, h20_u)])

# Pick Q with w=(1,0,0), T3=+0.5 and u^c with w=(-1,0,0), T3=0
def pick_state(kind, pair, col_w, T3_val):
    res = [i for i in range(N) if KIND[i] == kind and SET[i] == pair
           and tuple(LA[i]['w']) == col_w and abs(float(LA[i]['T3']) - T3_val) < 1e-6]
    assert len(res) == 1, f"{kind} {pair} {col_w} {T3_val}: {res}"
    return res[0]

Q_states = [q0_rep]
for _ in range(2): Q_states.append(perm_W7_4[Q_states[-1]])
colQ = tuple(LA[q0_rep]['w']); T3Q = float(LA[q0_rep]['T3'])
# For u^c to neutral-pair with Q_states[0] + h(Lbar, T3=-0.5), we need T3=0 and w = -colQ
uc0 = pick_state('u^c', (0,), tuple(-x for x in colQ), 0.0)
# Check W_7^4 orbit of uc0! Wait: does W_7^4 have a +1 or -1 phase? In root permutation, W_7^4 permutes roots directly;
# let's check both roots ordered by places (0,1,2) directly!
Q_by_place = {SET[x][0]: x for x in [pick_state('Q', (p,), colQ, T3Q) for p in range(3)]}
uc_by_place = {SET[x][0]: x for x in [pick_state('u^c', (p,), tuple(-x for x in colQ), 0.0) for p in range(3)]}

M_up_tri = np.zeros((3, 3), dtype=np.int64)
for p in range(3):
    for q in range(3):
        for h in (h01_u, h12_u, h20_u):
            val = T_trilin(Q_by_place[p], uc_by_place[q], h)
            if val != 0:
                M_up_tri[p, q] += val
say("Tree-level M_up on Gen_{0,1,2} (unit W_7^4-invariant triangle VEV v_01=v_12=v_20=1):\n", M_up_tri)
svals_up = np.linalg.svd(M_up_tri.astype(float), compute_uv=False)
say("Singular values of M_up:", np.round(svals_up, 8).tolist(), "expected [sqrt(3), sqrt(3), 0] =", [math.sqrt(3), math.sqrt(3), 0.0])

# Down-type & charged lepton on Gen_{0,1,2} from fixed link (3,4)
# Gen_p has 10 at p, 5bar at gen_places[p] (the complement pair in {0,1,2})
h34_d = get_higgs('L', (3, 4), +0.5) # T3=+0.5 pairs with Q(T3=-0.5) + d^c(T3=0) or e^c(T3=0) + L(T3=-0.5)
Q_d_by_place = {p: pick_state('Q', (p,), colQ, -0.5) for p in range(3)}
dc_by_place = {p: pick_state('d^c', gen_places[p], tuple(-x for x in colQ), 0.0) for p in range(3)}
ec_by_place = {p: pick_state('e^c', (p,), (0,0,0), 0.0) for p in range(3)}
L_by_place  = {p: pick_state('L', gen_places[p], (0,0,0), -0.5) for p in range(3)}

M_down_34 = np.array([[T_trilin(Q_d_by_place[p], dc_by_place[q], h34_d) for q in range(3)] for p in range(3)], dtype=np.int64)
M_lept_34 = np.array([[T_trilin(ec_by_place[p], L_by_place[q], h34_d) for q in range(3)] for p in range(3)], dtype=np.int64)
say("Tree-level M_down on Gen_{0,1,2} (unit {3,4} VEV):\n", M_down_34)
say("Tree-level M_lept on Gen_{0,1,2} (unit {3,4} VEV):\n", M_lept_34)
say("Singular values M_down:", np.linalg.svd(M_down_34.astype(float), compute_uv=False).tolist())
say("Singular values M_lept:", np.linalg.svd(M_lept_34.astype(float), compute_uv=False).tolist())

# Now include cross-links & higher-order / general W_7^4-invariant 3x3 matrices!
# Check 2-step effective couplings (second order in triangle/cross VEVs) or ALL 10 5bar places!
# Specifically: does a double Higgs insertion H_{ab} H_{cd} (or mixing between triple 5bar and cross 5bar via 45/adjoint/vectorlike)
# generate off-diagonal circulant entries?
# First check: which 10_p + 5bar_r + H + X = 0 exist, OR what is the full (3 tens) x (10 five-bars) down/lepton Yukawa matrix
# invariant under W_7^4?
say("\n=== Full W_7^4-invariant coupling of 10 on {0,1,2} to ALL 10 5bar places ===")
# The 10 pairs split under W_7^4 into 4 orbits:
# T_bar = {(1,2), (0,2), (0,1)} (Gen_0, Gen_1, Gen_2)
# C3_bar = {(0,3), (1,3), (2,3)}
# C4_bar = {(0,4), (1,4), (2,4)}
# F_bar = {(3,4)}
# Let's check for each Higgs orbit (tri, cross_3, cross_4, fixed_34), which 5bar orbits couple to 10_{0,1,2}!
pair_to_orb = {}
for orb_name, plist in orbits.items():
    for pr in plist:
        pair_to_orb[pr] = orb_name
ten_5bar_matrix = collections.Counter()
for p in range(3):
    for pr in all_pairs:
        for b in dc_all[pr]:
            neg = tuple((-R[Q_d_by_place[p]] - R[b]).tolist())
            if neg in IDX:
                h = IDX[neg]
                if h in higgs_roots:
                    ten_5bar_matrix[(pair_to_orb[pr], pair_to_orb[SET[h]])] += 1
say("Nonzero blocks connecting 10_{0,1,2} to 5bar orbits by Higgs orbit (count over p,q):")
for k, v in sorted(ten_5bar_matrix.items()):
    say(f"  5bar in {k[0]:10s}, Higgs in {k[1]:10s}: {v} entries")

# Also check: in 3x3 generation space on Gen_{0,1,2}, what is the MOST GENERAL 3x3 complex matrix M
# invariant under W_7^4 (where W_7^4 acts as cyclic permutation P = (0 1 2) on both Q/e^c and u^c/d^c/L, up to Z_3 phase choice)?
say("\n=== General W_7^4-invariant 3x3 matrix analysis ===")
# Commutant of C_3 regular rep P: all 3x3 circulants C(c0, c1, c2) = c0 I + c1 P + c2 P^2.
# Over C: 3 complex parameters = 6 real parameters (or removing 1 overall U(1) phase -> 3 magnitudes + 2 relative phases, or for Hermitian circulant: 3 real parameters: c0 real, c1 = conj(c2) complex -> 1 scale, 1 amplitude ratio, 1 phase!).
# Note: in spine/lepton-masses.md, the sqrt-mass matrix is a Hermitian circulant H = M_0 (I + (A/2)(e^{i delta} P + e^{-i delta} P^2))
#Wait: eigenvalues of c0 I + c1 P + c2 P^2 are lam_k = c0 + c1 w^k + c2 w^{2k}, w = e^{2 pi i / 3}!
# For Hermitian circulant (c0 real > 0, c2 = conj(c1) = r e^{-i delta}):
# lam_k = c0 + 2 r cos(delta + 2 pi k / 3). With r/c0 = A/2, lam_k = c0 (1 + A cos(delta + 2 pi k / 3))!
say("1) Pure E8 tree-level on Gen_{0,1,2} (fixed VEVs per W_7^4 orbit):")
say("   - Up-type (triangle VEV c_tri): 1 complex parameter (1 real strength |c_tri|, 0 physical relative phases).")
say("     Antisymmetric circulant c_tri (P - P^2) -> singular values: (sqrt(3)|c_tri|, sqrt(3)|c_tri|, 0).")
say("   - Down-type & Charged-lepton (fixed link {3,4} VEV c_34): 1 complex parameter (1 real strength |c_34|, 0 phases).")
say("     Diagonal circulant c_34 I_3 -> singular values: (|c_34|, |c_34|, |c_34|).")
say("   - Exact tree-level structural relations:")
say("     (i) M_down = M_lept identically (both from L^0_{3,4}, spectrum degenerate).")
say("     (ii) One up-type generation strictly massless (det M_up = 0), two heavy degenerate.")
say("2) General 3x3 circulant commuting with W_7^4 = P (e.g. effective/circulant level):")
say("   - General complex circulant c0 I + c1 P + c2 P^2: 3 complex params (3 strengths, 2 relative phases after global phase).")
say("   - Normal/Hermitian circulant (sqrt(m) or symmetric-modulus ansatz M_0(1 + A cos(delta + 2 pi k/3))): 3 real params (1 scale M_0, 1 amplitude A, 1 phase delta).")
say("   - Lepton section (Koide balanced, A = sqrt(2)): 1 strength M_0, 1 phase delta (= 2/9 in CRY-1112).")
say("   - For quarks (d,s,b) and (u,c,t) with delta fixed at 2/9 and same Hermitian circulant form:")
say("     sqrt(m_k) = M_0 (1 + A cos(2/9 + 2 pi k / 3))  OR signed sqrt if A > 1/|cos| -> m_k = M_0^2 (1 + A cos(2/9 + 2 pi k/3))^2.")
say("     Notice: with delta = 2/9 fixed, EACH sector needs 1 overall strength M_0 AND 1 extra parameter A (amplitude ratio 2r/c0)!")

# === B2(c) Evaluate pre-registered candidates against run1870 PDG values ===
say("\n=== B2(c) Pre-registered candidates vs PDG (from sims/run1870/results.json, read AFTER pre-registration) ===")
pdg = json.loads((Path(ROOT) / "sims/run1870/results.json").read_text())["B"]["PDG"]
say("PDG masses (MeV):", {k: v[:2] for k, v in pdg.items()})

def koide_masses(A, delta=2.0/9.0):
    # Returns sorted non-negative masses proportional to (1 + A cos(delta + 2 pi k/3))^2
    vals = [(1.0 + A * math.cos(delta + 2.0 * math.pi * k / 3.0))**2 for k in range(3)]
    vals.sort()
    return vals

def koide_Q(m1, m2, m3):
    s = math.sqrt(m1) + math.sqrt(m2) + math.sqrt(m3)
    return (m1 + m2 + m3) / (s * s)

# Fit A from m3/m2 for signed sqrt(m_k) = 1 + A cos(delta + 2 pi k/3), taking m_k > 0
# Note: in the signed Koide ansatz (where one sqrt can be negative, as for A > 1/|cos| -> e.g. strange/charm sign flip),
# (1 + A cos(...))^2 produces any ratio m3/m2 > 1. Let's inspect BOTH signs of sqrt(m1) or fit A numerically!
def eval_sector(name, m1, m2, m3):
    say(f"\n--- Sector {name}: m1={m1}, m2={m2}, m3={m3} ---")
    Q_obs = koide_Q(m1, m2, m3)
    Q_neg = (m1 + m2 + m3) / ((-math.sqrt(m1) + math.sqrt(m2) + math.sqrt(m3))**2)
    say(f"  Observed Koide Q(+): {Q_obs:.6f} (2/3 = {2/3:.6f}); Q(-m1): {Q_neg:.6f}")
    say(f"  Observed ratios: m2/m1 = {m2/m1:.4f}, m3/m2 = {m3/m2:.4f}, m3/m1 = {m3/m1:.4f}")
    # Check Candidate 1: A = sqrt(2), delta = 2/9
    v1 = koide_masses(math.sqrt(2), 2.0/9.0)
    say(f"  Cand 1 (A=sqrt(2), delta=2/9): ratios m2/m1={v1[1]/v1[0]:.4f}, m3/m2={v1[2]/v1[1]:.4f}")
    # Check Candidate 3: A = sqrt(3) and A = 2
    for lbl, A_val in [("A=sqrt(3)", math.sqrt(3)), ("A=2", 2.0), ("A=1/sqrt(2)", 1.0/math.sqrt(2))]:
        vc = koide_masses(A_val, 2.0/9.0)
        say(f"  Cand ({lbl}, delta=2/9): ratios m2/m1={vc[1]/vc[0]:.4f}, m3/m2={vc[2]/vc[1]:.4f}, Q(+)={koide_Q(*vc):.6f}")
    # Candidate 2: delta = 2/9, fit A to match m3/m2!
    # Scan A in [0.01, 5.0] to match m3/m2
    best_matches = []
    gridA = np.linspace(0.01, 5.0, 500000)
    target_r32 = m3 / m2
    cos_vals = np.array([math.cos(2.0/9.0 + 2.0*math.pi*k/3.0) for k in range(3)])
    sq = (1.0 + gridA[:, None] * cos_vals[None, :])**2
    sq_sorted = np.sort(sq, axis=1)
    r32 = sq_sorted[:, 2] / np.maximum(sq_sorted[:, 1], 1e-18)
    r21 = sq_sorted[:, 1] / np.maximum(sq_sorted[:, 0], 1e-18)
    # Find crossings where r32 - target_r32 changes sign
    diff = r32 - target_r32
    crossings = np.where(diff[:-1] * diff[1:] <= 0)[0]
    for idx in crossings:
        # refine by bisection
        lo, hi = float(gridA[idx]), float(gridA[idx+1])
        for _ in range(50):
            mid = 0.5*(lo+hi)
            vm = koide_masses(mid, 2.0/9.0)
            if (vm[2]/vm[1] - target_r32) * (koide_masses(lo, 2.0/9.0)[2]/koide_masses(lo, 2.0/9.0)[1] - target_r32) <= 0:
                hi = mid
            else:
                lo = mid
        A_fit = 0.5*(lo+hi)
        vf = koide_masses(A_fit, 2.0/9.0)
        m1_pred = m3 * (vf[0] / vf[2])
        m2_pred = m3 * (vf[1] / vf[2])
        say(f"  Cand 2 (delta=2/9, A fitted to m3/m2): A={A_fit:.6f} -> pred m2={m2_pred:.3f} (obs {m2}), m1={m1_pred:.4f} (obs {m1}, ratio pred/obs={m1_pred/m1:.4f}), Q_circ={koide_Q(*vf):.6f}")
        best_matches.append((A_fit, m1_pred, m2_pred))
    # Candidate 5: delta = 2/27, fit A to m3/m2
    cos_27 = np.array([math.cos(2.0/27.0 + 2.0*math.pi*k/3.0) for k in range(3)])
    sq27 = np.sort((1.0 + gridA[:, None] * cos_27[None, :])**2, axis=1)
    r32_27 = sq27[:, 2] / np.maximum(sq27[:, 1], 1e-18)
    diff27 = r32_27 - target_r32
    cross27 = np.where(diff27[:-1] * diff27[1:] <= 0)[0]
    for idx in cross27:
        lo, hi = float(gridA[idx]), float(gridA[idx+1])
        for _ in range(50):
            mid = 0.5*(lo+hi)
            vm = koide_masses(mid, 2.0/27.0)
            if (vm[2]/vm[1] - target_r32) * (koide_masses(lo, 2.0/27.0)[2]/koide_masses(lo, 2.0/27.0)[1] - target_r32) <= 0:
                hi = mid
            else:
                lo = mid
        A_fit = 0.5*(lo+hi)
        vf = koide_masses(A_fit, 2.0/27.0)
        m1_pred = m3 * (vf[0] / vf[2])
        say(f"  Cand 5 (delta=2/27, A fitted to m3/m2): A={A_fit:.6f} -> pred m1={m1_pred:.4f} (obs {m1}, ratio pred/obs={m1_pred/m1:.4f})")

eval_sector("Charged leptons (e, mu, tau)", pdg['e'][0], pdg['mu'][0], pdg['tau'][0])
eval_sector("Down quarks (d, s, b)", pdg['d'][0], pdg['s'][0], pdg['b'][0])
eval_sector("Up quarks (u, c, t)", pdg['u'][0], pdg['c'][0], pdg['t'][0])

RES["M_up_tri"] = M_up_tri.tolist()
RES["M_down_34"] = M_down_34.tolist()
RES["M_lept_34"] = M_lept_34.tolist()
RES["ten_5bar_blocks"] = {f"{k[0]}|{k[1]}": v for k, v in ten_5bar_matrix.items()}
(D / "out.txt").write_text("\n".join(OUT) + "\n")
(D / "results.json").write_text(json.dumps(RES, indent=2))
say("\nWrote out.txt and results.json")
