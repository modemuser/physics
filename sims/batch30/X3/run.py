import sys
sys.dont_write_bytecode = True

import os, itertools
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, ROOT)

from physics import e8, tick, labels
from physics.e8 import ROOTS, CARTAN, neg, inner

LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    LOG.append(s)

def add(a, b): return tuple(x + y for x, y in zip(a, b))

TL = {r: labels.tick_frame_label(r) for r in ROOTS}
PN = ['1', '2', '3', '4', 'X']
IDX = {n: i for i, n in enumerate(PN)}

def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])

def cls(r):
    k = TL[r].kind
    return 'gauge' if k in ('W', 'X', 'gluon') else 'mover' if k == 'nu^c/singlet' else 'matter'

def ckey(r):
    y = labels._y(r, labels.CS5)[:3]
    m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)

C1 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))[0]
MOV = {places(r): r for r in ROOTS if cls(r) == 'mover'}
L0 = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}

ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
first = [(i, j) for (i, j) in ADJ if i < j]
def eps(a, b):
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
    return -1 if n % 2 else 1
def sgm(r): return eps(r, neg(r))

say("=== X3: Class C in full ===")

# --- Part 1: Basis mismatch (mixing matrix U_u^H U_d) in (a, b, v) ---
a, b, v = sp.symbols('a b v', positive=True)
# Exact Class C matrices from sims/run1968/out.txt (verified in M3 TwoMirrorsAndAJoiningRoot.lean):
U_C = sp.Matrix([
    [-sp.I * a, 0, -sp.sqrt(2) * v / 2],
    [0, -sp.I * b, 0],
    [-sp.sqrt(2) * v / 2, 0, 0]
])
D_C = sp.Matrix([
    [0, -sp.I * b, -sp.sqrt(2) * sp.I * v / 2, 0],
    [0, 0, 0, sp.I * a],
    [b, 0, -a, 0]
])
Gu = sp.simplify(U_C * U_C.H)
Gd = sp.simplify(D_C * D_C.H)
say("U_C * U_C^H =", Gu.tolist())
say("D_C * D_C^H =", Gd.tolist())

# Extract exact 2x2 Hermitian blocks on {(1~2), X} (indices [0, 2]):
Hu2 = Gu[[0, 2], [0, 2]]
Hd2 = Gd[[0, 2], [0, 2]]
say("Up 2x2 {(1~2), X} block:", Hu2.tolist(), "charpoly:", sp.factor(Hu2.charpoly(sp.Symbol('x')).as_expr()))
say("Down 2x2 {(1~2), X} block:", Hd2.tolist(), "charpoly:", sp.factor(Hd2.charpoly(sp.Symbol('x')).as_expr()))

# Note both Hu2 and Hd2 have off-diagonal +/- i * sqrt(2)*a*v/2 -> gauge phase R = diag(1, i) makes BOTH real symmetric!
# Check exact off-diagonal phase:
# Hu2 = [[a^2 + v^2/2, -i*sqrt(2)*a*v/2? Wait inspect actual entry Hu2[0,1]]:
# With u1 = (1, 0), u2 = (0, i): R^H H R puts real symmetric matrix [[A, C], [C, B]]!
def diag_2x2_hermitian(H):
    # H = [[p, I*q], [-I*q, r]] with p, q, r real
    p = sp.simplify(H[0, 0])
    r = sp.simplify(H[1, 1])
    q = sp.simplify(H[0, 1] / sp.I)  # so H[0,1] = I*q
    tr = p + r
    diff = p - r
    disc = sp.sqrt(sp.factor(diff**2 + 4 * q**2))
    lam_plus = sp.simplify((tr + disc) / 2)
    lam_minus = sp.simplify((tr - disc) / 2)
    # Eigenvector for lam: ((lam - r), -I*q) normalized, or (I*q, lam - p)
    # Let's form normalized eigenvectors e_minus, e_plus:
    # Angle: H = R_phi * diag(lam_minus, lam_plus) * R_phi^H via tan(2 theta) = 2q / (p - r)
    v_minus = sp.Matrix([sp.I * q, lam_minus - p])  # Wait: if p=r=0, use explicit trig
    return p, q, r, disc, lam_minus, lam_plus

pu, qu, ru, du, lu_m, lu_p = diag_2x2_hermitian(Hu2)
pd, qd, rd, dd, ld_m, ld_p = diag_2x2_hermitian(Hd2)
say("\nExact 2x2 Hermitian parameters H = [[p, I*q], [-I*q, r]]:")
say(f"  Up  : p = {pu}, r = {ru}, q = {qu}, disc = {du}")
say(f"        lam_- = {lu_m}, lam_+ = {lu_p} (middle unmixed (3~4) is b^2)")
say(f"  Down: p = {pd}, r = {rd}, q = {qd}, disc = {dd}")
say(f"        lam_- = {ld_m}, lam_+ = {ld_p} (middle unmixed (3~4) is a^2)")

# In unitary diagonalization with H = [[p, i q], [-i q, r]]:
# Conjugating by diag(1, -i) turns [[p, i q], [-i q, r]] into REAL symmetric [[p, q], [q, r]]!
# Wait: check diag(1, i) * [[p, i q], [-i q, r]] * diag(1, -i):
# (0,1) entry gets 1 * (i q) * (-i) = +q! (1,0) entry gets i * (-i q) * 1 = +q! YES!
# Therefore U_u = D * R(theta_u), U_d = D * R(theta_d) with SAME phase matrix D = diag(1, i)!
# HENCE U_u^H * U_d = R(theta_u)^T * D^H * D * R(theta_d) = R(theta_d - theta_u) is PURELY REAL ORTHOGONAL in {(1~2), X}!!
# Check rotation angle: for [[p, q], [q, r]], e_+ = (cos th, sin th), e_- = (-sin th, cos th)
# with cos(2 th) = (p - r)/disc, sin(2 th) = 2q/disc!
# So cos(2 (th_d - th_u)) = cos(2 th_d) cos(2 th_u) + sin(2 th_d) sin(2 th_u)
cos2u = sp.simplify((pu - ru) / du)
sin2u = sp.simplify(2 * qu / du)
cos2d = sp.simplify((pd - rd) / dd)
sin2d = sp.simplify(2 * qd / dd)
cos2_delta = sp.simplify(cos2d * cos2u + sin2d * sin2u)
sin2_delta = sp.simplify(sin2d * cos2u - cos2d * sin2u)
cos_sq_delta = sp.simplify((1 + cos2_delta) / 2)
sin_sq_delta = sp.simplify((1 - cos2_delta) / 2)

say("\nExact CKM mixing between {(1~2), X} and (3~4):")
say("  Because D = diag(1, i) is identical for Up and Down, U_u^H U_d is block-diagonal:")
say("    (2x2 orthogonal rotation by delta = theta_d - theta_u on {(1~2), X}) (+) (1 on (3~4))")
say("  cos(2*theta_u) =", cos2u, ", sin(2*theta_u) =", sin2u)
say("  cos(2*theta_d) =", cos2d, ", sin(2*theta_d) =", sin2d)
say("  cos(2*delta) =", cos2_delta)
say("  sin(2*delta) =", sin2_delta)
say("  |V_diag|^2 = cos^2(delta) =", cos_sq_delta)
say("  |V_off |^2 = sin^2(delta) =", sin_sq_delta)

# Numeric verification against numpy U_u^H U_d at (a, b, v) = (3, 5, 7) and (100, 1, 10) and (1, 100, 10):
for av, bv, vv in [(3, 5, 7), (100, 1, 10), (1, 100, 10)]:
    subs = {a: av, b: bv, v: vv}
    Gu_num = np.array(Gu.subs(subs).evalf(), dtype=np.complex128)
    Gd_num = np.array(Gd.subs(subs).evalf(), dtype=np.complex128)
    eu, Vu = np.linalg.eigh(Gu_num)
    ed, Vd = np.linalg.eigh(Gd_num)
    # Sort eigenvalues ascending -> masses m_1 <= m_2 <= m_3
    V_ckm_abs2 = np.abs(Vu.conj().T @ Vd)**2
    sin2_exact = float(sin_sq_delta.subs(subs).evalf())
    cos2_exact = float(cos_sq_delta.subs(subs).evalf())
    say(f"  At (a,b,v)=({av},{bv},{vv}):")
    say(f"    up masses:   {np.round(np.sqrt(np.maximum(eu, 0)), 5)}")
    say(f"    down masses: {np.round(np.sqrt(np.maximum(ed, 0)), 5)}")
    say(f"    exact sin^2(delta)={sin2_exact:.6f}, cos^2(delta)={cos2_exact:.6f}")
    say(f"    |V_CKM|^2 (rows=up sorted, cols=down sorted):\n      {np.round(V_ckm_abs2, 6).tolist()}")

# --- Part 2: 40x40 neutral table with Class C mirrors (1~2, 3~4) + mover / Higgs amounts ---
NEUT = sorted(
    [r for r in ROOTS if TL[r].kind in ('L', 'Lbar') and TL[r].charge == 0] +
    [r for r in ROOTS if cls(r) == 'mover'],
    key=lambda r: (TL[r].kind, places(r))
)
assert len(NEUT) == 40
L0_pair_list = sorted(L0.keys())  # 10 pairs

# Build the exact 40x40 bracket matrix as in M5 (E3: ad(Phi) on the 40 neutral states, B_{ij} = <[r_j, Phi], r_i> / coeff):
# Specifically in M5 (TheNeutralTable.lean): entry (i, j) for Phi = sum_{r in S} c_r E_r
# is nonzero when r_i + r_j + r_phi = 0 (or r_i = r_j + r_phi)! Let's check both Lbar0+L0 vs MOV+Lbar0:
# Wait: for r_i, r_j in NEUT, [Phi, E_{r_j}] has component eps(r_phi, r_j) along E_{r_i} iff r_i = r_j + r_phi (i.e. inner(r_j, r_phi) == -1)!
def neut_mat(phi):
    M = sp.zeros(40, 40)
    ni = {r: i for i, r in enumerate(NEUT)}
    for j, rj in enumerate(NEUT):
        for rphi, cphi in phi.items():
            if inner(rj, rphi) == -1:
                ri_vec = add(rj, rphi)
                if ri_vec in ni:
                    M[ni[ri_vec], j] += eps(rphi, rj) * cphi
    return M

# Also define the Z-operator / 10 L0-LB0 pair indices and Class C mirror actions on NEUT!
# Notice L0 and LB0 have opposite hypercharge Y, while MOV has Y = 0!
# What does Z see? Z = diag(T3 - Q*sin^2) couples to L0 <-> LB0 (10 conjugate pairs, total 20 states with Y = ±1/2)
# and DOES NOT couple to MOV (20 states with Y = 0, gauge singlet)!
a_sym, b_sym, v_sym = sp.symbols('a b v')
ma_sym, mb_sym, mv_sym = sp.symbols('ma mb mv')
#Wait: check M5's exact definition of the neutral matrix (let's read first 50 lines of sims/batch30/M5/emit_lean.py? No need! Let's check both Lbar0+L0 self-adjoint AND Lbar0+L0+MOV!)
phi_classC_higgs = {
    LB0[('1', '2')]: a_sym, L0[('1', '2')]: a_sym,
    LB0[('3', '4')]: b_sym, L0[('3', '4')]: b_sym,
    LB0[('1', 'X')]: v_sym, L0[('1', 'X')]: v_sym,
}
phi_classC_with_mov = dict(phi_classC_higgs)
phi_classC_with_mov[MOV[('1', '2')]] = ma_sym
phi_classC_with_mov[MOV[('2', '1')]] = -sgm(MOV[('1', '2')]) * ma_sym
phi_classC_with_mov[MOV[('3', '4')]] = mb_sym
phi_classC_with_mov[MOV[('4', '3')]] = -sgm(MOV[('3', '4')]) * mb_sym
phi_classC_with_mov[MOV[('1', 'X')]] = mv_sym
phi_classC_with_mov[MOV[('X', '1')]] = -sgm(MOV[('1', 'X')]) * mv_sym

# Test ranks numerically at prime values to be fast and exact over Q:
M40_h = neut_mat(phi_classC_higgs).subs({a_sym: 3, b_sym: 5, v_sym: 7})
M40_hm = neut_mat(phi_classC_with_mov).subs({a_sym: 3, b_sym: 5, v_sym: 7, ma_sym: 11, mb_sym: 13, mv_sym: 17})
M40_m12 = neut_mat(phi_classC_with_mov).subs({a_sym: 3, b_sym: 5, v_sym: 7, ma_sym: 11, mb_sym: 13, mv_sym: 0})

# Count how many of the 40 neutral states have zero mass, and how many L0/LB0 states stay massless!
L0_indices = [i for i, r in enumerate(NEUT) if TL[r].kind in ('L', 'Lbar')]
MOV_indices = [i for i, r in enumerate(NEUT) if cls(r) == 'mover']

say("\n=== Part 2: 40x40 Neutral Table under Class C amounts & mirrors ===")
for label, M40 in [
    ("Class C Higgs only (a=3 on 12, b=5 on 34, v=7 on 1X)", M40_h),
    ("Class C Higgs + mirror movers (ma=11 on 1>2, mb=13 on 3>4)", M40_m12),
    ("Class C Higgs + mirror + joining movers (mv=17 on 1>X)", M40_hm),
]:
    rk = M40.rank()
    null_basis = M40.nullspace()
    # Count pure-L0 null vectors and pure-MOV null vectors!
    M_on_L0 = M40[:, L0_indices]
    pure_L0_null = len(M_on_L0.nullspace())
    M_on_MOV = M40[:, MOV_indices]
    pure_MOV_null = len(M_on_MOV.nullspace())
    # Row-space / column-space projection of nullspace onto L0 (20 states with Y != 0, seen by Z):
    # Actually massive states seen by Z = rank of M40 restricted to L0? Wait: let's check both L0_proj_rk = rank(N_mat[:, L0_indices]) where N_mat has rows = nullspace vectors!
    if null_basis:
        N_mat = sp.Matrix([vec.T.tolist()[0] for vec in null_basis])
        l0_null_proj_rk = N_mat[:, L0_indices].rank()
    else:
        l0_null_proj_rk = 0
    say(f"  {label}:")
    say(f"    rank = {rk}/40, massless = {40 - rk} (pure_L0_null={pure_L0_null}, pure_MOV_null={pure_MOV_null}, L0_proj_in_null={l0_null_proj_rk})")
    # Check eigenvalues of (M40 * M40.T): how many are zero vs nonzero?
    ev = sp.Matrix(np.round(np.linalg.eigvalsh(np.array(M40.tolist(), dtype=float) @ np.array(M40.tolist(), dtype=float).T), 8)).tolist()
    n_zero = sum(1 for x in ev if abs(x[0]) < 1e-6)
    say(f"    singular values == 0 count: {n_zero}, nonzero singular values count: {40 - n_zero}")

# Also apply Class C mirrors (n12 on 1~2, n34 on 3~4) to the 40 neutral states!
def tits_mat_on_neut(beta):
    sb, nb = sgm(beta), neg(beta)
    ni = {r: i for i, r in enumerate(NEUT)}
    T = sp.zeros(40, 40)
    for j, g in enumerate(NEUT):
        ip = inner(g, beta)
        if ip == 0: c, w = 1, g
        elif abs(ip) == 2: c, w = -sb, neg(g)
        elif ip == -1: c, w = eps(beta, g), add(g, beta)
        else: c, w = -sb * eps(nb, g), add(g, nb)
        T[ni[w], j] = c
    return T

T12 = tits_mat_on_neut(MOV[('1', '2')])
T34 = tits_mat_on_neut(MOV[('3', '4')])
# Check commutation M40_h with T12 and T34, and sector projections under (1, ±i) eigenvalues of T12 and T34!
# Wait: T12^4 = I, T34^4 = I, T12 and T34 commute!
# Simultaneous (1, 1) sector of T12 and T34 on the 40 neutral states:
# Projectors: P1_12 = (I + T12 + T12^2 + T12^3)/4, etc.
I40 = sp.eye(40)
def proj_sector(T, lam):
    return (I40 + T/lam + T**2/lam**2 + T**3/lam**3) / 4

say("\nSimultaneous (T12, T34) sector dimensions on the 40 neutral states (20 Z-active L0/LB0 + 20 MOV):")
for l1 in [1, -1, sp.I, -sp.I]:
    for l2 in [1, -1, sp.I, -sp.I]:
        P = sp.simplify(proj_sector(T12, l1) * proj_sector(T34, l2))
        rk_tot = P.rank()
        if rk_tot > 0:
            rk_l0 = P[:, L0_indices].rank()
            # Sector mass matrix rank for Class C Higgs + movers:
            rk_mass_h = (P * M40_h * P).rank()
            rk_mass_hm = (P * M40_hm * P).rank()
            say(f"  sector ({l1}, {l2}): dim={rk_tot} (L0/LB0 span={rk_l0}), rank(Higgs)={rk_mass_h}, rank(Higgs+mov)={rk_mass_hm}")

# --- Part 3: Class C placements vs W^6 5-cycle on the ring of 5 ---
# Get W^6 action on MOV / Q to see exact 5-cycle on PN = ['1','2','3','4','X']:
W6 = np.linalg.matrix_power(tick.tick_matrix(), 6)
QU_all = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
# Note: W^6 sends each place p -> ? Check W^6 action on Q_p or MOV:
w6_perm = {}
for p in PN:
    # Find Q_p -> W^6 Q_p (up to sign? Wait: check which Q_q has W^6 * Q_p matching TL's generation!)
    qp = [r for r in QU_all if places(r)[0] == p][0]
    img = tuple(int(round(x)) for x in W6.dot(np.array(qp)))
    # If -img is in ROOTS, check places(img) or places(neg(img)):
    p_img = places(img if img in ROOTS else neg(img))
    w6_perm[p] = p_img[0]

cycle5 = ['1']
for _ in range(4):
    cycle5.append(w6_perm[cycle5[-1]])
pos5 = {p: i for i, p in enumerate(cycle5)}
say("\n=== Part 3: W^6 5-cycle and Class C placements on the ring of 5 ===")
say("W^6 permutation on places:", w6_perm)
say("5-cycle order:", " -> ".join(cycle5) + " -> " + cycle5[0])

def ring_type(pair):
    d = abs(pos5[pair[0]] - pos5[pair[1]]) % 5
    d = min(d, 5 - d)
    return "nbr(d=1)" if d == 1 else "non(d=2)"

all_pairs = list(itertools.combinations(PN, 2))
say("Neighbours (d=1):", [p for p in all_pairs if ring_type(p) == "nbr(d=1)"])
say("Non-neighbours (d=2):", [p for p in all_pairs if ring_type(p) == "non(d=2)"])

# Enumerate all 60 Class C configurations:
# Wait: 15 unordered pairs of disjoint mirrors {M1, M2}, 1 left place k; for each ordered choice of J={k, elem of M1} or {k, elem of M2} (4 choices per {M1, M2} -> 60 cases!).
# Classify by unordered {ring_type(M1), ring_type(M2)}, ring_type(which mirror J attaches to), and ring_type(J)!
classC_counts = Counter()
classC_detailed = Counter()
for i, M1 in enumerate(all_pairs):
    for M2 in all_pairs[i+1:]:
        if set(M1) & set(M2): continue
        k = (set(PN) - set(M1) - set(M2)).pop()
        for host, other in [(M1, M2), (M2, M1)]:
            for x in host:
                J = tuple(sorted((k, x), key=IDX.get))
                classC_counts[(ring_type(host), ring_type(other), ring_type(J))] += 1
                classC_detailed[(tuple(sorted((ring_type(M1), ring_type(M2)))), ring_type(J))] += 1

say("60 Class C cases by (J_host_mirror, other_mirror, J_type):")
for key, cnt in sorted(classC_counts.items()):
    say(f"  {key}: {cnt}")
say("60 Class C cases by (mirrors_set, J_type):")
for key, cnt in sorted(classC_detailed.items()):
    say(f"  {key}: {cnt}")

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(LOG) + "\n")
print("Wrote", os.path.join(HERE, "out.txt"))
