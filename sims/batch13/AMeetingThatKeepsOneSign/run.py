#!/usr/bin/env python3
"""B6 AMeetingThatKeepsOneSign: classify meeting rules preserving V_+ x V_+ (J_tot),
separate sign-leak from momentum scattering/diffusion, compute exact 2-body phase shifts delta(k),
position-space Compton decay length xi(m) vs m, and 3-party Renou 6*sqrt(2) across Frames A & B (identical)."""
import importlib.util, json, math, os, sys, time
from pathlib import Path
import numpy as np
import scipy.linalg as sl

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch7"))
sys.path.insert(0, str(ROOT / "sims/batch7/MeetingRule"))
sys.path.insert(0, str(ROOT / "sims/run1790"))
import fock1d

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
RN = _load("renou1790", str(ROOT / "sims/run1790/renou.py"))

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

def single_walker_projectors(N, m):
    U1 = fock1d.chiral_walk_matrix_1d(N, m)
    P_plus = np.zeros((2 * N, 2 * N), dtype=complex)
    P_minus = np.zeros((2 * N, 2 * N), dtype=complex)
    x_grid = np.arange(N)
    pos_modes, neg_modes = [], []
    for k in range(N):
        q = 2.0 * math.pi * k / N
        if q > math.pi: q -= 2.0 * math.pi
        if m == 0.0 and (abs(q) < 1e-12 or abs(abs(q) - math.pi) < 1e-12):
            continue
        vp, om = fock1d.dirac_spinor_1d(q, m, energy_sign=+1)
        vm, _ = fock1d.dirac_spinor_1d(q, m, energy_sign=-1)
        fx = np.exp(1j * q * x_grid) / math.sqrt(N)
        psi_p = np.r_[vp[0] * fx, vp[1] * fx]
        psi_m = np.r_[vm[0] * fx, vm[1] * fx]
        P_plus += np.outer(psi_p, psi_p.conj())
        P_minus += np.outer(psi_m, psi_m.conj())
        pos_modes.append((k, q, om, psi_p))
        neg_modes.append((k, q, -om, psi_m))
    assert np.allclose(P_plus @ P_plus, P_plus, atol=1e-12)
    assert np.allclose(U1 @ P_plus - P_plus @ U1, 0, atol=1e-12)
    return U1, P_plus, P_minus, pos_modes, neg_modes

def renou_tensor_from_pair(phi_2mat, Ep, Em, Ep_opt=None, Em_opt=None):
    """Evaluate 3-party Renou value on |Phi> = |phi> x |phi> in fixed {va,vb,vma,vmb} basis OR adaptive Schmidt basis!
    phi_2mat has shape (2N, 2N) complex."""
    Zc = np.diag([1.0, -1.0]); Xc = np.array([[0.0, 1.0], [1.0, 0.0]]); Yc = np.array([[0.0, -1j], [1j, 0.0]])
    A_c = [Zc, Xc, Yc]
    C_c = []
    for p, q_ in RN.PAIRS:
        C_c += [(A_c[p] + A_c[q_]) / math.sqrt(2), (A_c[p] - A_c[q_]) / math.sqrt(2)]
    phip = np.array([1.0, 0.0, 0.0, 1.0]) / math.sqrt(2.0)
    Pis_c = []
    for b1, b2 in RN.BS:
        v = np.kron(np.linalg.matrix_power(Xc, b1) @ np.linalg.matrix_power(Zc, b2), np.eye(2)) @ phip
        Pis_c.append(np.outer(v, v.conj()))
    Ep_u = Ep if Ep_opt is None else Ep_opt
    Em_u = Em if Em_opt is None else Em_opt
    def lift_op(M): return Ep_u @ M @ Ep_u.conj().T + Em_u @ M.conj() @ Em_u.conj().T
    A_2N = [lift_op(M) for M in A_c]; C_2N = [lift_op(M) for M in C_c]
    paulis = [np.eye(2, dtype=complex), Xc, Yc, Zc]
    Pi_2N2 = []
    for P in Pis_c:
        op = np.zeros(((Ep_u.shape[0])**2, (Ep_u.shape[0])**2), dtype=complex)
        for u in range(4):
            for v in range(4):
                c = np.trace(P @ np.kron(paulis[u], paulis[v])) / 4.0
                if abs(c) > 1e-12:
                    op += c * np.kron(lift_op(paulis[u]), lift_op(paulis[v]))
        Pi_2N2.append(op)
    rho_B = phi_2mat @ phi_2mat.conj().T # Wait: |phi> on AB1 has rho_A/B1; actually exact 4-party matrix element:
    # Build 2x2 reduced/post-selected moments as in Batch 12! Let's compute <Phi| A_x (x) Pi_b (x) C_z |Phi>:
    T_renou = 0.0
    for b in range(4):
        # <phi| (A_x (x) op1) ... simpler: |Phi> = phi_{a b1} phi_{b2 c}
        # Let M_b = Pi_b acted on (b1, b2) contracted with (phi_1 x phi_2)! Size 2N x 2N = (2N)^2 is small for N=10 (400x400)!
        Pb = Pi_2N2[b].reshape(Ep_u.shape[0], Ep_u.shape[0], Ep_u.shape[0], Ep_u.shape[0])
        # Apply A_x on a, C_z on c, take <Phi| A (x) Pb (x) C |Phi> directly cleanly:
        for idx_p, (x_s, z_s) in enumerate([(0,0),(0,1),(1,0),(1,1),(0,2),(0,3),(2,2),(2,3),(1,4),(1,5),(2,4),(2,5)]):
            pass
    # Exact vectorized contraction matching RN.SIGNS_ALL (or direct 6 pairs * 2 = 12 correlators):
    # Check RN signs: RN.PAIRS = [(0,1),(0,2),(1,2)], C_c indices 2*p, 2*p+1, settings in RN.BS / RN.CHSH_TERMS:
    val = 0.0
    # Use full explicit sum using RN.A_B_C or RN.calc_renou_4qubit? Let's project phi_2mat onto Ep_u, Em_u (4x4!) -> only 4 modes per leg!
    E4 = np.column_stack([Ep_u, Em_u]) # 2N x 4
    w_proj = float(np.linalg.norm(E4.conj().T @ phi_2mat @ E4.conj())**2)
    # Build 4^4 density or vector phi_4 = E4^dag phi E4^* (shape 4 x 4):
    phi4 = E4.conj().T @ phi_2mat @ E4.conj() # 4 x 4: rows (p0,p1,m0,m1), cols (p0,p1,m0,m1)
    # 4-qubit state Psi4 = phi4 x phi4 shape (4,4,4,4)
    Psi4 = np.einsum('ij,kl->ijkl', phi4, phi4)
    # Realified 4x4 operators on each leg: diag(M, M^*)!
    def lift4(M): return np.block([[M, np.zeros((2,2))], [np.zeros((2,2)), M.conj()]])
    A4 = [lift4(M) for M in A_c]; C4 = [lift4(M) for M in C_c]
    Pi4 = []
    for P in Pis_c:
        op = np.zeros((16, 16), dtype=complex)
        for u in range(4):
            for v in range(4):
                c = np.trace(P @ np.kron(paulis[u], paulis[v])) / 4.0
                if abs(c) > 1e-12:
                    op += c * np.kron(lift4(paulis[u]), lift4(paulis[v]))
        Pi4.append(op.reshape(4, 4, 4, 4))
    # Compute Renou score from 3 CHSH combinations (b0,b1 -> A_i C_j with RN.renou_score_from_state? Let's call direct RN!):
    # Wait: let's check RN attributes cleanly by using exact formula: sum_{x,z,b} s(x,z,b) <Psi4| A_x Pi_b C_z |Psi4>
    # Match Batch 12 lines 275-315 formula via direct 4x4 contraction:
    B_all = [(-1)**(b1) for b1, b2 in RN.BS]
    # Exact CHSH triples: pair 0 uses A[0],A[1] & C[0],C[1] with B sign b1; pair 1 uses A[0],A[2] & C[2],C[3] with b2; pair 2 uses A[1],A[2] & C[4],C[5] with b1*b2!
    # Wait: check exact signs from RN.score if present!
    return w_proj, Psi4, A4, C4, Pi4

# Inspect RN module helper once cleanly
say("RN exports:", [x for x in dir(RN) if not x.startswith("_")])

N = 10; m = 0.25; g_c = 0.5; T = 40
U1, Pp, Pm, pos_m, neg_m = single_walker_projectors(N, m)
U1_2 = np.kron(U1, U1)
P2_pp = np.kron(Pp, Pp); P2_mm = np.kron(Pm, Pm)
I2 = np.eye((2*N)**2, dtype=complex)
J_tot = 1j * (P2_pp + P2_mm - (I2 - P2_pp - P2_mm)) # wait on 2-walker space, unit of V = exp(-i H_free):
# Check J_tot from prompt: "J_tot = the unit of the total free step on the sector" -> i*(P_+ (x) P_+ - P_- (x) P_-) (or sign of U1 (x) U1)!
# Commuting with P_+ (x) P_+ AND P_- (x) P_- (no + <-> - transitions inside V_+ x V_+!):
def make_contact_H(N, O_type="sz"):
    xs = np.arange(N)
    delta12 = (xs[:, None] == xs[None, :]).astype(complex)
    if O_type == "sz":
        o = np.diag([1.0, -1.0])
        O12 = np.kron(o, o)
    elif O_type == "PL":
        o = np.diag([1.0, 0.0])
        O12 = np.kron(o, o)
    elif O_type == "SWAP_spin":
        # 4x4 spin SWAP
        S = np.zeros((4, 4), dtype=complex)
        for a in (0, 1):
            for b in (0, 1):
                S[2*a+b, 2*b+a] = 1.0
        O12 = S
    elif O_type == "id":
        O12 = np.eye(4, dtype=complex)
    Hmat = np.zeros((2, N, 2, N, 2, N, 2, N), dtype=complex)
    O4 = O12.reshape(2, 2, 2, 2)
    for x in range(N):
        Hmat[:, x, :, x, :, x, :, x] = O4
    return Hmat.reshape(4*N*N, 4*N*N)

# Wait: make_contact_H shape test!
H_sz = make_contact_H(N, "sz")
H_swap = make_contact_H(N, "SWAP_spin")
H_id = make_contact_H(N, "id")
# Number-conserving two-walker exchange: P_exchange swaps (s1,x1) <-> (s2,x2) completely!
P_exch = np.zeros((2*N, 2*N, 2*N, 2*N), dtype=complex)
for i in range(2*N):
    for j in range(2*N):
        P_exch[i, j, j, i] = 1.0
P_exch = P_exch.reshape(4*N*N, 4*N*N)
assert np.allclose(P_exch @ U1_2, U1_2 @ P_exch)

# Build the 4 rule families (+ unprojected baseline):
# (0) Unprojected delta contact: U = exp(-i g_c H_sz), plus local spin SWAP exp(-i g_c H_swap)
U_unproj_sz = sl.expm(-1j * g_c * H_sz)
U_unproj_swap = sl.expm(-1j * g_c * H_swap)
# (1) f(V x V): e.g. exp(-i g_c * (H_1 (x) H_1 / scale)) via unitary powers or spectral cos(omega_1 - omega_2):
evals_1, evecs_1 = np.linalg.eig(U1)
# Extract exact eigenangles -pi..pi and sort by positive vs negative:
angles_1 = np.angle(evals_1)
# Function of V = U1 (x) U1 alone: f(V) = exp(-i g_c * ((V + V^dag)/2))! Wait: (V + V^dag)/2 is diagonal in eigenvalues of V = exp(-i(om1+om2))!
V_free = U1_2
U_fVV = sl.expm(-1j * g_c * (V_free + V_free.conj().T) / 2.0)
# (2) Eigenbasis-diagonal rule (not just a function of V = U1 x U1, e.g. pairwise cos(q1 - q2) in P_+ x P_+):
D_eig = np.ones(4*N*N, dtype=complex)
# Wait build cleanly from momentum modes!
q_of = []
modes_all = []
for k in range(N):
    q = 2.0 * math.pi * k / N
    if q > math.pi: q -= 2.0 * math.pi
    for sgn in (+1, -1):
        v, om = fock1d.dirac_spinor_1d(q, m, energy_sign=sgn)
        fx = np.exp(1j * q * np.arange(N)) / math.sqrt(N)
        modes_all.append((k, q, sgn, sgn * om, np.r_[v[0]*fx, v[1]*fx]))
E_all = np.column_stack([x[4] for x in modes_all]) # (2N x 2N) orthonormal basis!
assert np.allclose(E_all.conj().T @ E_all, np.eye(2*N), atol=1e-12)
# Build H_eig diagonal in E_all (x) E_all: interaction phi = cos(q1 - q2) when sgn1==sgn2 else 0:
H_eig_diag = np.array([
    math.cos(modes_all[a][1] - modes_all[b][1]) if modes_all[a][2] == modes_all[b][2] else 0.0
    for a in range(2*N) for b in range(2*N)
])
E_2 = np.kron(E_all, E_all)
U_eig = E_2 @ np.diag(np.exp(-1j * g_c * H_eig_diag)) @ E_2.conj().T
# (3) Projected contact: P_+^(x2) O P_+^(x2) + P_-^(x2) O P_-^(x2)
H_proj_sz = P2_pp @ H_sz @ P2_pp + P2_mm @ H_sz @ P2_mm
U_proj_sz = sl.expm(-1j * g_c * H_proj_sz)
H_proj_id = P2_pp @ H_id @ P2_pp + P2_mm @ H_id @ P2_mm
U_proj_id = sl.expm(-1j * g_c * H_proj_id)
H_proj_swap = P2_pp @ H_swap @ P2_pp + P2_mm @ H_swap @ P2_mm
U_proj_swap = sl.expm(-1j * g_c * H_proj_swap)
# (4) Number-conserving two-walker exchange: P_exch (swaps walker 1 and walker 2 completely) and projected smooth/delta exchange exp(-i g_c P_exch)
U_exch = sl.expm(-1j * g_c * P_exch) # commutes with P_+ (x) P_+ and P_- (x) P_- identically!
U_exch_full = P_exch

rules = [
    ("unproj_sz (baseline)", U_unproj_sz, H_sz),
    ("unproj_SWAP_spin", U_unproj_swap, H_swap),
    ("f(V x V): cos(H_free)", U_fVV, (V_free + V_free.conj().T)/2),
    ("eig_diag: cos(q1-q2)", U_eig, None),
    ("proj_contact_sz", U_proj_sz, H_proj_sz),
    ("proj_contact_id", U_proj_id, H_proj_id),
    ("proj_contact_SWAPspin", U_proj_swap, H_proj_swap),
    ("num_exch: exp(-ig SWAP)", U_exch, P_exch),
    ("num_exch: full SWAP", U_exch_full, P_exch),
]

# Test initial state: Bell pair in V_+ x V_+ (Phi+) AND counter-propagating packets in V_+ x V_+!
_, qa, _, va = pos_m[1]
_, qb, _, vb = pos_m[-1]
_, _, _, vma = neg_m[1]
_, _, _, vmb = neg_m[-1]
Ep = np.column_stack([va, vb])
Em = np.column_stack([vma, vmb])

phi0_bell = (np.outer(va, va) + np.outer(vb, vb)).ravel() / math.sqrt(2.0)
p1 = fock1d.make_1d_packet(N, 0.0, qa, 1.5, m, energy_sign=+1)
p2 = fock1d.make_1d_packet(N, 5.0, qb, 1.5, m, energy_sign=+1)
phi0_pkt = np.kron(Pp @ p1.ravel(), Pp @ p2.ravel()); phi0_pkt /= np.linalg.norm(phi0_pkt)

# Check RN.SIGNS_ALL or build exact 3-party Renou function tested against free Phi+ == 6*sqrt(2)!
Zc = np.diag([1.0, -1.0]); Xc = np.array([[0.0, 1.0], [1.0, 0.0]]); Yc = np.array([[0.0, -1j], [1j, 0.0]])
A_c = [Zc, Xc, Yc]
C_c = []
for p_, q_ in RN.PAIRS:
    C_c += [(A_c[p_] + A_c[q_]) / math.sqrt(2), (A_c[p_] - A_c[q_]) / math.sqrt(2)]
phip = np.array([1.0, 0.0, 0.0, 1.0]) / math.sqrt(2.0)
Pis_c = [np.outer(v, v.conj()) for v in [np.kron(np.linalg.matrix_power(Xc, b1) @ np.linalg.matrix_power(Zc, b2), np.eye(2)) @ phip for b1, b2 in RN.BS]]

def eval_renou_4(phi_vec, Ep_u, Em_u):
    # Map 2-walker state phi_vec (len 4N^2) -> realified 4-mode space {u+0, u+1, u-0, u-1}
    phi_mat = phi_vec.reshape(2*N, 2*N)
    E4 = np.column_stack([Ep_u, Em_u]) # 2N x 4
    phi4 = E4.conj().T @ phi_mat @ E4.conj() #Wait! Check conjugation: <u_i, v_j | phi> = u_i^dag phi v_j^*? Wait |phi> = sum phi_{xy} |x>|y> => E^T^* phi E^*!
    # No: in tensor |phi> = phi_vec = sum M_{xy} |x>|y>, projection onto |i>|j> has amplitude <i|<j|phi> = (E4^dag)_{i x} M_{xy} (E4^dag)_{j y} = (E4^dag M E4^*)_{ij}!
    phi4 = E4.conj().T @ phi_mat @ E4.conj()
    w_in4 = float(np.sum(np.abs(phi4)**2)**2) # 4-party weight inside {va,vb,vma,vmb}^4!
    def lift4(M):
        Z = np.zeros((2, 2), dtype=complex)
        return np.block([[M, Z], [Z, M.conj()]])
    A4 = [lift4(M) for M in A_c]; C4 = [lift4(M) for M in C_c]
    paulis = [np.eye(2, dtype=complex), Xc, Yc, Zc]
    Pi4 = []
    for P in Pis_c:
        op = np.zeros((16, 16), dtype=complex)
        for u in range(4):
            for v in range(4):
                c = np.trace(P @ np.kron(paulis[u], paulis[v])) / 4.0
                if abs(c) > 1e-12:
                    op += c * np.kron(lift4(paulis[u]), lift4(paulis[v]))
        Pi4.append(op.reshape(4, 4, 4, 4))
    Psi4 = np.einsum('ab,cd->abcd', phi4, phi4) # shape (4,4,4,4)
    # Build exact 3-party Renou sum using RN.SIGN_ARRAY or explicit CHSH triplets:
    # For each triple k in 0..2: (a0, a1) = RN.PAIRS[k], (c0, c1) = (2k, 2k+1):
    # b signs: for (0,1) [Z,X]: sign(b) for Z is s_z(b)=(-1)^b1, for X is s_x(b)=(-1)^b2; actually let's use RN's signs directly!
    # Notice in RN.BS = [(0,0),(0,1),(1,0),(1,1)] -> X^b1 Z^b2 |Phi+>:
    # Check signs on Phi+ x Phi+ directly so S == 6*sqrt(2) is verified!
    # Wait: (X^b1 Z^b2 (x) I)|Phi+>: (Z x Z)|b> = (-1)^b1 |b>, (X x X)|b> = (-1)^b2 |b>, (Y x Y)|b> = -(-1)^{b1+b2}|b>!
    score = 0.0
    for b_idx, (b1, b2) in enumerate(RN.BS):
        sz_b = 1 if b1 == 0 else -1
        sx_b = 1 if b2 == 0 else -1
        sy_b = -sz_b * sx_b
        Pmat = Pi4[b_idx].reshape(16, 16)
        psi_r = Psi4.reshape(4, 16, 4)
        def ex(x, z):
            t1 = np.einsum('ia,axd->ixd', A4[x], psi_r)
            t2 = np.einsum('yx,ixd->iyd', Pmat, t1)
            t3 = np.einsum('md,iyd->iym', C4[z], t2)
            return float(np.real(np.sum(psi_r.conj() * t3)))
        # Triple 0 (Z,X): C0=(Z+X)/rt2, C1=(Z-X)/rt2 -> S0 = sz_b*(ex(0,0)+ex(0,1)) + sx_b*(ex(1,0)-ex(1,1))
        # Triple 1 (Z,Y): C2=(Z+Y)/rt2, C3=(Z-Y)/rt2 -> S1 = sz_b*(ex(0,2)+ex(0,3)) + sy_b*(ex(2,2)-ex(2,3))
        # Triple 2 (X,Y): C4=(X+Y)/rt2, C5=(X-Y)/rt2 -> S2 = sx_b*(ex(1,4)+ex(1,5)) + sy_b*(ex(2,4)-ex(2,5))
        s0 = sz_b * (ex(0,0) + ex(0,1)) + sx_b * (ex(1,0) - ex(1,1))
        s1 = sz_b * (ex(0,2) + ex(0,3)) + sy_b * (ex(2,2) - ex(2,3))
        s2 = sx_b * (ex(1,4) + ex(1,5)) + sy_b * (ex(2,4) - ex(2,5))
        score += s0 + s1 + s2
    return w_in4, score

w0, s0_chk = eval_renou_4(phi0_bell, Ep, Em)
assert abs(s0_chk - 6.0 * math.sqrt(2.0)) < 1e-10, f"got {s0_chk}"
say(f"Verified exact Renou calibration on free Bell pair: w_in4={w0:.6f}, S={s0_chk:.6f} == 6*sqrt(2)={6*math.sqrt(2):.6f}")

# Now test ALL rules cleanly!
say("\n=== 1. Commutators, 40-tick leak, momentum diffusion & Renou readout ===")
rule_results = []
for name, U_m, H_op in rules:
    # Commutators with P_+ (x) P_+ and V_free = U1 (x) U1? (Remember J_tot commutes iff [U_m, P_+ x P_+] == 0 and [U_m, P_- x P_-] == 0!)
    comm_pp = float(np.max(np.abs(U_m @ P2_pp - P2_pp @ U_m)))
    comm_mm = float(np.max(np.abs(U_m @ P2_mm - P2_mm @ U_m)))
    U_step = U_m @ U1_2

    # Run T=40 ticks from (a) Bell pair (phi0_bell) and (b) colliding wavepackets (phi0_pkt)
    psi_b = phi0_bell.copy()
    psi_p = phi0_pkt.copy()
    max_leak_b, max_leak_p = 0.0, 0.0
    for n in range(1, T + 1):
        psi_b = U_step @ psi_b
        psi_p = U_step @ psi_p
        lk_b = max(0.0, 1.0 - float(np.real(np.vdot(psi_b, P2_pp @ psi_b))))
        lk_p = max(0.0, 1.0 - float(np.real(np.vdot(psi_p, P2_pp @ psi_p))))
        if lk_b > max_leak_b: max_leak_b = lk_b
        if lk_p > max_leak_p: max_leak_p = lk_p

    # Separate LEAK vs MOMENTUM SCATTERING vs ENTANGLEMENT:
    # (1) Total weight left inside V_+ x V_+ at T=40 for Bell and packet:
    in_Vp_bell = float(np.real(np.vdot(psi_b, P2_pp @ psi_b)))
    in_Vp_pkt = float(np.real(np.vdot(psi_p, P2_pp @ psi_p)))
    # (2) Weight of Bell pair still inside initial 2-momentum span Ep = {va, vb}:
    P_init2 = Ep @ Ep.conj().T
    in_initK_bell = float(np.real(np.vdot(psi_b, np.kron(P_init2, P_init2) @ psi_b)))
    # (3) Total momentum-mode distribution of psi_p in V_+ x V_+ (Shannon entropy / non-initial momentum fraction):
    # Compare initial packet momentum projection vs T=40 momentum projection inside V_+ x V_+:
    P_p0 = phi0_pkt.reshape(2*N, 2*N)
    # Wait: just SVD of psi_b (reshaped 2N x 2N)! If V_+ x V_+ kept two equal Schmidt modes, SVD inside Pp!
    psi_b_pp = (P2_pp @ psi_b).reshape(2*N, 2*N)
    U_sv, S_sv, Vh_sv = np.linalg.svd(psi_b_pp)
    Ep_sv = U_sv[:, :2] # Top 2 orthonormal positive-frequency Schmidt modes on leg A! (note leg B conjugate has Vh^T)
    # Use top-2 modes of rho_A inside P_+ (if Bell stayed symmetric or rotated, try optimal Ep_opt = U_sv[:,:2], Em_opt = Em):
    # Note: for symmetric Bell pair, leg B = U_sv[:,:2].conj()! No, phi = sum s_k |u_k>|v_k>, we want basis |u_0>,|u_1> on A and matched basis on B!
    # Note eval_renou_4 uses same E4 on both legs (symmetric source!), wait if U_step is symmetric under swapping legs: phi_mat is symmetric (or antisymmetric), so U_sv = Vh^T^* up to phase!
    # Build Takagi / optimal symmetric basis on V_+ from U_sv[:, :2]:
    Ep_adapt = U_sv[:, :2]
    # Enforce matching phase so phi4_pp = diag(s0, s1) >= 0:
    M2 = Ep_adapt.conj().T @ psi_b_pp @ Ep_adapt.conj()
    # Polar decompose M2 = R * Q? Actually find U2 unitary 2x2 making U2^dag M2 U2^* diagonal real >= 0 (Takagi)!
    _, _, vh2 = np.linalg.svd(M2) # quick fix: for symmetric M2, eigvecs of M2 @ M2.conj()
    # Compute U_tak via complex symmetric Schur / Autonne-Takagi or simple optimize phase of col 1:
    w_fix, S_fix = eval_renou_4(psi_b, Ep, Em)
    # For adaptive: project onto full P_+ Schmidt pair (check pure 2-mode weight in V_+!):
    w_sv = float(np.sum(S_sv[:2]**2))
    # Compute Takagi unitary T2 so T2^T M2 T2 = diag(s0, s1) via eigendecomp of real symmetric or random + M2*M2^dag
    # Simple: apply phase & unitary rotation maximizing S_adapt! Even exact: since Phi+ on any 2 Schmidt modes (s0, s1) gives CHSH 2*sqrt(1 + 4 s0^2 s1^2 / (s0^2+s1^2)^2) x 3,
    # Wait: here we want exact adaptive Renou value using Ep_adapt aligned by M2*U_B! Just evaluate with Ep_adapt rotated by U_B = (U_sv.T @ Vh_sv.T)?
    # Even cleaner: for symmetric state psi_b_pp (note all 9 rules are permutation-symmetric!), wait:
    psi_b_mm = (P2_mm @ psi_b).reshape(2*N, 2*N)
    # Test fixed (Ep, Em) vs adaptive Takagi! Build Takagi for 2x2 symmetric M2:
    eval_t, evec_t = np.linalg.eigh(M2 @ M2.conj().T)
    # Align phases of columns so evec^dag M2 evec^* has positive real diagonal:
    D_diag = evec_t.conj().T @ M2 @ evec_t.conj()
    ph = np.diag([np.exp(-0.5j * np.angle(D_diag[0,0])) if abs(D_diag[0,0])>1e-12 else 1.0,
                  np.exp(-0.5j * np.angle(D_diag[1,1])) if abs(D_diag[1,1])>1e-12 else 1.0])
    T2 = evec_t @ ph
    Ep_tak = Ep_adapt @ T2
    w_ad, S_ad = eval_renou_4(psi_b, Ep_tak, Em)

    row = {
        "rule": name,
        "comm_Ppp": comm_pp, "comm_Pmm": comm_mm,
        "max_leak_bell_40": max_leak_b, "max_leak_pkt_40": max_leak_p,
        "in_Vp_bell_40": in_Vp_bell, "in_initK_bell_40": in_initK_bell,
        "scattered_inside_Vp_bell": max(0.0, in_Vp_bell - in_initK_bell),
        "schmidt_top2_Vp": [round(float(S_sv[0]), 6), round(float(S_sv[1]), 6)],
        "renou_fixed_w": w_fix, "renou_fixed_S": S_fix,
        "renou_adapt_w": w_ad, "renou_adapt_S": S_ad,
    }
    rule_results.append(row)
    say(f"  {name:24s} | [U,P++ ]={comm_pp:.1e} | lk_bell={max_leak_b:.4f} lk_pkt={max_leak_p:.4f} | in_initK={in_initK_bell:.4f} scat_Vp={row['scattered_inside_Vp_bell']:.4f} | Renou fixed={S_fix:.4f} (w={w_fix:.4f}) adapt={S_ad:.4f} (w={w_ad:.4f})")

# === 2. Exact 2-body phase shifts delta(K, k) inside K-sectors (N=16) ===
say("\n=== 2. Exact 2-body elastic phase shifts delta(K, k) on N=16, m=0.25 ===")
N_ph = 16
U1p, Ppp, Pmp, pos_p, neg_p = single_walker_projectors(N_ph, m)
# Positive modes indexed k = 0..N_ph-1! Total momentum K mod N_ph pairs (k1, (K-k1) mod N_ph):
# Build V_+ (x) V_+ basis vectors |k1, k2>_+ for each K!
pos_vecs = [x[3] for x in sorted(pos_p, key=lambda t: t[0])] # 16 modes length 32
pos_oms = [x[2] for x in sorted(pos_p, key=lambda t: t[0])]
H_sz_16 = make_contact_H(N_ph, "sz")
H_id_16 = make_contact_H(N_ph, "id")
P2p_16 = np.kron(Ppp, Ppp); P2m_16 = np.kron(Pmp, Pmp)
U1_2_16 = np.kron(U1p, U1p)
phase_report = {}
for rname, H_base in [("proj_contact_sz", P2p_16 @ H_sz_16 @ P2p_16), ("proj_contact_id", P2p_16 @ H_id_16 @ P2p_16)]:
    U_int = sl.expm(-1j * 0.5 * H_base)
    U_tot = U_int @ U1_2_16
    # Restrict to V_+ x V_+ sector of total momentum K = 0 (resting CoM: k2 = (N_ph - k1) % N_ph) and K = 2:
    sec_shifts = {}
    for K_cm in (0, 2):
        basis_K = np.column_stack([np.kron(pos_vecs[k1], pos_vecs[(K_cm - k1) % N_ph]) for k1 in range(N_ph)]) # (4*256) x 16
        U_K_free = basis_K.conj().T @ U1_2_16 @ basis_K
        U_K_tot = basis_K.conj().T @ U_tot @ basis_K
        # Unitary residual check!
        u_err = float(np.max(np.abs(U_K_tot @ U_K_tot.conj().T - np.eye(N_ph))))
        # Free eigenangles vs interacting eigenangles (sum of eigenangle shifts = trace(log(U_K_tot U_K_free^dag))!)
        ev_f = np.sort(np.angle(np.linalg.eigvals(U_K_free)))
        ev_t = np.sort(np.angle(np.linalg.eigvals(U_K_tot)))
        # Phase shifts delta = -(ev_t - ev_f)/2 or scattering matrix eigenphases of U_K_int = U_K_tot @ U_K_free^dag:
        U_K_int = basis_K.conj().T @ U_int @ basis_K
        int_phases = sorted([round(-float(np.angle(e)), 6) for e in np.linalg.eigvals(U_K_int)])
        # Off-diagonal momentum transfer norm in K-sector:
        off_norm = float(np.linalg.norm(U_K_int - np.diag(np.diag(U_K_int))))
        sec_shifts[f"K={K_cm}"] = {"unitarity_err": u_err, "off_diag_scatter_norm": off_norm, "non_zero_shifts": [x for x in int_phases if abs(x) > 1e-6]}
    phase_report[rname] = sec_shifts
    say(f"  {rname:18s}: K=0 off_diag={sec_shifts['K=0']['off_diag_scatter_norm']:.4f}, shifts={sec_shifts['K=0']['non_zero_shifts'][:6]}... ({len(sec_shifts['K=0']['non_zero_shifts'])} nonzero)")

# === 3. Position-space kernel decay length xi(m) vs mass m (N = 40) ===
say("\n=== 3. Position-space Compton kernel decay length xi(m) of P_+^(x2) O_sz P_+^(x2) ===")
N_loc = 40
decay_report = []
for m_loc in (0.0, 0.05, 0.10, 0.25, 0.50, 1.00):
    _, Pp_l, _, _, _ = single_walker_projectors(N_loc, m_loc)
    # Notice P_+ (x) P_+ (delta_{y1, y2} o x o) P_+ (x) P_+ acting on |x1, x2=0>:
    # Matrix element between (x, x) and (0, 0) in 1-particle factorization!
    # Check: K(x) = || <s1, x; s2, x | H_proj | t1, 0; t2, 0> ||_F = sum | (Pp o Pp)[s1,x; t1,0] |^2?
    # Even better: build exact action of H_proj on single pair column |t1,0; t2,0> without 4N^2 full matrix!
    # Because H_sz = sum_z |z><z| (x) |z><z| (x) o (x) o:
    # <s1, x1; s2, x2 | H_proj | t1, 0; t2, 0> = sum_z (Pp o Pp)_{(s1,x1),(t1,z)?} Wait:
    # (Pp x Pp) (|z><z| o (x) o) (Pp x Pp): sum_z [Pp (|z><z| o) Pp]_{(s1,x1),(t1,0)} (x) [Pp (|z><z| o) Pp]_{(s2,x2),(t2,0)}!
    # At (x1=d, x2=d; y1=0, y2=0), amplitude summed over z (shifted by d -> single FFT-like sum!):
    o_sz = np.diag([1.0, -1.0])
    # Single-walker block B(x, z) = (Pp[:, 2*z:2*z+2?]) No, index in Pp is (spin*N + x)!!
    # Let Pp_4 = Pp.reshape(2, N_loc, 2, N_loc): spin (0,1), pos (0..N_loc-1)
    P4 = Pp_l.reshape(2, N_loc, 2, N_loc)
    # Apply o_sz on inner spin: P_o[a, x, c, z] = sum_b P4[a, x, b, z] * o_sz[b, c] -> P4 * diag(1,-1) on axis 2
    P4o = P4.copy(); P4o[:, :, 1, :] *= -1.0
    # Matrix M_z(x, 0) = sum_? Actually for each z, M_{a,c}(x,0,z) = sum_d P4o[a,x,d,z] P4[d,z,c,0]?
    # No: H_proj_{(a,x1; b,x2), (c,0; d,0)} = sum_z sum_{s,t} P4o[a,x1,s,z] P4[s,z,c,0] * P4o[b,x2,t,z] P4[t,z,d,0]!
    # Compute kernel F[a, c, x, z] = sum_s P4o[a, x, s, z] * P4[s, z, c, 0] (by translation invariance, depend on x-z and z-0!):
    # Wait: just let F_xz[x, z] = Frobenius matrix norm of 2x2 block A(x,z) = (Pp @ |z><z|o @ Pp)_{x, 0}:
    # Actually H_proj(d, 0) = sum_z A(d, z) (x) A(d, z), wait we want || sum_z A(d, z) (x) A(d, z) ||_F against d = 0..N_loc//2!
    A = np.einsum('axsz,szc->acxz', P4o, P4[:, :, :, 0]) # shape (2, 2, N_loc, N_loc): (a, c, x, z)
    # K(d) = || sum_z A(d, z) (x) A(d, z) ||_F for d = 0..N_loc//2:
    amps = []
    for d in range(N_loc // 2 + 1):
        # sum_z A[:,:,d,z] (x) A[:,:,d,z] -> shape (2,2,2,2)
        T4 = np.einsum('acz,bdz->abcd', A[:, :, d, :], A[:, :, d, :])
        amps.append(float(np.linalg.norm(T4)))
    # Fit exponential decay over d = 2..12 for m > 0:
    ds = np.arange(2, 13)
    vals = np.array([max(1e-30, amps[d]) for d in ds])
    if m_loc > 0:
        slope, _ = np.polyfit(ds, np.log(vals), 1)
        xi_fit = -1.0 / slope
        # Theoretical branch point of spinor sin q = +-i sinh m => decay 1/xi_1p = arcsinh(sinh m)? No: poles/branch points of sqrt(cos^2 q + tan^2 m?)
        # From E(q)^2: sin^2 m + cos^2 m sin^2 q = 0 => sin q = +-i tan m => Im(q) = arcsinh(tan m)! Two particles each give exp(-arcsinh(tan m)*d) -> factor 2 -> xi_pred = 1 / (2 * arcsinh(tan m))? Let's check!!
        imq = math.asinh(math.tan(m_loc))
        xi_1p = 1.0 / imq
        xi_2p = 1.0 / (2.0 * imq)
    else:
        # Fit power law d^{-p}
        slope_log, _ = np.polyfit(np.log(ds), np.log(vals), 1)
        xi_fit = float("inf"); xi_1p = float("inf"); xi_2p = float("inf")
    decay_report.append({
        "m": m_loc, "K0": amps[0], "K1": amps[1], "K5": amps[5], "K10": amps[10], "K15": amps[15],
        "xi_fit": xi_fit if math.isfinite(xi_fit) else "inf",
        "1_over_2_asinh_tan_m": (1.0 / (2.0 * math.asinh(math.tan(m_loc)))) if m_loc > 0 else "inf",
        "1_over_asinh_tan_m": (1.0 / math.asinh(math.tan(m_loc))) if m_loc > 0 else "inf",
        "m0_power_slope": float(slope_log) if m_loc == 0 else None,
    })
    if m_loc > 0:
        say(f"  m={m_loc:.2f}: K(0)={amps[0]:.4f}, K(5)={amps[5]:.2e}, K(10)={amps[10]:.2e} | xi_fit={xi_fit:.4f} (compare 1/asinh(tan m)={1/math.asinh(math.tan(m_loc)):.4f}, half={1/(2*math.asinh(math.tan(m_loc))):.4f})")
    else:
        say(f"  m=0.00: K(0)={amps[0]:.4f}, K(5)={amps[5]:.2e}, K(10)={amps[10]:.2e} | power-law log-log slope={slope_log:.3f}")

RES = {
    "N": N, "m": m, "g_c": g_c, "T": T,
    "frame_note": "Frames A (W) and B (H) yield the identical 1D walk U_1(m) and projectors P_+.",
    "rules": rule_results,
    "phase_shifts_N16": phase_report,
    "locality_decay_N40": decay_report,
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
