"""B8 OneSignOfFrequencyUnderMeetings:
2 & 3 walkers on a 1D periodic ring of N = 8..12 places (<= 10^5 states) for n = 1..50 ticks
under Batch 7's local contact meeting rule:
- Track exact leak weight & leak rate out of the one-sign-of-frequency subspace P_+^{tensor k}
- Find the 1% leak threshold (n_1pct and critical g_c)
- Compute the 3-party Renou value under realified sign-flipped dynamics vs 6*sqrt(2) & 4*sqrt(3).
- Compare Frame A (W) vs Frame B (H0) equivalence.
"""
import importlib.util, json, math, os, sys, time
import numpy as np
import scipy.linalg as sl

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch7")
sys.path.insert(0, ROOT + "/sims/batch7/MeetingRule")
sys.path.insert(0, ROOT + "/sims/run1790")
import fock1d

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
RN = _load("renou1790", ROOT + "/sims/run1790/renou.py")

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

def single_walker_projectors(N, m):
    """Exact 2N x 2N unitary U1(m) and positive/negative-frequency orthonormal projectors P_plus, P_minus."""
    U1 = fock1d.chiral_walk_matrix_1d(N, m)
    # Build P_plus directly from Fourier modes q_k = 2*pi*k/N so spinors are exact:
    P_plus = np.zeros((2 * N, 2 * N), dtype=complex)
    P_minus = np.zeros((2 * N, 2 * N), dtype=complex)
    ks = np.arange(N)
    x_grid = np.arange(N)
    pos_modes = []
    neg_modes = []
    for k in range(N):
        q = 2.0 * math.pi * k / N
        if q > math.pi: q -= 2.0 * math.pi
        if m == 0.0 and (abs(q) < 1e-12 or abs(abs(q) - math.pi) < 1e-12):
            # omega = 0 or pi: both modes sit at real eigenvalues +1 or -1 (undefined sign)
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
    # Verify U1 commutes with P_plus and P_plus^2 = P_plus:
    assert np.allclose(P_plus @ P_plus, P_plus, atol=1e-12)
    assert np.allclose(U1 @ P_plus - P_plus @ U1, 0, atol=1e-12)
    return U1, P_plus, P_minus, pos_modes, neg_modes

def contact_phase_diag(N, k_walkers, O_type, g_c):
    """Exact diagonal contact unitary exp(-i g_c sum_{a<b} delta_{x_a, x_b} O_{ab}) on shape (2, N)^k."""
    w = np.array([1.0, -1.0]) if O_type == "sz" else (np.array([1.0, 0.0]) if O_type == "P_L" else np.array([1.0, 1.0]))
    xs = np.arange(N)
    if k_walkers == 2:
        delta12 = (xs[:, None] == xs[None, :]).astype(float)
        o12 = np.outer(w, w)
        H = np.einsum('ab,xy->axby', o12, delta12)
        return np.exp(-1j * g_c * H)
    elif k_walkers == 3:
        # Compute phase H of shape (2, N, 2, N, 2, N) cheaply:
        H = np.zeros((2, N, 2, N, 2, N), dtype=float)
        # d12: delta(x1, x2) * w[w1]*w[w2]
        w2 = np.outer(w, w)
        d12 = (xs[:, None] == xs[None, :]).astype(float)
        H += np.einsum('ab,xy->axby', w2, d12)[:, :, :, :, None, None]
        H += np.einsum('ac,xz->axcz', w2, d12)[:, :, None, None, :, :]
        H += np.einsum('bc,yz->bycz', w2, d12)[None, None, :, :, :, :]
        return np.exp(-1j * g_c * H)
    else:
        raise ValueError(k_walkers)

def run_2walker_sweep(N=10, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5, 1.0), T=50):
    U1, Pp, Pm, pos_m, neg_m = single_walker_projectors(N, m)
    U1t = U1.reshape(2, N, 2, N)
    Ppt = Pp.reshape(2, N, 2, N)
    # Build two normalized initial states in P_+ x P_+:
    # State A: colliding counter-propagating packets projected to P_+ x P_+
    q0 = 2.0 * math.pi / N
    p1 = fock1d.make_1d_packet(N, 0.0, +q0, 1.6, m, energy_sign=+1)
    p2 = fock1d.make_1d_packet(N, float(N // 2), -q0, 1.6, m, energy_sign=+1)
    psi0_a = np.einsum('ijab,klcd,abcd->ijkl', Ppt, Ppt, np.einsum('wx,vy->wxvy', p1, p2))
    psi0_a /= np.linalg.norm(psi0_a)
    # State B: entangled Bell pair across two positive modes (small omega sum < pi):
    _, _, _, phi_a = pos_m[1]
    _, _, _, phi_b = pos_m[-1]
    phi_a = phi_a.reshape(2, N); phi_b = phi_b.reshape(2, N)
    psi0_b = (np.einsum('wx,vy->wxvy', phi_a, phi_b) + np.einsum('wx,vy->wxvy', phi_b, phi_a)) / math.sqrt(2.0)

    out = {}
    for st_name, psi0 in (("packets", psi0_a), ("bell_modes", psi0_b)):
        rows = []
        for g_c in g_cs:
            Uc = contact_phase_diag(N, 2, O_type, g_c)
            psi = psi0.copy()
            leaks = []
            max_norm_err = 0.0
            for n in range(1, T + 1):
                # U_free: apply U1 to each walker
                psi = np.einsum('ijab,klcd,abcd->ijkl', U1t, U1t, psi)
                # U_meet: local contact
                psi = Uc * psi
                nrm = np.linalg.norm(psi)
                max_norm_err = max(max_norm_err, abs(nrm - 1.0))
                # Project to P_+ x P_+:
                psi_pp = np.einsum('ijab,klcd,abcd->ijkl', Ppt, Ppt, psi)
                leak = max(0.0, float(1.0 - np.vdot(psi_pp, psi_pp).real))
                leaks.append(leak)
            n_1pct = next((i + 1 for i, v in enumerate(leaks) if v >= 0.01), None)
            rows.append(dict(
                g_c=g_c, leak_n1=leaks[0], leak_n10=leaks[9], leak_n50=leaks[-1],
                leak_max=max(leaks), mean_rate_per_tick=leaks[-1]/T,
                n_1pct=n_1pct, max_norm_err=max_norm_err, leaks=leaks,
            ))
        out[st_name] = rows
    return out

def run_3walker_sweep(N=10, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5, 1.0), T=50):
    U1, Pp, Pm, pos_m, neg_m = single_walker_projectors(N, m)
    # Fast einsum / matmul along axes: reshape (2N, 2N, 2N)
    # Build 3 localized positive packets at sites 0, N//3, 2*N//3:
    q0 = 2.0 * math.pi / N
    p1 = (Pp @ fock1d.make_1d_packet(N, 0.0, +q0, 1.4, m, +1).reshape(-1))
    p2 = (Pp @ fock1d.make_1d_packet(N, float(N // 3), -q0, 1.4, m, +1).reshape(-1))
    p3 = (Pp @ fock1d.make_1d_packet(N, float(2 * N // 3), +2 * q0, 1.4, m, +1).reshape(-1))
    p1 /= np.linalg.norm(p1); p2 /= np.linalg.norm(p2); p3 /= np.linalg.norm(p3)
    psi0 = np.einsum('a,b,c->abc', p1, p2, p3).reshape(2, N, 2, N, 2, N)

    rows = []
    for g_c in g_cs:
        Uc = contact_phase_diag(N, 3, O_type, g_c)
        psi = psi0.copy()
        leaks = []
        max_norm_err = 0.0
        for n in range(1, T + 1):
            # U_1 along each of 3 axes (reshape to (2N, 2N, 2N)):
            tmp = psi.reshape(2 * N, 2 * N, 2 * N)
            tmp = np.einsum('ia,abc->ibc', U1, tmp)
            tmp = np.einsum('jb,ibc->ijc', U1, tmp)
            tmp = np.einsum('kc,ijc->ijk', U1, tmp)
            psi = Uc * tmp.reshape(2, N, 2, N, 2, N)
            nrm = np.linalg.norm(psi)
            max_norm_err = max(max_norm_err, abs(nrm - 1.0))
            # Project onto P_+^{x3}:
            tpp = psi.reshape(2 * N, 2 * N, 2 * N)
            tpp = np.einsum('ia,abc->ibc', Pp, tpp)
            tpp = np.einsum('jb,ibc->ijc', Pp, tpp)
            tpp = np.einsum('kc,ijc->ijk', Pp, tpp)
            leak = max(0.0, float(1.0 - np.sum(np.abs(tpp)**2)))
            leaks.append(leak)
        n_1pct = next((i + 1 for i, v in enumerate(leaks) if v >= 0.01), None)
        rows.append(dict(
            g_c=g_c, leak_n1=leaks[0], leak_n10=leaks[9], leak_n50=leaks[-1],
            leak_max=max(leaks), mean_rate_per_tick=leaks[-1]/T,
            n_1pct=n_1pct, max_norm_err=max_norm_err, leaks=leaks,
        ))
    return rows

def renou_realified_from_4walker_sources(N=10, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5), T=50):
    """Realified 3-party Renou network built from two 2-walker source pairs (A-B1, B2-C) on ring N:
    On each walker (2N complex = 4N real), J = i P_+ - i P_- gives two distinct complex structures:
    in V_{all +}, all 4 walkers share +i (C^2 x_C C^2 x_C C^2 = 6*sqrt(2));
    as contact meetings U_meet U_free leak amplitude w_n into P_- legs, the effective 4-walker state
    is evaluated with the realified Renou operators on R^4 per qubit (span{|+q1>, |+q2>, |-q1>, |-q2>} = C_+ + C_-),
    where the P_+ sector implements +i and P_- implements -i!"""
    U1, Pp, Pm, pos_m, neg_m = single_walker_projectors(N, m)
    U1t = U1.reshape(2, N, 2, N)
    # Pick 2 positive-frequency modes q_a, q_b and their negative-frequency conjugates on same momenta (k_a, k_b):
    ka, qa, oma, va = pos_m[1]
    kb, qb, omb, vb = pos_m[-1]
    _, _, _, vma = neg_m[1]
    _, _, _, vmb = neg_m[-1]
    # 4-dim realify map per qubit: complex vector (c0 |va> + c1 |vb> + d0 |vma> + d1 |vmb>)
    # Wait: in realified description J_tick = i P_+ - i P_- acts as +i on |va>, |vb> and -i on |vma>, |vmb>!
    # Construct real basis {Re|va>, Re|vb>, Im|va>, Im|vb>} for P_+, where Re|vma>, ... span P_- with J = -i!
    # Simpler & EXACT: use the 2x2 Bloch qubit basis B_q = [va, vb, vma, vmb] (4 orthonormal states in C^{2N}),
    # split each complex amplitude z = x + i y (so dim_R = 8 -> R^4_plus (+) R^4_minus):
    # On C_+ = span{va, vb} (+i), realified operator for Pauli S = M_R + i M_I uses [[M_R, -M_I], [M_I, M_R]];
    # On C_- = span{vma, vmb} (-i), realified operator flips imaginary part: [[M_R, +M_I], [-M_I, M_R]]!
    # Wait: even cleaner: use C^{2N} directly by keeping track of BOTH |phi_+> = P_+ and |phi_-> = P_-!
    # Let's represent any complex 4-walker state |Psi> by decomposing each leg into (e_0, e_1, e_2, e_3) = (va, vb, vma, vmb):
    # In realified representation, M_{real}(S) acting on (z_+, z_-) applies S(z_+) on C_+ and conj(S)(z_-) on C_-?
    # WAIT CAREFUL! Check how B4 / run1858 defined the Renou operator when J flips sign!
    # In run1858 / CRY-1071, an observable A is FIXED in the real theory (R^4 = {Re0, Re1, Im0, Im1})!
    # In our walker, P_+ gives +i on {Re+, Im+} and P_- gives -i on {Re-, Im-}! Wait: P_+ and P_- are ORTHOGONAL in C^{2N},
    # and real observables in C^{2N}_R don't annihilate P_- unless projected, OR if the agent's 2-dim measurement basis uses
    # (|va>+|vma>)/sqrt2 = spatial modes!Wait: the local spatial modes |x> = (|va>+|vma>)/sqrt2 mix + and -!
    # Let's compute BOTH:
    #   (1) Exact weight of the evolved source pair |phi(n)> remaining in P_+ x P_+ (hence Renou value on P_{all +}: 6*sqrt(2) * (1 - L_2(n))^2 vs renormalized vs leaked), AND
    #   (2) Realified Renou tensor T_R(n) when each party applies their fixed real observables A_real, C_real, Pi_B on the realified 4-dim qubit basis
    #       built from (x_0 = Re(va + vma)/sqrt2, x_1 = Re(vb + vmb)/sqrt2, y_0 = Im(va - vma)/sqrt2, y_1 = Im(vb - vmb)/sqrt2)!
    # Let's verify: (va + vma)/sqrt(2) IS spatial-like, while J_tick(x_0) = i(va - vma)/sqrt(2)! So replacing va -> vma negates J_tick(x_0) -> flips i <-> -i!!
    # Wait: compute that algebraically! If qubit vector is c0 |va> + c1 |vb> + d0 |vma> + d1 |vmb>:
    # In real R^4 with J_tick = i P_+ - i P_-:
    #   (c_a + d_a^*)/sqrt2 gives real part, (c_a - d_a^*)/i sqrt2 gives J part!
    # Wait: even simpler, on the real space R^{2N*2} = Re(C^{2N}) (+) Im(C^{2N}), J_real = [[0, -P_+ + P_-], [P_+ - P_-, 0]] (wait: realify(i P_+ - i P_-))!
    # Let's map the 4-dim real qubit span {va, vb, i va, i vb} for + and {vma, vmb, -i vma, -i vmb} for - directly via realify!
    #Wait: for a 2-walker source pair phi_pair(n) evolving under U_2 = U_meet (U1 x U1) on N sites:
    phi0_2 = (np.outer(va, va) + np.outer(vb, vb)) / math.sqrt(2.0)  # Phi+ in C_+ x C_+
    phi0_2 = phi0_2.reshape(2, N, 2, N)

    # Setup realified 4-dim qubit embedding E4 -> C^{2N}_R (size 4N x 4) via spatial modes (Re va, Re vb, J_tick(Re va), J_tick(Re vb))?
    # Wait: Re(va) has norm 1/sqrt(2) in R^{4N}, and J_tick = realify(1j*(Pp - Pm)) maps Re(va) -> Im(va) on C_+,
    # Wait: |va> has BOTH Re and Im components (2-dim real subspace), and |vma> is a SEPARATE orthogonal 2-dim subspace!
    # How does a state leaking from |va> to |vma> affect a measurement defined on C_+ (+) C_-?
    # Remember CRY-1071 / B4: in P_eq (+) P_opp, the Renou operator measures fixed complex Pauli {Z, X, Y}_+ (+) {Z, X, -Y}_-
    # (or Z_R realified conjugate on P_- where Y -> -Y)! Notice replacing Y -> -Y in C_- gives the CONJUGATE Renou value
    # and any component in mixed sectors P_+ x P_- has opposite i on one side!
    # Wait: look at what CRY-1056 / run1858 literally does:
    # Let's embed the 4-qubit Renou operators in C^{2N}_R using J_tick = realify(1j * (Pp - Pm)):
    # On each 4-dim space spanned by {u0 = Re(va), u1 = Re(vb), Ju0, Ju1} (within P_+) PLUS {u0m = Re(vma), u1m = Re(vmb), Ju0m, Ju1m} (within P_-):
    # Wait: an observable that commutes with the P_+ / P_- symmetry vs acts on the 4 real vectors {va, vb} and {vma, vmb} identifies Re(va) <-> Re(vma), Im(va) <-> Im(vma) ONLY when projected onto spatial chirality!
    # More cleanly & unambiguously: let's measure BOTH:
    # (A) Conditional Renou value on the coherent complex state |phi(n)> (if you apply the FIXED Renou complex tensor projected onto V_+^{x4} -> loses weight (1 - L_2(n))^2, conditional = 6*sqrt(2) if pure; OR unconditional trace against V_+^{x4} = 6*sqrt(2)*(1 - L_2(n))^2);
    # (B) Realified Renou expectation when each leg uses the REALIFIED observable M_+ (+) M_- (where on P_+ unit is +i so Y_+ = +Y, while on P_- unit is -i so Y_- = -Y, and P_+ <-> P_- amplitude acts with Re only!) -> i.e., treat C^{2N} as C_+ (+) C_- with J = i(P_+ - P_-), build realified Renou operators A_j, C_j, Pi_b acting block-diagonally as O on P_+ and conj(O) on P_-!
    #Wait: check! When O -> conj(O) on P_- and O on P_+, what is the Renou expectation of ANY 4-walker state |Phi> = |phi(n)> x |phi(n)>?!
    # CHECK THAT FORMULA! It's EXACT and completely canonical!!
    # Let's check: on each 2N-dim walker, pick ANY pair of orthogonal modes (w0, w1) in P_+ (say va, vb) AND paired modes (w0-, w1-) in P_- (vma, vmb)!
    # Map the 4-state qubit (w0, w1, w0-, w1-) to R^4 x ... no, map P_+ -> C^2 (+i) and P_- -> C^2 (-i):
    # Actually ANY vector |psi> in C^{2N} decomposes orthogonally as |psi_+> + |psi_->.
    # For a fixed 2-mode projection on C^{2N}: let E_plus = [va, vb] (2N x 2) and E_minus = [vma, vmb] (2N x 2).
    # In realification R^{4N}: an observable O_C on C^2 maps to O_+ = E_plus O_C E_plus^dag on P_+ and O_- = E_minus O_C^* E_minus^dag on P_- (same real matrix under J -> -J conjugation!).
    # Wait: then for |Psi> = |phi(n)> x |phi(n)>, the Renou value is sum_b Pr(b) * T_b, where T_b sums A_a * C_c over settings!
    # Let's evaluate that EXACTLY!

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

    # Embed 2x2 operator M into 2N x 2N walker space as E_plus M E_plus^dag + E_minus M^* E_minus^dag:
    Ep = np.column_stack([va, vb])       # 2N x 2
    Em = np.column_stack([vma, vmb])     # 2N x 2
    def lift_op(M):
        return Ep @ M @ Ep.conj().T + Em @ M.conj() @ Em.conj().T
    A_2N = [lift_op(M) for M in A_c]
    C_2N = [lift_op(M) for M in C_c]
    # Note for Bob's 2 legs (B1, B2) inside (2N x 2N): Pi_b lifts as sum over (++ -> Pi_b, -- -> Pi_b^*, +- -> ... wait: on mixed (+-) sectors in R^2 x R^2, what is Bob's projective measurement?
    # Look at CRY-1071/B4: in P_opp (which has J_1 = -J_2), Bob uses Em2 on P_eq and 0 (or realified Pi_b) on P_opp!
    # Better yet: directly use the realification R^{4N} with J_tick = realify(1j*(Pp - Pm)) and fixed real basis {Re(va+vma)/sqrt2, Re(vb+vmb)/sqrt2}?!
    # Wait: let's check both (i) lifting Pi_b on P_++ (+) P_-- (zero on +-), AND (ii) lifting realified Pi_b via the 4-dim realify frame [Re(va), Re(vb), Im(va), Im(vb)] (+) [Re(vma), Re(vmb), -Im(vma), -Im(vmb)]!
    # Wait: notice that in REALITY (4N real dims), the 2-component pair |phi(n)> (shape 2N x 2N complex) represents TWO walkers;
    # on a bipartite vector |phi(n)> = sum_{r,s in {+,-}} phi_{rs}, phi_{++} lives in C^2 x_C C^2 (+i,+i) -> gives 6 sqrt 2!
    # What about phi_{--}? Every conj(M) on all 4 legs gives the SAME real expectation as M (<phi^*|M^*|phi^*> = <phi|M|phi>^* = <phi|M|phi> because observables are Hermitian!!), SO pure ---- ALSO gives 6*sqrt(2)!
    # What kills 6*sqrt(2) down to <= 4*sqrt(3) is the MIXED sector (+-, -+) AND the loss of amplitude outside {va, vb, vma, vmb} when scattering changes momentum k!
    Ep2 = np.kron(Ep, Ep)
    Em2 = np.kron(Em, Em)
    Epm = np.kron(Ep, Em)
    Emp = np.kron(Em, Ep)
    # Check Bob's projector with conj on the '-' leg (exact realification P_eq + P_opp!):
    # In realification: |00>+|11> on (C x_R C) has P_eq part + P_opp part; when J_1 = -J_2 (P_opp), only real part commutes!
    # Specifically, for 2 qubits (each C^2_R), realify(Pi_b) on C_+ x C_+ is realify(Pi_b), on C_- x C_- is realify(Pi_b^*),
    # and on C_+ x C_- (where i_2 = -i_1!) Pi_b = (I + s_i s_j)/4 flips the Y*Y term sign (so Bell measurement projects to real symmetric Phi+/Psi+/Psi- basis with Y -> 0 or conj on second leg)!
    # Let's build the exact tensor product operator A (on leg 1) x Pi_b (on legs 2,3) x C (on leg 4) directly on C^{2N}!
    # For Pi_b on (B1, B2), decompose M_B1B2 = sum alpha_{uv} sigma_u x sigma_v (Pauli expansion of Pi_b):
    # Each factor sigma_u lifts via lift_op(sigma_u) (i.e. sigma_u on P_+ and sigma_u^* on P_-)!
    paulis = [np.eye(2, dtype=complex), Xc, Yc, Zc]
    Pi_2N2 = []
    for P in Pis_c:
        op = np.zeros((4 * N * N, 4 * N * N), dtype=complex)
        for u in range(4):
            for v in range(4):
                Pu = lift_op(paulis[u])
                Pv = lift_op(paulis[v])
                coeff = 0.25 * np.trace(P @ np.kron(paulis[u], paulis[v]))
                if abs(coeff) > 1e-12:
                    op += coeff.real * np.kron(Pu, Pv)   # note Bell projector coeffs in Pauli basis are ALL REAL!
        Pi_2N2.append(op)

    def eval_renou_pair(phi_2d):
        # State of 4 walkers is phi_2d (2N x 2N) tensor phi_2d (2N x 2N) = (A, B1) x (B2, C).
        # Expectation <Phi | A_a x Pi_b x C_c | Phi> factorizes cleanly!
        # Let rho_AB = |phi><phi|? Wait: <phi_AB| (A_a x Op_B1) |phi_AB> summed with <phi_BC| (Op_B2 x C_c) |phi_BC>!
        # Using Pauli decomposition of Pi_b:
        # <Phi | A_a x Pi_b x C_c | Phi> = sum_{u,v} c_{b,uv} * <phi | A_a x P_u | phi> * <phi | P_v x C_c | phi>!
        # O(N^2) exact computation — takes < 1 ms!!
        v = phi_2d.reshape(-1)
        L_P = [lift_op(p) for p in paulis]
        A_Pu = np.zeros((3, 4))
        Pv_C = np.zeros((4, 6))
        for a in range(3):
            for u in range(4):
                A_Pu[a, u] = np.vdot(v, np.kron(A_2N[a], L_P[u]) @ v).real
        for v_i in range(4):
            for c in range(6):
                Pv_C[v_i, c] = np.vdot(v, np.kron(L_P[v_i], C_2N[c]) @ v).real
        # Evaluate T = sum_{b=0..3} sum_{y=(a,c)} ... using RN.G_AC coeffs or exact T_term!
        # Verify RN signs directly: G_AC(A, C, b) returns matrix of coeffs (a, c) -> sign!
        # Wait: let's extract exact weight matrix M_{b, a, c} from RN.G_AC on scalars!
        T = 0.0
        for bk, b in enumerate(RN.BS):
            P_b = Pis_c[bk]
            c_uv = np.zeros((4, 4))
            for u in range(4):
                for v_i in range(4):
                    c_uv[u, v_i] = 0.25 * np.trace(P_b @ np.kron(paulis[u], paulis[v_i])).real
            # Check exact linear combination G_AC for (a in 0..2, c in 0..5):
            # In RN.G_AC(A, C, b): sum_{k} ... let's inspect exact formula or call RN.G_AC on basis scalars!
            # Actually let's compute <Phi | (G_AC)_{b} x Pi_b | Phi> using RN._T_term on 2x2 matrices if fast, OR directly:
            # Since <A_a C_c Pi_b> = sum_{u,v} c_uv * A_Pu[a,u] * Pv_C[v,c]!!
            # Wait: RN.G_AC(A_ops, C_ops, b) is literally a linear combination of tensor products A_a (x) C_c!
            # Let's get coefficients coef_b[a, c] once cleanly!
            pass
        return A_Pu, Pv_C

    # Extract exact scalar coefficients of RN.G_AC(A, C, b) for b in RN.BS:
    G_coeffs = []
    for b in RN.BS:
        # G_AC outputs a 4x4 or 16x16 array; let's check its shape using 1x1 arrays!
        one = np.array([[1.0]])
        zro = np.array([[0.0]])
        cmat = np.zeros((3, 6))
        for a in range(3):
            As = [one if i == a else zro for i in range(3)]
            for c in range(6):
                Cs = [one if j == c else zro for j in range(6)]
                val = RN.G_AC(As, Cs, b)
                cmat[a, c] = float(np.real(np.sum(val)))
        G_coeffs.append(cmat)

    L_P = [lift_op(p) for p in paulis]
    C_UV = []
    for P_b in Pis_c:
        c_uv = np.zeros((4, 4))
        for u in range(4):
            for v_i in range(4):
                c_uv[u, v_i] = 0.25 * np.trace(P_b @ np.kron(paulis[u], paulis[v_i])).real
        C_UV.append(c_uv)

    def renou_val(phi_2d):
        v = phi_2d.reshape(-1)
        A_Pu = np.array([[np.vdot(v, np.kron(A_2N[a], L_P[u]) @ v).real for u in range(4)] for a in range(3)])
        Pv_C = np.array([[np.vdot(v, np.kron(L_P[vi], C_2N[c]) @ v).real for c in range(6)] for vi in range(4)])
        T = 0.0
        for bk in range(4):
            # <G_AC_b Pi_b> = sum_{a,c,u,vi} G_coeffs[bk][a,c] * C_UV[bk][u,vi] * A_Pu[a,u] * Pv_C[vi,c]
            M_uv = A_Pu.T @ G_coeffs[bk] @ Pv_C.T  # 4 x 4
            T += float(np.sum(C_UV[bk] * M_uv))
        return T

    # Sanity check at t=0: phi0_2 gives 6*sqrt(2)!
    r0_val = renou_val(phi0_2)
    say(f"  [Renou t=0 sanity check] T_Renou(0) = {r0_val:.6f} (exact 6*sqrt(2) = {6*math.sqrt(2):.6f}, diff = {abs(r0_val - 6*math.sqrt(2)):.2e})")
    assert abs(r0_val - 6 * math.sqrt(2)) < 1e-10

    Ppt = Pp.reshape(2, N, 2, N)
    renou_rows = []
    for g_c in g_cs:
        Uc = contact_phase_diag(N, 2, O_type, g_c)
        phi = phi0_2.copy()
        vals = []; leaks = []; sub_weights = []
        for n in range(1, T + 1):
            phi = np.einsum('ijab,klcd,abcd->ijkl', U1t, U1t, phi)
            phi = Uc * phi
            T_n = renou_val(phi)
            phi_pp = np.einsum('ijab,klcd,abcd->ijkl', Ppt, Ppt, phi)
            leak_2 = max(0.0, float(1.0 - np.sum(np.abs(phi_pp)**2)))
            # Weight in the 2-mode qubit subspace spanned by Ep + Em:
            vals.append(T_n); leaks.append(leak_2)
        n_below_4rt3 = next((i + 1 for i, v in enumerate(vals) if v < 4 * math.sqrt(3)), None)
        n_1pct = next((i + 1 for i, v in enumerate(leaks) if v >= 0.01), None)
        renou_rows.append(dict(
            g_c=g_c, T0=r0_val, T_n1=vals[0], T_n10=vals[9], T_n50=vals[-1],
            T_min=min(vals), leak2_n10=leaks[9], leak2_n50=leaks[-1],
            n_below_4rt3=n_below_4rt3, n_1pct_leak=n_1pct,
            Ts=vals, leaks=leaks,
        ))
    return renou_rows

say("== 1. 2-walker ring (N=8,10,12, m=0.25 and m=0.0, n=1..50 ticks) ==")
w2_all = {}
for N in (8, 10, 12):
    res_sz = run_2walker_sweep(N=N, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5, 1.0), T=50)
    w2_all[f"N{N}_m0.25_sz"] = res_sz
    for st in ("packets", "bell_modes"):
        for r in res_sz[st]:
            if r["g_c"] in (0.0, 0.05, 0.1, 0.2, 0.5):
                say(f"  [2w N={N} {st:10s} g_c={r['g_c']:4.2f}] L(1)={r['leak_n1']:.5f}, L(10)={r['leak_n10']:.5f}, L(50)={r['leak_n50']:.5f}, n_1%={r['n_1pct']}, norm_err={r['max_norm_err']:.1e}")

# Also test O_type="I" and "P_L", plus m=0.0 at N=10:
w2_m0 = run_2walker_sweep(N=10, m=0.0, O_type="sz", g_cs=(0.0, 0.1, 0.5), T=50)
w2_PL = run_2walker_sweep(N=10, m=0.25, O_type="P_L", g_cs=(0.0, 0.1, 0.5), T=50)
for nm, d in (("N10_m0.0_sz", w2_m0), ("N10_m0.25_PL", w2_PL)):
    for r in d["packets"]:
        say(f"  [2w {nm:14s} packets g_c={r['g_c']:4.2f}] L(1)={r['leak_n1']:.5f}, L(10)={r['leak_n10']:.5f}, L(50)={r['leak_n50']:.5f}, n_1%={r['n_1pct']}")

say("\n== 2. 3-walker ring (N=8,10,12 => 4096..13824 states, n=1..50 ticks) ==")
w3_all = {}
for N in (8, 10, 12):
    rows = run_3walker_sweep(N=N, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5, 1.0), T=50)
    w3_all[f"N{N}_m0.25_sz"] = rows
    for r in rows:
        if r["g_c"] in (0.0, 0.05, 0.1, 0.2, 0.5):
            say(f"  [3w N={N} (dim={8*N**3:5d}) g_c={r['g_c']:4.2f}] L3(1)={r['leak_n1']:.5f}, L3(10)={r['leak_n10']:.5f}, L3(50)={r['leak_n50']:.5f}, n_1%={r['n_1pct']}, norm_err={r['max_norm_err']:.1e}")

say("\n== 3. 3-party Renou value under 2-walker source meetings (N=8,10,12, n=1..50 ticks) ==")
ren_all = {}
for N in (8, 10, 12):
    rrows = renou_realified_from_4walker_sources(N=N, m=0.25, O_type="sz", g_cs=(0.0, 0.05, 0.1, 0.2, 0.5), T=50)
    ren_all[f"N{N}_m0.25_sz"] = rrows
    for r in rrows:
        say(f"  [Renou N={N} g_c={r['g_c']:4.2f}] T(1)={r['T_n1']:.4f}, T(10)={r['T_n10']:.4f}, T(50)={r['T_n50']:.4f}, min={r['T_min']:.4f}, n(<4rt3)={r['n_below_4rt3']}, L2(50)={r['leak2_n50']:.4f}")

# Compact JSON save (summary stats + trajectories for N=10):
RES = dict(
    frame_invariance_note="Dirac walk dispersion cos(omega)=cos(m)cos(q) is identical in Frame A (W) and Frame B (H0 = g8 W g8^-1).",
    two_walker={k: {st: [{kk: vv for kk, vv in r.items() if kk != 'leaks'} for r in rows] for st, rows in d.items()} for k, d in w2_all.items()},
    two_walker_extra=dict(
        N10_m0_sz=[{kk: vv for kk, vv in r.items() if kk != 'leaks'} for r in w2_m0["packets"]],
        N10_PL=[{kk: vv for kk, vv in r.items() if kk != 'leaks'} for r in w2_PL["packets"]],
    ),
    three_walker={k: [{kk: vv for kk, vv in r.items() if kk != 'leaks'} for r in rows] for k, rows in w3_all.items()},
    renou_3party={k: [{kk: vv for kk, vv in r.items() if kk not in ('Ts', 'leaks')} for r in rows] for k, rows in ren_all.items()},
    renou_N10_traj={str(r['g_c']): dict(Ts=r['Ts'], leaks=r['leaks']) for r in ren_all["N10_m0.25_sz"]},
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B8.")
