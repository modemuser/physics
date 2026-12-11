"""B6: TheStepIsUnique (sims/batch17/TheStepIsUnique/run.py)

Exact parameterisation & uniqueness test for unitaries on (link x hand) at a place:
  (i) commute with the lattice's cubic point group O_h (on 8 links x 2 hands = 16 wires),
  (ii) move one BCC link (+-1/2, +-1/2, +-1/2) per step,
  (iii) satisfy the Dirac mass shell cos w = cos m cos phi(k),
  (iv) are Lorentz isotropic to O(|k|^2).
Reports exact commutant/solution-set dimensions stage by stage, both for general
O_h-equivariant 1-link coins C in U(2)^4 AND on the walk's lagged pair (U_L, U_R').
"""
import sys
sys.dont_write_bytecode = True

import itertools
import json
import math
import os
import numpy as np
import sympy as sp

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT + "/sims/run1887")
from walk import rebuild_Pi_T1, swapW, Mm, UL, UR, URlag, S8

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


def build_Oh_on_links():
    """The 8 BCC links s in {-1, +1}^3 and all 48 signed permutation matrices of O_h."""
    corners = [(sx, sy, sz) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
    c_idx = {c: i for i, c in enumerate(corners)}
    Oh_mats = []
    Oh_3d = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            R3 = np.zeros((3, 3), dtype=int)
            for a in range(3):
                R3[a, perm[a]] = signs[a]
            P8 = np.zeros((8, 8), dtype=int)
            for i, c in enumerate(corners):
                nc = tuple(int(signs[a] * c[perm[a]]) for a in range(3))
                P8[c_idx[nc], i] = 1
            Oh_mats.append(P8)
            Oh_3d.append(R3)
    assert len(Oh_mats) == 48
    return corners, Oh_mats, Oh_3d


def nullspace_dim(mats):
    if not mats:
        return 0
    sv = np.linalg.svd(np.vstack(mats), compute_uv=False)
    return int(np.sum(sv < 1e-8)), sv


def main():
    RES = {}
    rng = np.random.default_rng(20261205)
    Pi, T1 = rebuild_Pi_T1(rng)
    X16 = swapW(T1)
    corners, Oh8, Oh3 = build_Oh_on_links()
    say("=== B6: TheStepIsUnique ===")

    # 1. Stage (i): O_h commutant on 8 links and on 16 = (8 links x 2 hands)
    say("\n1. Stage (i): Point group O_h (48 elements) commutant on 8 wires & 16 wires:")
    # Exact character / irrep decomposition of 8-dim corner permutation rep of O_h
    traces = [int(np.trace(M)) for M in Oh8]
    # Irreps of O_h on {+-1}^3: A1g(1), T2g(3), A2u(1), T1u(3)
    # Explicit orthonormal basis Q8 whose columns are O_h irreps:
    v_a1g = np.ones((8, 1)) / math.sqrt(8)
    C_arr = np.array(corners, dtype=float)  # (8, 3)
    # T1u: x, y, z; A2u: x*y*z; T2g: xy, yz, zx
    v_t1u = C_arr / math.sqrt(8)
    v_a2u = (C_arr[:, 0] * C_arr[:, 1] * C_arr[:, 2])[:, None] / math.sqrt(8)
    v_t2g = np.column_stack([
        C_arr[:, 0] * C_arr[:, 1],
        C_arr[:, 1] * C_arr[:, 2],
        C_arr[:, 2] * C_arr[:, 0],
    ]) / math.sqrt(8)
    Q8 = np.hstack([v_a1g, v_t2g, v_t1u, v_a2u])
    assert np.max(np.abs(Q8.T @ Q8 - np.eye(8))) < 1e-13

    # Verify Q8 block-diagonalises all 48 O_h matrices into (1, 3, 3, 1):
    block_err = 0.0
    for M in Oh8:
        B = Q8.T @ M @ Q8
        mask = np.ones((8, 8), dtype=bool)
        for sl in (slice(0, 1), slice(1, 4), slice(4, 7), slice(7, 8)):
            mask[sl, sl] = False
        block_err = max(block_err, float(np.max(np.abs(B[mask]))))

    # Linear commutant dimension via SVD for 8x8 and 16x16 (with P_R = I_8 on R or parity-flipped -I):
    I8 = np.eye(8, dtype=complex)
    I16 = np.eye(16, dtype=complex)
    comm8_eqs = [np.kron(M.T, I8) - np.kron(I8, M) for M in Oh8]
    dim8, _ = nullspace_dim(comm8_eqs)
    comm16_same_eqs = [np.kron(np.kron(np.eye(2), M).T, I16) - np.kron(I16, np.kron(np.eye(2), M)) for M in Oh8]
    dim16_same, _ = nullspace_dim(comm16_same_eqs)
    # Also check O_h on L, T_1 P T_1^T on R (actual walk wire basis):
    # First check what O_h subgroup preserves UL(k) equivariantly: M U_L(R3^{-1} k) M^{-1} = U_L(k)!
    kk_list = [rng.normal(size=3) * 0.7 for _ in range(6)]
    oh_equiv_8 = []
    for M8, R3 in zip(Oh8, Oh3):
        # Solve K UL(k) - UL(R3 k) K = 0
        eqs = [np.kron(UL(kv).T, I8) - np.kron(I8, UL(R3 @ kv)) for kv in kk_list]
        d_k, _ = nullspace_dim(eqs)
        oh_equiv_8.append((int(round(np.linalg.det(R3))), d_k))
    n_equiv_walk = sum(1 for _, d in oh_equiv_8 if d > 0)
    say(f"  O_h irreps on 8 links: 1 + 3 + 3 + 1 (A1g + T2g + T1u + A2u), block-diag residual = {block_err:.2e}")
    say(f"  Exact O_h commutant dim on 8 wires (complex) = {dim8} (= 1^2+1^2+1^2+1^2 = 4)")
    say(f"  Exact O_h commutant dim on 16 wires (complex) = {dim16_same} (= 4 blocks of 2x2 => 16 complex / 16 real U(2)^4 unitaries)")
    say(f"  O_h equivariance of Weyl block U_L(k) alone: {n_equiv_walk}/48 elements of O_h intertwine U_L(k) -> U_L(R k)!")
    RES["stage_i"] = {
        "dim8_complex": dim8,
        "dim16_complex": dim16_same,
        "unitary_real_dim_U2_4": 16,
        "walk_UL_Oh_equiv_count": n_equiv_walk,
    }

    # 2. Stage (ii) & (iii): General O_h-equivariant 1-link step U(k) = C (S(k) (+) S(-k)^s)
    # Here S(k) = diag_{c in {+-1}^3} exp(i c.k / 2) moves amplitude 1 BCC link.
    # For any C in U(2)^4 (diag in the 4 O_h irreps Q8), test BOTH:
    #   Choice s = -1: D(k) = diag(S(k), S(-k))  [L moves forward along s, R backward along s]
    #   Choice s = +1: D(k) = diag(S(k), S(k))
    say("\n2. Stages (ii)-(iv) on 1-link BCC shift S(k) = diag(exp(i s.k/2)) with C in U(2)^4 (16 real dims):")
    def S_links(kv):
        return np.diag([np.exp(0.5j * (c[0]*kv[0] + c[1]*kv[1] + c[2]*kv[2])) for c in corners])

    # Symbolic Fourier expansion of U(k) = C D(k) on A1g, T2g, T1u, A2u!
    # Notice: in Q8 basis, S(k) has diagonal/off-diagonal blocks among {A1g, T2g, T1u, A2u}:
    # Let phi = cos(kx/2)cos(ky/2)cos(kz/2). Notice Tr(S(k)) = 8 cos phi(k)!
    # Check characteristic polynomial of U(k) = C D(k) symbolically in SymPy for C = blkdiag_irrep(U_A1, U_T2, U_T1, U_A2):
    # Even cleaner: let C_ir = 2x2 unitary in block ir in {0(A1g), 1(T2g), 2(T1u), 3(A2u)}.
    # Compute exact Tr(U(k)) at arbitrary k using Q8!
    # Notice at k = (0,0,0), S(0) = I_8, so U(0) = C, whose eigenvalues must be {e^{+im}, e^{-im}} (or e^{+-im}, +-1, ...)
    # to have mass shell cos w(0) = cos m!
    # Test: if U(k) has 16 eigenvalues whose cos(w) include cos m cos phi(k) across ALL k:
    # Specifically, optimize / solve polynomial equations for C in U(2)^4 so every eigenphase satisfies:
    #   (cos w)^2 = cos^2 m * (prod cos(k_a/2))^2  OR  at least 8 bands satisfy cos w = +- cos m cos phi(k)
    #   AND 8 bands flat/other (like walk.py)!
    # Let's test via exact multi-start Levenberg-Marquardt / BFGS on U(2)^4 (16 params) at random m=0.4!
    from scipy.optimize import minimize

    def unpack_U2_4(params):
        # 4 matrices in U(2): each parameterized by 4 real angles (alpha, beta, gamma, delta)
        # U = e^{i alpha} [[e^{i beta} cos th, e^{i gamma} sin th], [-e^{-i gamma} sin th, e^{-i beta} cos th]]
        blocks = []
        for idx in range(4):
            a, b, g, th = params[4 * idx : 4 * (idx + 1)]
            U2 = np.exp(1j * a) * np.array([
                [np.exp(1j * b) * math.cos(th), np.exp(1j * g) * math.sin(th)],
                [-np.exp(-1j * g) * math.sin(th), np.exp(-1j * b) * math.cos(th)],
            ], dtype=complex)
            blocks.append(U2)
        # Assemble in 16x16 Q8(+)Q8 basis then transform back to link basis
        dims_ir = [1, 3, 3, 1]
        C16_ir = np.zeros((16, 16), dtype=complex)
        off = 0
        for U2, d_ir in zip(blocks, dims_ir):
            # Tensor U2 with I_{d_ir}:
            for a_i in range(2):
                for b_i in range(2):
                    r0 = a_i * 8 + off
                    c0 = b_i * 8 + off
                    C16_ir[r0 : r0 + d_ir, c0 : c0 + d_ir] = U2[a_i, b_i] * np.eye(d_ir)
            off += d_ir
        Q16 = np.block([[Q8, np.zeros((8, 8))], [np.zeros((8, 8)), Q8]])
        return Q16 @ C16_ir @ Q16.T

    k_samples = [
        np.array([0.0, 0.0, 0.0]),
        np.array([0.4, 0.0, 0.0]),
        np.array([0.3, 0.5, 0.7]),
        np.array([0.9, 0.2, 1.1]),
        np.array([1.2, 0.8, 0.4]),
    ]
    m0 = 0.4
    for sign_R in (-1, +1):
        def shell_loss(p, target_mult=4):
            Cmat = unpack_U2_4(p)
            loss = 0.0
            for kv in k_samples:
                D = np.block([[S_links(kv), np.zeros((8, 8))], [np.zeros((8, 8)), S_links(sign_R * kv)]])
                U = Cmat @ D
                ev = np.linalg.eigvals(U)
                cos_w = np.real(ev)  # unitary => Re(e^{iw}) = cos(w)!
                cphi = math.cos(kv[0]/2) * math.cos(kv[1]/2) * math.cos(kv[2]/2)
                tgt = math.cos(m0) * cphi
                # Check if at least `target_mult` bands have cos(w) == +tgt and `target_mult` have -tgt (or all 8 pairs +-tgt)
                d_pos = np.sort(np.abs(cos_w - tgt))[:target_mult]
                d_neg = np.sort(np.abs(cos_w + tgt))[:target_mult]
                loss += float(np.sum(d_pos ** 2) + np.sum(d_neg ** 2))
            return loss

        best_4 = 1e9
        best_2 = 1e9
        best_p4 = None
        for seed in range(6):
            p0 = rng.uniform(-math.pi, math.pi, size=16)
            res4 = minimize(lambda p: shell_loss(p, 4), p0, method="BFGS", options={"gtol": 1e-8, "maxiter": 120})
            if res4.fun < best_4:
                best_4 = float(res4.fun)
                best_p4 = res4.x
            res2 = minimize(lambda p: shell_loss(p, 2), p0, method="BFGS", options={"gtol": 1e-8, "maxiter": 120})
            if res2.fun < best_2:
                best_2 = float(res2.fun)
        say(f"  Symm 1-link step D = diag(S(k), S({sign_R:+d}k)), C in U(2)^4: min mass-shell loss (4+4 Dirac bands) = {best_4:.3e}; (2+2 bands) = {best_2:.3e}")
        RES[f"symm_1link_sign{sign_R}"] = {"loss_4bands": best_4, "loss_2bands": best_2}

    # Check explicitly why symmetric U(2)^4 S_links(k) gives isotropic 2-band / 4-band solution OR obstruction!
    # Wait: check the 2x2 eigenvalues of U_2(k) when diagonal in A1g..A2u? Look at what best_4/best_2 found if < 1e-6!
    if best_4 < 1e-8 and best_p4 is not None:
        say("  NOTE: symmetric 1-link step FOUND a U(2)^4 solution — checking bands & Lorentz isotropy!")

    # 3. Now test the Walk commutant & uniqueness on (L, R') = (U_L(k), U_R'(k)):
    # Parametrise ANY 16x16 unitary coupling M(m) acting on D_walk(k) = diag(U_L(k), U_R'(k))
    # Stage (i') commutant of symmetry on walk wires (cubic 3D axes / parity):
    # Note from Batch 16 B9: the 3-axis permutation subgroup & sign flips on (L, R'):
    # Which elements of O_h commute with D_walk(k) equiv. R_3? Test explicitly on M * D_walk(k)!
    say("\n3. Stage-by-stage uniqueness on walk kinetic block (exponential O_h-symmetric vs fixed-order):")
    from scipy.linalg import expm as sp_expm
    def nm(A): return float(np.linalg.norm(A))
    def qmul_loc(p, q):
        a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
        return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
    E4_loc = np.eye(4)
    L_q = [np.array([qmul_loc(E4_loc[:, a+1], E4_loc[:, j]) for j in range(4)]).T for a in range(3)]
    R_q = [np.array([qmul_loc(E4_loc[:, j], E4_loc[:, a+1]) for j in range(4)]).T for a in range(3)]
    Rev8 = np.kron(np.array([[0.0, 1.0], [1.0, 0.0]]), E4_loc)
    S8_loc = np.ones((8, 8)) / 4.0 - I8
    def V_exp(kv, G):
        H = -(kv[0] * G[0] + kv[1] * G[1] + kv[2] * G[2]) / 2.0
        E = sp_expm(H)
        return Rev8 @ np.block([[E, np.zeros((4, 4))], [np.zeros((4, 4)), E]]) @ S8_loc
    def U0_exp(kv):
        Z8 = np.zeros((8, 8))
        VLk = V_exp(kv, L_q)
        VRlagk = S8_loc @ V_exp(kv, R_q) @ S8_loc
        return np.block([[VLk, Z8], [Z8, VRlagk]])
    def D_walk(kv):
        return np.block([[UL(kv), np.zeros((8, 8))], [np.zeros((8, 8)), URlag(kv)]])

    err_p_exp = max(nm(X16 @ U0_exp(kv) @ X16 - U0_exp(-kv)) for kv in k_samples[:4])
    err_p_ord = max(nm(X16 @ D_walk(kv) @ X16 - D_walk(-kv)) for kv in k_samples[:4])
    say(f"  Parity X16 D(k) X16 = D(-k) err: U0_exp = {err_p_exp:.2e}, D_walk(ord012) = {err_p_ord:.2e}")

    # Stage (i)-(ii) on U0_exp: build all 48 O_h unitary intertwiners commuting with X16 (and without)
    k_probes = [rng.normal(size=3) * 0.6 for _ in range(5)]
    def find_intertwiners_16(R3, fn, with_x16=False):
        eqs = [np.kron(I16, X16.T) - np.kron(X16, I16)] if with_x16 else []
        for kv in k_probes:
            A = fn(kv); B = fn(R3 @ kv)
            eqs.append(np.kron(A.T, I16) - np.kron(I16, B))
        M_eq = np.vstack(eqs)
        # Fast exact nullspace via M^H M (256 x 256) eigh:
        evals, evecs = np.linalg.eigh(M_eq.conj().T @ M_eq)
        dim = int(np.sum(evals < 1e-12))
        return [evecs[:, idx].reshape(16, 16, order="F") for idx in range(dim)]

    _, dim_exp_comm = len(k_probes), len(find_intertwiners_16(np.eye(3), U0_exp, False))
    oh_unitaries = []; oh_X_unitaries = []
    n_oh_exp = 0; n_ohX_exp = 0
    for R3 in Oh3:
        b1 = find_intertwiners_16(R3, U0_exp, False)
        if b1: n_oh_exp += 1
        bx = find_intertwiners_16(R3, U0_exp, True)
        if bx:
            n_ohX_exp += 1
            for _ in range(6):
                c = rng.normal(size=len(bx)) + 1j * rng.normal(size=len(bx))
                Mmat = sum(ci * bi for ci, bi in zip(c, bx))
                if np.linalg.matrix_rank(Mmat, tol=1e-7) == 16:
                    Up, _, Vhp = np.linalg.svd(Mmat, full_matrices=False)
                    Uc = Up @ Vhp
                    if max(nm(Uc @ U0_exp(kv) - U0_exp(R3 @ kv) @ Uc) for kv in k_probes[:2]) < 1e-8:
                        oh_X_unitaries.append(Uc)
                        break
        if b1:
            for _ in range(6):
                c = rng.normal(size=len(b1)) + 1j * rng.normal(size=len(b1))
                Mmat = sum(ci * bi for ci, bi in zip(c, b1))
                if np.linalg.matrix_rank(Mmat, tol=1e-7) == 16:
                    Up, _, Vhp = np.linalg.svd(Mmat, full_matrices=False)
                    Uc = Up @ Vhp
                    if max(nm(Uc @ U0_exp(kv) - U0_exp(R3 @ kv) @ Uc) for kv in k_probes[:2]) < 1e-8:
                        oh_unitaries.append(Uc)
                        break

    # Joint commutants on C^16 via normal matrix sum(eq^H eq)
    H_oh = np.zeros((256, 256), dtype=complex)
    for Rg in oh_unitaries:
        E = np.kron(Rg.T, I16) - np.kron(I16, Rg)
        H_oh += E.conj().T @ E
    ev_oh, _ = np.linalg.eigh(H_oh)
    dim_Oh_exp = int(np.sum(ev_oh < 1e-12))

    H_ohX = np.zeros((256, 256), dtype=complex)
    for Rg in oh_X_unitaries:
        E = np.kron(Rg.T, I16) - np.kron(I16, Rg)
        H_ohX += E.conj().T @ E
    ev_ohX, vec_ohX = np.linalg.eigh(H_ohX)
    dim_OhX_exp = int(np.sum(ev_ohX < 1e-12))
    basis_OhX = [vec_ohX[:, idx].reshape(16, 16, order="F") for idx in range(dim_OhX_exp)]

    # Orthogonal Hermitian basis & simultaneous diagonalization of comm_OhX -> 6 irreps
    herm_OhX = []
    for B in basis_OhX:
        for H in ((B + B.conj().T) / 2.0, (B - B.conj().T) / 2.0j):
            if nm(H) > 1e-8:
                v = H.copy()
                for u in herm_OhX:
                    v = v - np.real(np.trace(u.conj().T @ v)) * u
                nrm = nm(v)
                if nrm > 1e-7:
                    herm_OhX.append(v / nrm)
    # Check non-commutativity of comm_OhX
    max_comm = max(nm(A @ B - B @ A) for A in herm_OhX for B in herm_OhX)
    Hrand = sum((idx + 1.3) * 0.7 * herm_OhX[idx] for idx in range(len(herm_OhX)))
    evals_h, evecs_h = np.linalg.eigh(Hrand)
    clusters = []
    for i, ev in enumerate(evals_h):
        if not clusters or abs(ev - clusters[-1][0]) > 1e-5:
            clusters.append([ev, [i]])
        else:
            clusters[-1][1].append(i)
    projectors = [evecs_h[:, idxs] @ evecs_h[:, idxs].conj().T for _, idxs in clusters]
    proj_dims = [len(idxs) for _, idxs in clusters]
    # Express X16 and D0_exp in the projectors (check if X16 commutes with all H in comm_OhX)
    x16_projs = [float(np.real(np.trace(P @ X16)) / d) for P, d in zip(projectors, proj_dims)]
    D0_exp = U0_exp(np.zeros(3))
    d0_comm_err = max(nm(P @ D0_exp - D0_exp @ P) for P in projectors)
    say(f"  U0_exp O_h rep counts: O_h={n_oh_exp}/48 (commutant dim={dim_Oh_exp}); O_h+X16={n_ohX_exp}/48 (commutant dim={dim_OhX_exp})")
    say(f"  comm_OhX Hermitian dim={len(herm_OhX)}, max|[H_i,H_j]|={max_comm:.2e}, irrep dims={proj_dims}, [P_j, D_exp(0)]_max={d0_comm_err:.2e}")
    say(f"  X16 traces/dim on the {len(projectors)} projectors = {[round(x, 4) for x in x16_projs]}")

    # Enumerate ALL 2^len(projectors) Hermitian involutions K = sum s_j P_j in comm_OhX!
    exact_K_exp = []
    exact_K_ord = []
    def iso_spread_k(Wfn):
        dirs = [[1, 0, 0], [1, 1, 0], [1, 1, 1]]
        W0 = Wfn(np.zeros(3))
        ang0 = np.sort(np.angle(np.linalg.eigvals(W0)))
        c2s = []
        km = 0.01
        for d in dirs:
            uv = np.array(d, float) / np.linalg.norm(d)
            ang = np.sort(np.angle(np.linalg.eigvals(Wfn(km * uv))))
            c2 = (ang ** 2 - ang0 ** 2) / (km ** 2)
            c2s.append(c2)
        return float(max(np.max(np.abs(a - b)) for a in c2s for b in c2s))

    def dirac_shell_err(Mmat, kfn, Ufn):
        mx = 0.0
        for kv in k_samples[:4]:
            w1 = np.sort(np.real(np.linalg.eigvals(Mmat @ Ufn(kv))))
            wr = np.sort(np.real(np.linalg.eigvals(Mm(X16, m0) @ Ufn(kv))))
            mx = max(mx, float(np.max(np.abs(w1 - wr))))
        return mx

    for mask in itertools.product([-1.0, 1.0], repeat=len(projectors)):
        K = sum(s * P for s, P in zip(mask, projectors))
        M = math.cos(m0) * I16 - 1j * math.sin(m0) * K
        de = dirac_shell_err(M, k_samples, U0_exp)
        do = dirac_shell_err(M, k_samples, D_walk)
        if de < 1e-8:
            sp_exp = iso_spread_k(lambda kv: M @ U0_exp(kv))
            sp_ord = iso_spread_k(lambda kv: M @ D_walk(kv))
            exact_K_exp.append((mask, nm(K - X16), nm(K + X16), de, sp_exp, sp_ord))
        if do < 1e-8:
            exact_K_ord.append((mask, nm(K - X16), nm(K + X16), do))

    say(f"  Exhaustive scan of ALL {2**len(projectors)} involutions K in comm_OhX:")
    say(f"    Matching Mm(X16, m) cos(w) spectrum on U0_exp: {len(exact_K_exp)}/{2**len(projectors)}")
    for mask, dp, dm, de, spe, spo in exact_K_exp:
        say(f"      signs={mask}: |K-X16|={dp:.2e}, |K+X16|={dm:.2e}, spec_err={de:.2e}, iso_spread(exp)={spe:.2e}, iso_spread(ord012)={spo:.3f}")

    # Continuous U(1)^6 family scan in comm_OhX: M(theta) = sum e^{i theta_j} P_j
    cont_sols = []
    for seed in range(8):
        th0 = rng.uniform(-math.pi, math.pi, size=len(projectors))
        def loss_u1(th):
            M = sum(np.exp(1j * t) * P for t, P in zip(th, projectors))
            tot = 0.0
            for kv in [np.zeros(3)] + k_samples[:3]:
                w1 = np.sort(np.real(np.linalg.eigvals(M @ U0_exp(kv))))
                wr = np.sort(np.real(np.linalg.eigvals(Mm(X16, m0) @ U0_exp(kv))))
                tot += float(np.sum((w1 - wr) ** 2))
            return tot
        res_th = minimize(loss_u1, th0, method="BFGS", options={"gtol": 1e-11, "maxiter": 250})
        if res_th.fun < 1e-10:
            M = sum(np.exp(1j * t) * P for t, P in zip(res_th.x, projectors))
            dp = min(nm(M - Mm(X16, m0)), nm(M - Mm(-X16, m0)), nm(M - Mm(X16, -m0)), nm(M - Mm(-X16, -m0)))
            cont_sols.append((seed, float(res_th.fun), [round(float(x % (2 * math.pi)), 4) for x in res_th.x], dp))
    say(f"  Continuous U(1)^{len(projectors)} multi-start scan (8 seeds) for cos(w) = cos(w_X16) on U0_exp:")
    say(f"    Converged: {len(cont_sols)}/8; max dist from Mm(+-X16, +-m0) = {max((x[3] for x in cont_sols), default=0.0):.2e}")
    for row in cont_sols[:4]:
        say(f"    seed={row[0]}: loss={row[1]:.2e}, dist_MmX16={row[3]:.2e}, phases={row[2]}")

    # Also check k-space O(|k|^2) anisotropy on D_walk(ord012) vs U0_exp (m=0.4, |k|=0.01)
    for lbl, Ufn in [("D_walk(ord012)", D_walk), ("U0_exp", U0_exp)]:
        say(f"  Small-k dispersion slope (w^2 - w0^2)/|k|^2 for Mm(X16, m=0.4) on {lbl}:")
        for dname, udir in [("x", [1, 0, 0]), ("xy", [1, 1, 0]), ("xyz", [1, 1, 1])]:
            uv = np.array(udir, float) / np.linalg.norm(udir)
            ang0 = np.sort(np.abs(np.angle(np.linalg.eigvals(Mm(X16, m0) @ Ufn(np.zeros(3))))))
            ang = np.sort(np.abs(np.angle(np.linalg.eigvals(Mm(X16, m0) @ Ufn(0.01 * uv)))))
            c2 = [round(float((w**2 - w0**2) / (0.01**2)), 5) for w, w0 in zip(ang, ang0) if abs(w0 - m0) < 0.05]
            say(f"    {dname:3s}: {c2}")

    # Commutant dimensions on D_walk (fixed order 0,1,2) for comparison
    equiv_pairs = []
    for M8, R3 in zip(Oh8, Oh3):
        eqs = [np.kron(UL(kv).T, I8) - np.kron(I8, UL(R3 @ kv)) for kv in kk_list]
        d_k, _ = nullspace_dim(eqs)
        if d_k > 0:
            _, _, Vh = np.linalg.svd(np.vstack(eqs))
            equiv_pairs.append((R3, Vh[-1].reshape(8, 8, order="F")))
    comm_walk_16_eqs = []
    for _, K in equiv_pairs:
        K16 = np.block([[K, np.zeros((8, 8))], [np.zeros((8, 8)), T1 @ K @ T1.T]])
        comm_walk_16_eqs.append(np.kron(K16.T, I16) - np.kron(I16, K16))
    dim_walk_equiv16, _ = nullspace_dim(comm_walk_16_eqs)
    D0 = D_walk(np.zeros(3))
    dim_with_rest, _ = nullspace_dim(comm_walk_16_eqs + [np.kron(D0.T, I16) - np.kron(I16, D0)])
    dim_with_parity, _ = nullspace_dim(comm_walk_16_eqs + [np.kron(D0.T, I16) - np.kron(I16, D0), np.kron(X16.T, I16) - np.kron(I16, X16)])

    RES["walk_uniqueness"] = {
        "parity_err_U0_exp": err_p_exp,
        "parity_err_D_walk": err_p_ord,
        "U0_exp_Oh_count": n_oh_exp,
        "U0_exp_OhX_count": n_ohX_exp,
        "dim_Oh_exp": dim_Oh_exp,
        "dim_OhX_exp": dim_OhX_exp,
        "irrep_dims": proj_dims,
        "X16_irrep_signs": x16_projs,
        "exact_involutions_count": len(exact_K_exp),
        "exact_involutions": [
            {"signs": list(m), "dist_X16": dp, "dist_negX16": dm, "spec_err": de, "iso_exp": spe, "iso_ord": spo}
            for m, dp, dm, de, spe, spo in exact_K_exp
        ],
        "cont_u1_6_converged": len(cont_sols),
        "cont_u1_6_max_dist_X16": max((x[3] for x in cont_sols), default=None),
        "ord012_comm_dims": {"equiv16": dim_walk_equiv16, "with_rest": dim_with_rest, "with_parity": dim_with_parity},
    }

    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2)
    say("\nDone B6.")


if __name__ == "__main__":
    main()
