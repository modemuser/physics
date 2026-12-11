"""Independent real-QM optimization for Renou's functional T:
- Checks (2,2,2,2) general real POVMs & states vs 4 + 2 sqrt(2).
- Checks (4,4,4,4) on fixed realified Phi+ (psiP) and with free states,
  using BOTH projective measurements (varied ranks) AND general 4-outcome real POVMs.
- Inspects the explicit strategy achieving 4 sqrt(3) and tests if > 4 sqrt(3) is reachable.
Does NOT import anything from sims/run1790/.
"""
import numpy as np
from scipy.linalg import expm, sqrtm

PAIRS = [(0, 1), (0, 2), (1, 2)]
OUTCOMES = [(0, 0), (0, 1), (1, 0), (1, 1)]


def signs_1790(b):
    b1, b2 = b
    return [(-1) ** b1, (-1) ** b2, -((-1) ** (b1 + b2))]


def G_AC_real(A, C, b):
    s = signs_1790(b)
    G = np.zeros((A[0].shape[0] * C[0].shape[0],) * 2)
    for j, (P, Q) in enumerate(PAIRS):
        c0, c1 = C[2 * j], C[2 * j + 1]
        G += s[P] * np.kron(A[P], c0 + c1) + s[Q] * np.kron(A[Q], c0 - c1)
    return G


def eval_T_pure(phi1, phi2, A, C, E_list):
    """phi1: (dA, dB1), phi2: (dB2, dC). E_list: 4 real PSD matrices summing to I_{dB1*dB2}."""
    dA, dB1 = phi1.shape
    dB2, dC = phi2.shape
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)
    tot = 0.0
    for k, b in enumerate(OUTCOMES):
        G = G_AC_real(A, C, b).reshape(dA, dC, dA, dC)
        E = E_list[k].reshape(dB1, dB2, dB1, dB2)
        X = np.einsum('acAC,bdBD,ABCD->abcd', G, E, Phi, optimize=True)
        tot += float(np.sum(Phi * X))
    return tot


def sign_obs_real(M):
    M = 0.5 * (M + M.T)
    w, V = np.linalg.eigh(M)
    s = np.where(w >= 0, 1.0, -1.0)
    return (V * s) @ V.T


def bob_grads(phi1, phi2, A, C):
    """Return symmetric matrices W_b on B1 B2 such that T = sum_b Tr(E_b W_b)."""
    dA, dB1 = phi1.shape
    dB2, dC = phi2.shape
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)
    Ws = []
    for b in OUTCOMES:
        G = G_AC_real(A, C, b).reshape(dA, dC, dA, dC)
        # X[A,b,d,C] = sum_{a,c} G[A,C,a,c] Phi[a,b,d,c] -> wait: G acts on (a,c):
        # sum Phi[a,b1,b2,c] G[a,c,a',c'] E[b1,b2,b1',b2'] Phi[a',b1',b2',c']
        # = sum E[B,D, B',D'] W[B',D', B,D]
        Y = np.einsum('abcd,acAC->AbCd', Phi, G, optimize=True) # wait careful with indices!
        # Let's do explicitly:
        # term = sum_{a,b1,b2,c, A,B1,B2,C} Phi[a,b1,b2,c] G[a,c,A,C] Phi[A,B1,B2,C] E[b1,b2,B1,B2]
        # So W[B1,B2, b1,b2] = sum_{a,c,A,C} Phi[a,b1,b2,c] G[a,c,A,C] Phi[A,B1,B2,C]
        #Wait: Tr(E W) = sum E[b1,b2, B1,B2] W[B1,B2, b1,b2], which matches!
        T1 = np.einsum('abcd,acAC->bdAC', Phi, G, optimize=True)  # (b1, b2, A, C)
        W = np.einsum('bdAC,ABDC->BDbd', T1, np.transpose(Phi, (0, 1, 3, 2)), optimize=True)
        # Check: Phi[A, B1, B2, C], transposed (0,1,3,2) is (A, B1, C, B2), wait:
        # Easier without transpose:
        W = np.einsum('bdAC,ABCD->BDbd', T1, Phi, optimize=True).reshape(dB1 * dB2, dB1 * dB2)
        Ws.append(0.5 * (W + W.T))
    return Ws


def update_AC_states(phi1, phi2, A, C, E_list, update_A=True, update_C=True, update_states=True):
    dA, dB1 = phi1.shape
    dB2, dC = phi2.shape
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)

    if update_A:
        M_A = [np.zeros((dA, dA)) for _ in range(3)]
        for k, b in enumerate(OUTCOMES):
            E = E_list[k].reshape(dB1, dB2, dB1, dB2)
            # rhoAC[a,c, A,C] = sum_{b1,b2,B1,B2} Phi[a,b1,b2,c] E[b1,b2,B1,B2] Phi[A,B1,B2,C]
            PPhi = np.einsum('bdBD,ABCD->AbCd', E, Phi, optimize=True) # wait: indices!
            # E[b1,b2, B1,B2] * Phi[A, B1, B2, C] -> (b1, b2, A, C)
            EP = np.einsum('bdBD,ABDC->bdAC', E, np.einsum('ABCD->ABDC', Phi), optimize=True)
            # simpler:
            EP = np.einsum('bdBD,ABCD->bdAC', E, Phi, optimize=True)
            rhoAC = np.einsum('abcd,bdAC->acAC', Phi, EP, optimize=True)
            s = signs_1790(b)
            for j, (P, Q) in enumerate(PAIRS):
                c0, c1 = C[2 * j], C[2 * j + 1]
                # sum A_P[a, A] (c0+c1)[c, C] rhoAC[a, c, A, C] = Tr(A_P M) -> M[A, a] = sum (c0+c1)[c,C] rhoAC[a,c,A,C]
                M_A[P] += s[P] * np.einsum('cC,acAC->Aa', c0 + c1, rhoAC, optimize=True)
                M_A[Q] += s[Q] * np.einsum('cC,acAC->Aa', c0 - c1, rhoAC, optimize=True)
        A = [sign_obs_real(m) for m in M_A]

    if update_C:
        M_C = [np.zeros((dC, dC)) for _ in range(6)]
        for k, b in enumerate(OUTCOMES):
            E = E_list[k].reshape(dB1, dB2, dB1, dB2)
            EP = np.einsum('bdBD,ABCD->bdAC', E, Phi, optimize=True)
            rhoAC = np.einsum('abcd,bdAC->acAC', Phi, EP, optimize=True)
            s = signs_1790(b)
            for j, (P, Q) in enumerate(PAIRS):
                XP = np.einsum('aA,acAC->Cc', A[P], rhoAC, optimize=True)
                XQ = np.einsum('aA,acAC->Cc', A[Q], rhoAC, optimize=True)
                M_C[2 * j] += s[P] * XP + s[Q] * XQ
                M_C[2 * j + 1] += s[P] * XP - s[Q] * XQ
        C = [sign_obs_real(m) for m in M_C]

    if update_states:
        H1 = np.zeros((dA * dB1, dA * dB1))
        for k, b in enumerate(OUTCOMES):
            G = G_AC_real(A, C, b).reshape(dA, dC, dA, dC)
            E = E_list[k].reshape(dB1, dB2, dB1, dB2)
            # sum phi1[a,b1] phi2[b2,c] G[a,c,A,C] E[b1,b2,B1,B2] phi1[A,B1] phi2[B2,C]
            # H1[(a,b1), (A,B1)] = sum_{c,C,b2,B2} G[a,c,A,C] E[b1,b2,B1,B2] phi2[b2,c] phi2[B2,C]
            H1 += np.einsum('acAC,bdBD,dc,DC->abAB', G, E, phi2, phi2, optimize=True).reshape(dA * dB1, dA * dB1)
        H1 = 0.5 * (H1 + H1.T)
        _, V1 = np.linalg.eigh(H1)
        phi1 = V1[:, -1].reshape(dA, dB1)

        H2 = np.zeros((dB2 * dC, dB2 * dC))
        for k, b in enumerate(OUTCOMES):
            G = G_AC_real(A, C, b).reshape(dA, dC, dA, dC)
            E = E_list[k].reshape(dB1, dB2, dB1, dB2)
            H2 += np.einsum('acAC,bdBD,ab,AB->dcDC', G, E, phi1, phi1, optimize=True).reshape(dB2 * dC, dB2 * dC)
        H2 = 0.5 * (H2 + H2.T)
        _, V2 = np.linalg.eigh(H2)
        phi2 = V2[:, -1].reshape(dB2, dC)

    return phi1, phi2, A, C


def bob_povm_ascent(Ws, E_list, iters=30):
    """Optimize 4 real PSD matrices E_b summing to I for sum_b Tr(E_b W_b).
    Uses Frank-Wolfe / mirror-prox / multiplicative-weights + exact line search:
    At each step, the linear oracle over {E_b >= 0, sum E_b = I} puts all weight on the
    top eigenvector of max_b lambda_max(W_b)? Wait: NO! The linear oracle of sum_b Tr(E_b W_b)
    over {E_b >= 0, sum E_b = I} has exact maximum = Tr(max_psd(W_0,...,W_3))? No,
    for each vector v, sum_b v^T E_b v = 1 allows putting v into argmax_b (v^T W_b v),
    which is NOT just a single rank-1 projector!
    Better: parameterize E_b = S^{-1/2} (K_b^T K_b) S^{-1/2} with S = sum_b K_b^T K_b,
    or mirror ascent (exponentiated gradient on PSD simplex):
      Update E_b_new ~ exp(log(E_b) + eta W_b), then normalize E_b <- S^{-1/2} E_b S^{-1/2}!
    Or even simpler & exact: projected/multiplicative gradient with S^{-1/2} normalization!
    """
    D = Ws[0].shape[0]
    cur = sum(float(np.trace(E @ W)) for E, W in zip(E_list, Ws))
    # Initialize M_b = sqrtm(E_b) (real symmetric)
    Ms = []
    for E in E_list:
        w, V = np.linalg.eigh(0.5 * (E + E.T))
        w = np.maximum(w, 1e-12)
        Ms.append((V * np.sqrt(w)) @ V.T)

    def normalize(Ms_cand):
        Qs = [M.T @ M + 1e-15 * np.eye(D) for M in Ms_cand]
        S = sum(Qs)
        w, V = np.linalg.eigh(0.5 * (S + S.T))
        S_inv_half = (V * (1.0 / np.sqrt(np.maximum(w, 1e-15)))) @ V.T
        return [S_inv_half @ Q @ S_inv_half for Q in Qs]

    # Gradient wrt M_b of f = sum_b Tr(S^{-1/2} M_b^T M_b S^{-1/2} W_b):
    # Instead use exact multiplicative / Matrix Exponentiated Gradient (Tsuda-Ratsch-Warmuth):
    # Wait: for general POVMs, a rank-1 or boundary E_b needs K_b parameterization (or Cholesky).
    # With K_b in R^{r x D}, K_b -> K_b + eta * grad_{K_b} f is unconstrained and hits rank-deficient POVMs cleanly!
    # Let's compute exact gradient wrt M_b via Sylvester/Lyapunov or finite-dim directional step, OR
    # simple symmetric update: since dE_b = S^{-1/2} dQ_b S^{-1/2} - 1/2 {S^{-1}, dS} E_b ...
    # Even simpler: notice d(S^{-1/2} Q_b S^{-1/2}) = ... Actually, at a step with S = I (because we set M_b = E_b^{1/2} so S = I!),
    # the first-order variation of S^{-1/2} Q_b S^{-1/2} around S = I under Q_b -> Q_b + dQ_b is:
    # dE_b = dQ_b - 1/2 (dS E_b + E_b dS), where dS = sum_c dQ_c!
    # Let's check: sum_b Tr(dE_b W_b) = sum_b Tr(dQ_b (W_b - Lambda)), where Lambda = 1/2 sum_c (E_c W_c + W_c E_c)!
    # That's the EXACT Riemannian/quotient gradient at S=I! And dQ_b = M_b^T dM_b + dM_b^T M_b, so
    # grad_{M_b} = 2 M_b (W_b - Lambda)!
    for _ in range(iters):
        Es = [M.T @ M for M in Ms]
        # ensure S = I by normalizing
        S = sum(Es)
        if np.linalg.norm(S - np.eye(D)) > 1e-10:
            Es = normalize(Ms)
            Ms = []
            for E in Es:
                w, V = np.linalg.eigh(0.5 * (E + E.T))
                Ms.append((V * np.sqrt(np.maximum(w, 1e-14))) @ V.T)
            Es = [M.T @ M for M in Ms]

        Lam = 0.5 * sum(E @ W + W @ E for E, W in zip(Es, Ws))
        Gs_M = [2.0 * M @ (W - Lam) for M, W in zip(Ms, Ws)]
        gnorm = np.sqrt(sum(np.sum(g * g) for g in Gs_M))
        if gnorm < 1e-11:
            break
        step = 0.5 / max(gnorm, 1.0)
        improved = False
        for _ls in range(25):
            Ms_try = [M + step * g for M, g in zip(Ms, Gs_M)]
            Es_try = normalize(Ms_try)
            val = sum(float(np.trace(E @ W)) for E, W in zip(Es_try, Ws))
            if val > cur + 1e-14:
                cur = val
                Es = Es_try
                Ms = []
                for E in Es:
                    w, V = np.linalg.eigh(0.5 * (E + E.T))
                    Ms.append((V * np.sqrt(np.maximum(w, 1e-14))) @ V.T)
                improved = True
                break
            step *= 0.5
        if not improved:
            break
    return [M.T @ M for M in Ms], cur


def bob_proj_ascent(Ws, O, ranks, iters=30):
    D = O.shape[0]
    idx = np.cumsum([0] + ranks)
    def Pis(O_mat):
        return [O_mat[:, idx[k]:idx[k+1]] @ O_mat[:, idx[k]:idx[k+1]].T for k in range(4)]
    cur = sum(float(np.trace(P @ W)) for P, W in zip(Pis(O), Ws))
    for _ in range(iters):
        Ps = Pis(O)
        Y = sum(P @ W - W @ P for P, W in zip(Ps, Ws))
        nrm = np.linalg.norm(Y)
        if nrm < 1e-11:
            break
        step = 0.25
        improved = False
        for _ls in range(25):
            On = expm(-step * Y) @ O
            val = sum(float(np.trace(P @ W)) for P, W in zip(Pis(On), Ws))
            if val > cur + 1e-14:
                O, cur = On, val
                improved = True
                break
            step *= 0.5
        if not improved:
            break
    return O, Pis(O), cur


def run_povm_seesaw(dims, rng, rounds=300, fix_states=None, init_phi=None, init_A=None, init_C=None, init_E=None, update_A=True, update_C=True):
    dA, dB1, dB2, dC = dims
    D = dB1 * dB2
    def rnd_vec(n):
        v = rng.normal(size=n)
        return v / np.linalg.norm(v)
    def rnd_obs(d):
        Q, _ = np.linalg.qr(rng.normal(size=(d, d)))
        s = np.diag(rng.choice([-1.0, 1.0], size=d))
        return Q @ s @ Q.T
    if fix_states is not None:
        phi1, phi2 = fix_states
        upd_st = False
    elif init_phi is not None:
        phi1, phi2 = init_phi
        upd_st = True
    else:
        phi1 = rnd_vec(dA * dB1).reshape(dA, dB1)
        phi2 = rnd_vec(dB2 * dC).reshape(dB2, dC)
        upd_st = True

    A = init_A if init_A is not None else [rnd_obs(dA) for _ in range(3)]
    C = init_C if init_C is not None else [rnd_obs(dC) for _ in range(6)]
    if init_E is not None:
        E_list = init_E
    else:
        Ms = [rng.normal(size=(D, D)) for _ in range(4)]
        Qs = [M.T @ M + 1e-6 * np.eye(D) for M in Ms]
        S = sum(Qs)
        w, V = np.linalg.eigh(S)
        Sih = (V * (1.0 / np.sqrt(w))) @ V.T
        E_list = [Sih @ Q @ Sih for Q in Qs]

    last = -1e9
    for _ in range(rounds):
        phi1, phi2, A, C = update_AC_states(phi1, phi2, A, C, E_list, update_A=update_A, update_C=update_C, update_states=upd_st)
        Ws = bob_grads(phi1, phi2, A, C)
        E_list, val = bob_povm_ascent(Ws, E_list, iters=30)
        if abs(val - last) < 1e-11:
            break
        last = val
    return val, (phi1, phi2, A, C, E_list)


def run_proj_seesaw(dims, rng, ranks, rounds=400, fix_states=None, init_phi=None, init_A=None, init_C=None):
    dA, dB1, dB2, dC = dims
    D = dB1 * dB2
    def rnd_vec(n):
        v = rng.normal(size=n)
        return v / np.linalg.norm(v)
    def rnd_obs(d):
        Q, _ = np.linalg.qr(rng.normal(size=(d, d)))
        s = np.diag(rng.choice([-1.0, 1.0], size=d))
        return Q @ s @ Q.T
    if fix_states is not None:
        phi1, phi2 = fix_states
        upd_st = False
    elif init_phi is not None:
        phi1, phi2 = init_phi
        upd_st = True
    else:
        phi1 = rnd_vec(dA * dB1).reshape(dA, dB1)
        phi2 = rnd_vec(dB2 * dC).reshape(dB2, dC)
        upd_st = True

    A = init_A if init_A is not None else [rnd_obs(dA) for _ in range(3)]
    C = init_C if init_C is not None else [rnd_obs(dC) for _ in range(6)]
    O, _ = np.linalg.qr(rng.normal(size=(D, D)))
    idx = np.cumsum([0] + ranks)
    Pi = [O[:, idx[k]:idx[k+1]] @ O[:, idx[k]:idx[k+1]].T for k in range(4)]

    last = -1e9
    for _ in range(rounds):
        phi1, phi2, A, C = update_AC_states(phi1, phi2, A, C, Pi, update_states=upd_st)
        Ws = bob_grads(phi1, phi2, A, C)
        O, Pi, val = bob_proj_ascent(Ws, O, ranks, iters=40)
        if abs(val - last) < 1e-11:
            break
        last = val
    return val, (phi1, phi2, A, C, Pi)


def main():
    rng = np.random.default_rng(2026)

    # 1. Analytic (2,2,2,2) real strategy giving 4 + 2 sqrt(2)
    Z = np.array([[1., 0.], [0., -1.]])
    X = np.array([[0., 1.], [1., 0.]])
    I2 = np.eye(2)
    phi_p = np.eye(2) / np.sqrt(2)
    Pi_real_bell = []
    for b1, b2 in OUTCOMES:
        v = np.kron(np.linalg.matrix_power(X, b1) @ np.linalg.matrix_power(Z, b2), I2) @ phi_p.reshape(4)
        Pi_real_bell.append(np.outer(v, v))
    A_r2 = [Z, X, Z]
    C_r2 = [(Z + X) / np.sqrt(2), (Z - X) / np.sqrt(2), Z, Z, X, X]
    T_r2_exact = eval_T_pure(phi_p, phi_p, A_r2, C_r2, Pi_real_bell)
    print(f"Analytic (2,2,2,2) real strategy: T = {T_r2_exact:.15f}, 4+2*sqrt(2) = {4+2*np.sqrt(2):.15f}")

    # 2. General POVM see-saw on (2,2,2,2)
    best_2222 = -1.0
    for _ in range(60):
        v, _ = run_povm_seesaw((2, 2, 2, 2), rng, rounds=400)
        best_2222 = max(best_2222, v)
    print(f"(2,2,2,2) general real POVM see-saw (60 starts): best = {best_2222:.12f}")

    # 3. Fixed psiP on (4,4,4,4) with general real POVM AND projective ranks
    eps = np.array([[0., -1.], [1., 0.]])
    u0 = np.array([1., 0.]); u1 = np.array([0., 1.])
    ii = (np.outer(u0, u0) - np.outer(u1, u1)) / np.sqrt(2)
    psiP = np.einsum('ij,kl->ikjl', phi_p, ii).reshape(4, 4)

    best_psiP_povm = -1.0
    best_strat_psiP = None
    for _ in range(40):
        v, strat = run_povm_seesaw((4, 4, 4, 4), rng, rounds=500, fix_states=(psiP, psiP))
        if v > best_psiP_povm:
            best_psiP_povm = v
            best_strat_psiP = strat
    print(f"(4,4,4,4) fixed psiP, general real POVM see-saw (40 starts): best = {best_psiP_povm:.12f}, 4*sqrt(3) = {4*np.sqrt(3):.12f}")
    _, _, A_s, C_s, E_s = best_strat_psiP
    print("  POVM ranks/traces on psiP:", [round(np.trace(e), 4) for e in E_s])
    print("  Pairwise anticommutators ||{A_i, A_j}||/2:",
          [round(np.linalg.norm(A_s[i]@A_s[j] + A_s[j]@A_s[i])/2, 4) for i, j in PAIRS])

    # 4. Free states on (4,4,4,4) with general real POVMs & projective ranks (including initialized near psiP!)
    best_free_povm = -1.0
    for _ in range(40):
        v, _ = run_povm_seesaw((4, 4, 4, 4), rng, rounds=500)
        best_free_povm = max(best_free_povm, v)
    print(f"(4,4,4,4) free states, general real POVM see-saw (40 random starts): best = {best_free_povm:.12f}")

    def realify(M):
        return np.kron(M.real, np.eye(2)) + np.kron(M.imag, eps)
    Zc = np.diag([1.0, -1.0]).astype(complex); Xc = np.array([[0., 1.], [1., 0.]]).astype(complex); Yc = np.array([[0., -1j], [1j, 0.]])
    A_rc = [realify(Zc), realify(Xc), realify(Yc)]
    C_rc = []
    for p, q in PAIRS:
        C_rc += [(A_rc[p] + A_rc[q]) / np.sqrt(2), (A_rc[p] - A_rc[q]) / np.sqrt(2)]

    best_near = -1.0
    for s_noise in [0.0, 0.05, 0.2]:
        for _ in range(20):
            p1 = psiP + s_noise * rng.normal(size=(4, 4)); p1 /= np.linalg.norm(p1)
            p2 = psiP + s_noise * rng.normal(size=(4, 4)); p2 /= np.linalg.norm(p2)
            def noisy(M):
                K = rng.normal(size=M.shape); K = (K - K.T) * s_noise; U = expm(K); return U @ M @ U.T
            v, _ = run_povm_seesaw(
                (4, 4, 4, 4), rng, rounds=600, init_phi=(p1, p2),
                init_A=[noisy(a) for a in A_rc], init_C=[noisy(c) for c in C_rc]
            )
            best_near = max(best_near, v)
    print(f"(4,4,4,4) free states, general real POVM started near realified complex (60 starts): best = {best_near:.12f}")

    # Also test projective ranks [1,1,1,13], [2,2,2,10], [4,4,4,4] with free states
    best_proj = -1.0
    for ranks in [[4, 4, 4, 4], [2, 2, 6, 6], [1, 1, 1, 13], [2, 2, 2, 10]]:
        b_rk = -1.0
        for _ in range(20):
            v, _ = run_proj_seesaw((4, 4, 4, 4), rng, ranks=ranks, rounds=500)
            b_rk = max(b_rk, v)
        print(f"(4,4,4,4) free states projective ranks={ranks} (20 starts): best = {b_rk:.12f}")
        best_proj = max(best_proj, b_rk)


if __name__ == "__main__":
    main()
