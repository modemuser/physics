"""Run 1790: Renou et al.'s network functional (reconstructed from memory), real/complex see-saw,
and the tower's composition of two independent pairs.

Order of tensor factors: A, B1, B2, C.  Source 1 -> (A, B1), source 2 -> (B2, C).
Bob's outcome b = (b1, b2) in {0,1}^2.

Functional (RECONSTRUCTED, to be checked against arXiv:2101.10873):
  T = sum_b sum_{j=1..3} [ s_{P_j}(b) (<A_{P_j} C_{j0}>_b + <A_{P_j} C_{j1}>_b)
                         + s_{Q_j}(b) (<A_{Q_j} C_{j0}>_b - <A_{Q_j} C_{j1}>_b) ]
  pairs (P,Q): j=1 (1,2), j=2 (1,3), j=3 (2,3)  [Alice's settings 1,2,3 ~ Z, X, Y]
  s_1(b) = (-1)^{b1}, s_2(b) = (-1)^{b2}, s_3(b) = -(-1)^{b1+b2}
  <A_x C_z>_b = sum_{a,c} (-1)^{a+c} p(a, b, c | x, z)   (joint probability, so p(b) is inside)
"""
import numpy as np
from scipy.linalg import expm

PAIRS = [(0, 1), (0, 2), (1, 2)]
BS = [(0, 0), (0, 1), (1, 0), (1, 1)]


def signs(b):
    b1, b2 = b
    return [(-1) ** b1, (-1) ** b2, -((-1) ** (b1 + b2))]


def dag(M):
    return M.conj().T


# ---------- the functional as operators --------------------------------------------------------
def G_AC(A, C, b):
    """Alice-Charlie operator for outcome b: A list of 3 obs on A, C list of 6 obs (C[2j], C[2j+1])."""
    s = signs(b)
    G = 0
    for j, (P, Q) in enumerate(PAIRS):
        c0, c1 = C[2 * j], C[2 * j + 1]
        G = G + s[P] * np.kron(A[P], c0 + c1) + s[Q] * np.kron(A[Q], c0 - c1)
    return G


def _T_term(Phi, G, P):
    # <Phi| G_{A C} (x) P_{B1 B2} |Phi>
    # Phi[a,b1,b2,c]; G[a,c,a',c']; P[b1,b2,b1',b2']
    X = np.einsum('ACac,BDbd,abdc->ABDC', G, P, Phi, optimize=True)
    return np.vdot(Phi, X)


# ---------- see-saw ---------------------------------------------------------------------------
def sym(M):
    return (M + dag(M)) / 2


def sign_obs(M):
    w, V = np.linalg.eigh(sym(M))
    s = np.where(w >= 0, 1.0, -1.0)
    return (V * s) @ dag(V)


def env_A(Phi, C, Pi, dA, dC):
    """Return M_x with T = sum_x tr(A_x M_x)."""
    s_all = [signs(b) for b in BS]
    M = [0, 0, 0]
    # rho_{A C | b} = tr_{B}( (1 x P_b x 1) |Phi><Phi| ) as operator on A C
    for k, b in enumerate(BS):
        R = rhoAC_b(Phi, Pi[k])  # (a c, a' c') matrix: R[ac, a'c'] = sum Phi[a..c] conj..
        s = s_all[k]
        for j, (P, Q) in enumerate(PAIRS):
            c0, c1 = C[2 * j], C[2 * j + 1]
            # tr( (A_P (x) X) R ) = tr(A_P * tr_C((1 x X) R))
            M[P] = M[P] + s[P] * ptrC(R, c0 + c1, dA, dC)
            M[Q] = M[Q] + s[Q] * ptrC(R, c0 - c1, dA, dC)
    return M


def env_C(Phi, A, Pi, dA, dC):
    s_all = [signs(b) for b in BS]
    M = [0] * 6
    for k, b in enumerate(BS):
        R = rhoAC_b(Phi, Pi[k])
        s = s_all[k]
        for j, (P, Q) in enumerate(PAIRS):
            XP = ptrA(R, A[P], dA, dC)
            XQ = ptrA(R, A[Q], dA, dC)
            M[2 * j] = M[2 * j] + s[P] * XP + s[Q] * XQ
            M[2 * j + 1] = M[2 * j + 1] + s[P] * XP - s[Q] * XQ
    return M


def rhoAC_b(Phi, Pb):
    dA, dB1, dB2, dC = Phi.shape
    P = Pb.reshape(dB1, dB2, dB1, dB2)
    PPhi = np.einsum('BDbd,abdc->aBDc', P, Phi, optimize=True)
    # R[a c, a' c'] = sum_{B D} PPhi[a,B,D,c] conj(Phi[a',B,D,c'])  -> as operator, <.|R|.>
    R = np.einsum('aBDc,eBDf->acef', PPhi, Phi.conj(), optimize=True)
    return R.reshape(dA * dC, dA * dC)


def ptrC(R, X, dA, dC):
    """Return M with tr((Y (x) X) R) = tr(Y M) -> M = tr_C((1 x X) R) transposed suitably."""
    R4 = R.reshape(dA, dC, dA, dC)
    # tr((Y x X) R) = sum Y[a',a] X[c',c] R[a c, a' c']  ... using R as operator: tr(O R) = sum O[i,j] R[j,i]
    # O[(a c),(a' c')] = Y[a,a'] X[c,c'];  tr(O R) = sum Y[a,a'] X[c,c'] R[(a' c'),(a c)]
    M = np.einsum('cd,bdac->ba', X, R4)  # M[a', a]? we want tr(Y M) = sum Y[a,a'] M[a',a]
    return M


def ptrA(R, Y, dA, dC):
    R4 = R.reshape(dA, dC, dA, dC)
    M = np.einsum('ab,bdac->dc', Y, R4)
    return M


def env_B(Phi, A, C, dA, dC):
    """Operators G'_b on B1 B2 with T = sum_b tr(Pi_b G'_b)."""
    dA_, dB1, dB2, dC_ = Phi.shape
    out = []
    for b in BS:
        G = G_AC(A, C, b).reshape(dA, dC, dA, dC)
        X = np.einsum('ACac,abdc->AbdC', G, Phi, optimize=True)
        # tr(P_b W) with W[(B D),(b d)] = sum conj(Phi[A,B,D,C]) X[A,b,d,C] -> as operator W_{bd,BD}
        W = np.einsum('ABDC,AbdC->bdBD', Phi.conj(), X, optimize=True).reshape(dB1 * dB2, dB1 * dB2)
        out.append(sym(W))
    return out


def env_phi1(phi2, A, C, Pi, dA, dB1):
    """Operator H on A B1 with T = <phi1|H|phi1>."""
    dB2, dC = phi2.shape
    H = 0
    for k, b in enumerate(BS):
        G = G_AC(A, C, b).reshape(dA, dC, dA, dC)
        P = Pi[k].reshape(dB1, dB2, dB1, dB2)
        # H[(a B),(a' B')] = sum G[a c, a' c'] P[B D, B' D'] conj(phi2[D,c]) phi2[D',c']
        H = H + np.einsum('acef,BDbd,Dc,df->aBeb', G, P, phi2.conj(), phi2,
                          optimize=True).reshape(dA * dB1, dA * dB1)
    return sym(H)


def env_phi2(phi1, A, C, Pi, dB2, dC):
    dA, dB1 = phi1.shape
    H = 0
    for k, b in enumerate(BS):
        G = G_AC(A, C, b).reshape(dA, dC, dA, dC)
        P = Pi[k].reshape(dB1, dB2, dB1, dB2)
        H = H + np.einsum('acef,BDbd,aB,eb->Dcdf', G, P, phi1.conj(), phi1,
                          optimize=True).reshape(dB2 * dC, dB2 * dC)
    return sym(H)


def top_vec(H):
    w, V = np.linalg.eigh(H)
    return V[:, -1], w[-1]


def bob_step(O, ranks, Gs, iters=30, eta=0.2):
    """Riemannian ascent on O (orthogonal/unitary); Pi_b = O[:, block_b] O[:, block_b]^dag."""
    D = O.shape[0]
    idx = np.cumsum([0] + ranks)

    def Pis(O):
        return [O[:, idx[k]:idx[k + 1]] @ dag(O[:, idx[k]:idx[k + 1]]) for k in range(4)]

    def val(O):
        return float(np.real(sum(np.trace(P @ G) for P, G in zip(Pis(O), Gs))))

    v = val(O)
    for _ in range(iters):
        P = Pis(O)
        Y = sum(Pk @ Gk - Gk @ Pk for Pk, Gk in zip(P, Gs))  # anti-hermitian
        nrm = np.linalg.norm(Y)
        if nrm < 1e-12:
            break
        step = eta
        while step > 1e-8:
            On = expm(-step * Y / max(nrm, 1e-12) * nrm) @ O if False else expm(-step * Y) @ O
            vn = val(On)
            if vn > v:
                O, v = On, vn
                step *= 1.5
                break
            step /= 2
        else:
            break
    return O, v


def random_orth(D, rng, cplx):
    X = rng.normal(size=(D, D)) + (1j * rng.normal(size=(D, D)) if cplx else 0)
    Q, _ = np.linalg.qr(X)
    return Q


def seesaw(dims, rng, cplx=False, rounds=200, ranks=None, fix_states=None, fix_obs=None, tol=1e-10,
           bob_iters=30, init_A=None, init_C=None, init_O=None):
    dA, dB1, dB2, dC = dims
    D = dB1 * dB2
    if ranks is None:
        ranks = [D // 4] * 4
    dt = complex if cplx else float

    def rnd_vec(n):
        v = rng.normal(size=n) + (1j * rng.normal(size=n) if cplx else 0)
        return v / np.linalg.norm(v)

    if fix_states is not None:
        phi1, phi2 = fix_states
    else:
        phi1 = rnd_vec(dA * dB1).reshape(dA, dB1)
        phi2 = rnd_vec(dB2 * dC).reshape(dB2, dC)

    def rnd_obs(d):
        O = random_orth(d, rng, cplx)
        s = np.diag(rng.choice([-1.0, 1.0], size=d))
        return O @ s @ dag(O)

    A = init_A if init_A is not None else [rnd_obs(dA) for _ in range(3)]
    C = init_C if init_C is not None else [rnd_obs(dC) for _ in range(6)]
    O = init_O if init_O is not None else random_orth(D, rng, cplx)
    idx = np.cumsum([0] + ranks)
    Pi = [O[:, idx[k]:idx[k + 1]] @ dag(O[:, idx[k]:idx[k + 1]]) for k in range(4)]
    last = -1e9
    for r in range(rounds):
        Phi = np.einsum('ab,cd->abcd', phi1, phi2)
        if fix_obs is None or 'A' not in fix_obs:
            M = env_A(Phi, C, Pi, dA, dC)
            A = [sign_obs(m) for m in M]  # T = sum tr(A_x M_x), M_x hermitian
        if fix_obs is None or 'C' not in fix_obs:
            M = env_C(Phi, A, Pi, dA, dC)
            C = [sign_obs(m) for m in M]
        if fix_obs is None or 'B' not in fix_obs:
            Gs = env_B(Phi, A, C, dA, dC)
            O, _ = bob_step(O, ranks, Gs, iters=bob_iters)
            Pi = [O[:, idx[k]:idx[k + 1]] @ dag(O[:, idx[k]:idx[k + 1]]) for k in range(4)]
        if fix_states is None:
            H1 = env_phi1(phi2, A, C, Pi, dA, dB1)
            phi1 = top_vec(H1)[0].reshape(dA, dB1)
            H2 = env_phi2(phi1, A, C, Pi, dB2, dC)
            phi2 = top_vec(H2)[0].reshape(dB2, dC)
        Phi = np.einsum('ab,cd->abcd', phi1, phi2)
        v = float(np.real(sum(_T_term(Phi, G_AC(A, C, b).reshape(dA, dC, dA, dC),
                                      Pi[k].reshape(dB1, dB2, dB1, dB2)) for k, b in enumerate(BS))))
        if abs(v - last) < tol:
            break
        last = v
    return v, dict(phi1=phi1, phi2=phi2, A=A, C=C, Pi=Pi)


def Tval(phi1, phi2, A, C, Pi):
    dA, dB1 = phi1.shape
    dB2, dC = phi2.shape
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)
    return float(np.real(sum(_T_term(Phi, G_AC(A, C, b).reshape(dA, dC, dA, dC),
                                     Pi[k].reshape(dB1, dB2, dB1, dB2)) for k, b in enumerate(BS))))
