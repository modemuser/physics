"""Inspect the exact 4*sqrt(3) real strategy on (4,4,4,4) and verify R0 with general Bob POVMs."""
import numpy as np
from verify_real_opt import (
    PAIRS, OUTCOMES, eval_T_pure, run_povm_seesaw, update_AC_states, bob_grads, bob_povm_ascent
)

def main():
    rng = np.random.default_rng(99)
    Z = np.array([[1., 0.], [0., -1.]])
    X = np.array([[0., 1.], [1., 0.]])
    phi_p = np.eye(2) / np.sqrt(2)
    eps = np.array([[0., -1.], [1., 0.]])
    u0 = np.array([1., 0.]); u1 = np.array([0., 1.])
    ii = (np.outer(u0, u0) - np.outer(u1, u1)) / np.sqrt(2)
    psiP = np.einsum('ij,kl->ikjl', phi_p, ii).reshape(4, 4)

    # 1. Inspect 4*sqrt(3) strategy on fixed psiP
    best_v, best_s = -1.0, None
    for _ in range(15):
        v, s = run_povm_seesaw((4, 4, 4, 4), rng, rounds=400, fix_states=(psiP, psiP))
        if v > best_v:
            best_v, best_s = v, s
    phi1, phi2, A, C, E = best_s
    print(f"4*sqrt(3) check: v = {best_v:.12f} (4*sqrt(3) = {4*np.sqrt(3):.12f})")
    print("  p(b) =", [round(float(np.trace(np.kron(phi1@phi1.T, phi2.T@phi2) if False else np.eye(1))), 4) for _ in range(1)])
    # Compute p(b) properly:
    rhoB1 = phi1.T @ phi1; rhoB2 = phi2 @ phi2.T
    rhoB = np.kron(rhoB1, rhoB2)
    print("  p(b) =", [round(float(np.trace(e @ rhoB)), 6) for e in E])
    print("  evals of E_0:", np.round(np.linalg.eigvalsh(E[0]), 4))
    # Pairwise traces Tr(A_i A_j)/4 and Tr(C_{j0} C_{j1})/4
    print("  Tr(A_i A_j)/4:", [round(float(np.trace(A[i] @ A[j])) / 4, 6) for i, j in PAIRS])
    print("  Tr(C_{j0} C_{j1})/4:", [round(float(np.trace(C[2*j] @ C[2*j+1])) / 4, 6) for j in range(3)])
    # Check spectrum of {A_i, A_j}/2
    for i, j in PAIRS:
        ac = 0.5 * (A[i] @ A[j] + A[j] @ A[i])
        print(f"  eigvals({{A_{i}, A_{j}}}/2):", np.round(np.linalg.eigvalsh(ac), 5))
    # Contribution per (b, j)
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)
    from verify_real_opt import signs_1790
    for k, b in enumerate(OUTCOMES):
        Ek = E[k].reshape(4, 4, 4, 4)
        EP = np.einsum('bdBD,ABCD->bdAC', Ek, Phi)
        rhoAC = np.einsum('abcd,bdAC->acAC', Phi, EP).reshape(16, 16)
        pb = float(np.trace(rhoAC))
        contribs = []
        s = signs_1790(b)
        for j, (P, Q) in enumerate(PAIRS):
            Gbj = s[P] * np.kron(A[P], C[2*j] + C[2*j+1]) + s[Q] * np.kron(A[Q], C[2*j] - C[2*j+1])
            contribs.append(round(float(np.trace(Gbj @ rhoAC)) / max(pb, 1e-12), 6))
        print(f"  b={b}, p(b)={pb:.4f}, S_{{b,j}}/p(b) = {contribs}, sum={sum(contribs):.6f}")

    # 2. Check R0 with general Bob POVMs: tower pair psi compressed to (2,2) is phi_p,
    #    tower analysers A(a) = cos(2a) Z + sin(2a) X on R^2.
    #    Allow arbitrary angles a_1,a_2,a_3, c_{j0}, c_{j1} AND arbitrary real 4-outcome POVM on Bob!
    from scipy.optimize import minimize
    def an2(t):
        return np.cos(2 * t) * Z + np.sin(2 * t) * X

    best_R0_povm = -1.0
    for _ in range(30):
        angles = rng.uniform(0, np.pi, 9)
        Ms = [rng.normal(size=(4, 4)) for _ in range(4)]
        Qs = [M.T @ M + 1e-6 * np.eye(4) for M in Ms]
        S = sum(Qs); w, V = np.linalg.eigh(S); Sih = (V * (1/np.sqrt(w))) @ V.T
        Es = [Sih @ Q @ Sih for Q in Qs]
        for _rd in range(25):
            def neg_ang(x):
                A_ = [an2(t) for t in x[:3]]
                C_ = [an2(t) for t in x[3:]]
                return -eval_T_pure(phi_p, phi_p, A_, C_, Es)
            res = minimize(neg_ang, angles, method='BFGS')
            angles = res.x
            A_ = [an2(t) for t in angles[:3]]
            C_ = [an2(t) for t in angles[3:]]
            Ws = bob_grads(phi_p, phi_p, A_, C_)
            Es, val = bob_povm_ascent(Ws, Es, iters=30)
        best_R0_povm = max(best_R0_povm, val)
    print(f"Option R0 (tower analysers A(a), tower pair, GENERAL real Bob POVM, 30 starts): best = {best_R0_povm:.12f}")


if __name__ == "__main__":
    main()
