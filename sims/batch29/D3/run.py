"""D3: What would lift a degeneracy (switching non-root ingredients on M_u at first order)."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import sympy as sp
from fractions import Fraction as Fr
from common import (
    ROOTS, INDEX, DAY, BVEC, W_STD, TL, PN, IDX, PAIRS, L0, LB0, MOV, EPS0,
    places, cls, ckey, act, add, sub, neg, inner, inner_q
)
from physics import tick

def sgm(eps, r):
    return eps(r, neg(r))

def form(rows, cols, phi, eps):
    F = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                r = neg(add(a, b))
                if r in phi:
                    F[i, j] = eps(a, b) * sgm(eps, r) * phi[r]
    return F

def test_pert(label, M0, dM, eps_val=sp.Rational(1, 100)):
    """Test both symbolic O(eps) and numeric eps=1/100 + multiplicative vs additive on M0."""
    eps = sp.Symbol("eps", real=True)
    M_p = M0 + eps * dM
    det_p = sp.simplify(M_p.det())
    M_num = M0 + eps_val * dM
    det_num = sp.simplify(M_num.det())
    # Numerical eigenvalues via numpy eigvalsh for instant, unambiguous splitting check,
    # plus exact polynomial check only when rational!
    import numpy as np
    H_num = M_num * M_num.H
    Hn_np = np.array(H_num.evalf(30), dtype=complex)
    ev_np = sorted(float(x) for x in np.linalg.eigvalsh(Hn_np).real)
    # Also check exact H_num characteristic polynomial cleanly when integer/rational:
    has_double = abs(ev_np[2] - ev_np[1]) < 1e-12
    zero_lifted = (det_num != 0)
    print(f"\n  Ingredient: {label}")
    print(f"    det(M0 + eps dM) = {det_p}")
    print(f"    zero lifted (0 -> nonzero)? {zero_lifted} | remaining degeneracy m_2==m_3? {has_double}")
    print(f"    at eps=1/100: sorted m^2 eigenvalues = {[round(x, 8) for x in ev_np]} (r^2 baseline = 38)")

def main():
    print("=== D3: WHAT WOULD LIFT A DEGENERACY IN UP-TYPE M_u ===")
    C1_col = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == "Q"))[0]
    C1_bar = tuple(-x for x in C1_col)
    QU3 = sorted([r for r in ROOTS if TL[r].kind == "Q" and TL[r].charge == Fr(2, 3) and ckey(r) == C1_col and places(r)[0] in ("1","2","3")],
                 key=lambda r: IDX[places(r)[0]])
    UC3 = sorted([r for r in ROOTS if TL[r].kind == "u^c" and ckey(r) == C1_bar and places(r)[0] in ("1","2","3")],
                 key=lambda r: IDX[places(r)[0]])
    QD3 = sorted([r for r in ROOTS if TL[r].kind == "Q" and TL[r].charge == Fr(-1, 3) and ckey(r) == C1_col and places(r)[0] in ("1","2","3")],
                 key=lambda r: IDX[places(r)[0]])
    DC3 = sorted([r for r in ROOTS if TL[r].kind == "d^c" and ckey(r) == C1_bar and set(places(r)).issubset({"1","2","3"})],
                 key=lambda r: [IDX[p] for p in places(r)])
    assert len(QU3) == 3 and len(UC3) == 3 and len(QD3) == 3 and len(DC3) == 3

    a, b, c, h = sp.symbols("a b c h", real=True)
    phi_abc = {LB0[("2", "3")]: a, LB0[("1", "3")]: b, LB0[("1", "2")]: c}
    Mu_sym = form(QU3, UC3, phi_abc, EPS0)
    print("Symbolic 3x3 M_u on C1 {1,2,3} from CRY-1626:")
    print(sp.pretty(Mu_sym))

    # Also check CRY-1629 M_d on C1 {1,2,3} with h on L0[('4','X')] (+ a,b,c inside 1,2,3):
    phi_all4_d = {L0[("2", "3")]: a, L0[("1", "3")]: b, L0[("1", "2")]: c, L0[("4", "X")]: h}
    Md_sym = form(QD3, DC3, phi_all4_d, EPS0)
    print("\nSymbolic 3x3 M_d on C1 (Q_{1,2,3} x d^c_{12,13,23}) with L0 on {12,13,23,4X}:")
    print(sp.pretty(Md_sym))

    # Numeric rational benchmark for clean degeneracy checks: (a,b,c) = (2,3,5) -> r^2 = 38, Mu0 = Mu_sym.subs({a:2,b:3,c:5})
    M0 = Mu_sym.subs({a: 2, b: 3, c: 5})
    print(f"\nBaseline M0 at (a,b,c)=(2,3,5): singular^2 = {[str(x) for x in sorted((M0*M0.H).eigenvals().keys(), key=float)]}")

    # 1. Lifted mirror CRY-1632 (1 mirror rank-1 on (1,1) vs 2 mirrors diag(d1, d2, 0)):
    test_pert("1a. Single lifted mirror CRY-1632: rank-1 diag(1, 0, 0)", M0, sp.diag(1, 0, 0))
    test_pert("1b. Two lifted mirrors CRY-1632: diag(1, 3, 0)", M0, sp.diag(1, 3, 0))
    # Also note CRY-1632 projection directly (without M0 off-diags, or pure 2 mirrors on {1,2} {3,4}):
    # From C1 + 2 mirrors on {1,2} {3,4}: CRY-1632 gives (a, b, 0) in up and (b, a, sqrt(a^2+b^2)) in down.

    # 2. B1 body m^2 = 12 f^2:
    # Q has f = +-1 (m^2 = 12), u^c has f = 4 (m^2 = 192); constant across {1,2,3}!
    test_pert("2a. B1 body m^2 (multiplicative uniform: dM = M0)", M0, M0)
    test_pert("2b. B1 body m^2 (additive uniform diag: dM = I_3)", M0, sp.eye(3))

    # 3. A5 ring-of-five phases: exact Q(sqrt(5))[I] using COS_TAB, SIN_TAB (from A5)
    BITS = {r: tick.bits(r) for r in ROOTS}
    s5 = sp.sqrt(5)
    COS5 = {0: sp.Integer(1), 1: (s5-1)/4, 2: -(s5+1)/4, 3: -(s5+1)/4, 4: (s5-1)/4}
    SIN5 = {0: sp.Integer(0), 1: sp.sqrt(10+2*s5)/4, 2: sp.sqrt(10-2*s5)/4, 3: -sp.sqrt(10-2*s5)/4, 4: -sp.sqrt(10+2*s5)/4}
    def C1_re_im(r):
        g = BITS[r]
        s = [sum(g[m + 5 * b] for b in range(6)) for m in range(5)]
        re = sp.expand(sum(s[m] * COS5[m] for m in range(5)) / 30)
        im = sp.expand(-sum(s[m] * SIN5[m] for m in range(5)) / 30)
        return re, im
    D_a5_cos = sp.zeros(3, 3)
    D_a5_exp = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            if M0[i, j] != 0:
                rq, iq = C1_re_im(QU3[i])
                ru, iu = C1_re_im(UC3[j])
                # Note: phase of cQ * conj(cU) = (rq + I*iq)*(ru - I*iu) / (|cQ|*|cU|)
                nq = sp.simplify(sp.sqrt(sp.expand(rq*rq + iq*iq)))
                nu = sp.simplify(sp.sqrt(sp.expand(ru*ru + iu*iu)))
                re_p = sp.simplify((rq*ru + iq*iu) / (nq * nu))
                im_p = sp.simplify((iq*ru - rq*iu) / (nq * nu))
                D_a5_cos[i, j] = re_p * M0[i, j]
                D_a5_exp[i, j] = (re_p + sp.I * im_p) * M0[i, j]
    print("\n  A5 entrywise factors on M0 (cos Delta c):", [[str(sp.simplify(D_a5_cos[i,j]/M0[i,j])) if M0[i,j]!=0 else "0" for j in range(3)] for i in range(3)])
    test_pert("3a. A5 ring-of-five cos(Delta c_1) modulating M0", M0, D_a5_cos)
    test_pert("3b. A5 ring-of-five complex e^{i Delta c_1} modulating M0", M0, D_a5_exp)

    # 4. A7 hinge height e^{Delta phi} = sqrt(12/7) for u-channel (constant across {1,2,3}):
    test_pert("4. A7 hinge height e^{Delta phi} = sqrt(12/7) (constant)", M0, sp.sqrt(sp.Rational(12, 7)) * M0)

    # 5. A6 discrete first-crossing t_h^{exact}:
    def disc_th(a_r, b_r, h_r):
        lvL, lvR = [0], [0]
        for t in range(120):
            lvL.append(lvL[-1] - BITS[a_r][t % DAY])
            lvR.append(lvR[-1] - BITS[b_r][t % DAY])
        fh = abs(tick.day_sum(h_r))
        return next(t for t in range(1, 121) if abs(lvL[t] - lvR[t]) >= fh)
    D_a6_mult = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            if M0[i, j] != 0:
                h_r = neg(add(QU3[i], UC3[j]))
                D_a6_mult[i, j] = disc_th(QU3[i], UC3[j], h_r) * M0[i, j]
    print("\n  A6 discrete t_h^{exact} weights on (i,j):", [[int(D_a6_mult[i,j]/M0[i,j]) if M0[i,j]!=0 else 0 for j in range(3)] for i in range(3)])
    test_pert("5a. A6 discrete t_h^{exact} multiplying M0", M0, D_a6_mult)
    # Also test additive diagonal with A6 place-values (e.g. e-channel {7,8,10}, u-channel {8,8,20}):
    test_pert("5b. A6 u-values diag(8, 8, 20) additive", M0, sp.diag(8, 8, 20))
    test_pert("5c. A6 e-values diag(7, 8, 10) additive", M0, sp.diag(7, 8, 10))

    # 6. A1 ripple energy r (constant on TL Q and u^c):
    test_pert("6. A1 ripple energy r (constant across places)", M0, M0)

    # 7. A3 directed skew invariant <a, Wb> - <b, Wa>:
    D_a3 = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            if M0[i, j] != 0:
                sk = inner(QU3[i], act(W_STD, UC3[j])) - inner(UC3[j], act(W_STD, QU3[i]))
                D_a3[i, j] = sk * sp.Integer(1) # additive or multiplicative? Check both!
    print("\n  A3 directed skew matrix <Q_i, W u^c_j> - <u^c_j, W Q_i>:", D_a3.tolist())
    test_pert("7a. A3 directed skew additive on M0", M0, D_a3)
    D_a3_mult = sp.Matrix(3, 3, lambda i, j: D_a3[i, j] * M0[i, j])
    test_pert("7b. A3 directed skew multiplying M0", M0, D_a3_mult)

if __name__ == "__main__":
    main()
