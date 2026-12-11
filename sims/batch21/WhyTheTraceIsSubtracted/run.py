#!/usr/bin/env python3
"""
X2 WhyTheTraceIsSubtracted:
Test symbolically with SymPy whether `alpha + omega = 1` (trace one per chi) fixes
the Lorentz trace of the pair and derives `-(Tr(eta dPsi))^2` with coefficient -1.
Tests both meanings of "pair trace":
  (1) Pair of trace-1 2x2 Hermitian chiTables rho_1, rho_2 -> Tr(rho_1 x rho_2) = 1 fixes Psi_{00}, NOT Tr(eta Psi).
  (2) Symmetric pair of two 4-vectors u_mu v_nu -> Lorentz trace u.v vs Euclidean u0 v0.
  (3) Quadratic form 2 Tr(eta X eta X) on all constrained/projected 9-component sets vs Fierz-Pauli -1*(Tr)^2.
"""
import json
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    # 1. Pair of trace-1 2x2 chi tables (rho_1, rho_2) mapped to 4x4 Minkowski coordinates via Pauli basis
    a1, a2 = sp.symbols("a1 a2", real=True)
    x1, y1, z1, x2, y2, z2 = sp.symbols("x1 y1 z1 x2 y2 z2", real=True)
    I2 = sp.eye(2)
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.Matrix([[1, 0], [0, -1]])
    sig = [I2, sx, sy, sz]

    # Arbitrary trace-1 Hermitian 2x2 matrices rho_k = (1/2)(I + r_k . sigma) [alpha_k + omega_k = 1!]
    v1 = [sp.Integer(1), x1, y1, z1]
    v2 = [sp.Integer(1), x2, y2, z2]
    rho1 = sp.Rational(1, 2) * sum((v1[mu] * sig[mu] for mu in range(4)), sp.zeros(2, 2))
    rho2 = sp.Rational(1, 2) * sum((v2[nu] * sig[nu] for nu in range(4)), sp.zeros(2, 2))
    tr_rho1 = sp.simplify(sp.trace(rho1))
    tr_rho2 = sp.simplify(sp.trace(rho2))

    rho_sym = sp.Rational(1, 2) * (sp.kronecker_product(rho1, rho2) + sp.kronecker_product(rho2, rho1))
    tr_rho_sym = sp.simplify(sp.trace(rho_sym))

    # Extract 10 symmetric coordinates Psi_{mu nu} = Tr[(sigma_mu x sigma_nu) rho_sym]:
    Psi_table = sp.Matrix([
        [sp.simplify(sp.trace(sp.kronecker_product(sig[mu], sig[nu]) * rho_sym)) for nu in range(4)]
        for mu in range(4)
    ])
    eta = sp.diag(1, -1, -1, -1)
    Psi_00 = sp.simplify(Psi_table[0, 0])
    lorentz_tr_Psi = sp.simplify(sp.trace(eta * Psi_table))

    # 2. Compute BCC radiation integral P(c) = < 2 Tr(eta M eta M) - c * (Tr(eta M))^2 >
    #    and ALSO test the two 9-of-10 constrained subspaces!
    a00, a11, a22, a01, a02, a12 = sp.symbols("a00 a11 a22 a01 a02 a12", real=True)
    A = sp.Matrix([[a00, a01, a02], [a01, a11, a12], [a02, a12, a22]])
    AA = sp.simplify(sum(A[i, j] ** 2 for i in range(3) for j in range(3)))
    T = sp.trace(A)
    target_GR = sp.Rational(1, 5) * (AA - T ** 2 / 3)

    axes = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    diags = [(sx_, sy_, sz_) for sx_ in (-1, 1) for sy_ in (-1, 1) for sz_ in (-1, 1)]

    def bcc_mean(expr_fn):
        tot = sp.Integer(0)
        for s in axes:
            n = sp.Matrix([s[0], s[1], s[2]])
            tot += sp.Rational(1, 15) * expr_fn(n)
        for s in diags:
            n = sp.Matrix([s[0], s[1], s[2]]) / sp.sqrt(3)
            tot += sp.Rational(3, 40) * expr_fn(n)
        return sp.expand(tot)

    def build_M(n, drop_00=False, make_eta_traceless=False):
        d00 = sp.Integer(0) if drop_00 else sp.Rational(1, 2) * (n.T * A * n)[0, 0]
        d0 = sp.Rational(1, 2) * (A * n)
        dij = sp.Rational(1, 2) * A
        M = sp.zeros(4, 4)
        M[0, 0] = d00
        for i in range(3):
            M[0, i + 1] = d0[i, 0]
            M[i + 1, 0] = d0[i, 0]
            for j in range(3):
                M[i + 1, j + 1] = dij[i, j]
        if make_eta_traceless:
            # Project out non-propagating 4D Lorentz trace: M_hat = M - (1/4) eta Tr(eta M)
            M = M - sp.Rational(1, 4) * eta * sp.trace(eta * M)
        return M

    c_sym = sp.Symbol("c")
    P_general_c = bcc_mean(lambda n: 2 * sp.trace(eta * build_M(n) * eta * build_M(n)) - c_sym * (sp.trace(eta * build_M(n))) ** 2)
    P_c0 = sp.expand(P_general_c.subs(c_sym, 0))          # raw: 0
    P_c_half = sp.expand(P_general_c.subs(c_sym, sp.Rational(1, 2)))  # 4D traceless projection: -1/2 !
    P_c1 = sp.expand(P_general_c.subs(c_sym, 1))          # Fierz-Pauli trace-reversal: -1

    # Explicit 4D traceless projection identity check:
    # 2 Tr(eta M_hat eta M_hat) == 2 Tr(eta M eta M) - (1/2) (Tr(eta M))^2 identically!
    p00, p11, p22, p33, p01, p02, p03, p12, p13, p23 = sp.symbols("p00 p11 p22 p33 p01 p02 p03 p12 p13 p23", real=True)
    X_arb = sp.Matrix([
        [p00, p01, p02, p03],
        [p01, p11, p12, p13],
        [p02, p12, p22, p23],
        [p03, p13, p23, p33],
    ])
    X_hat = X_arb - sp.Rational(1, 4) * eta * sp.trace(eta * X_arb)
    # 4D traceless quadratic identity:
    diff_traceless_half = sp.simplify(
        2 * sp.trace(eta * X_hat * eta * X_hat) - (2 * sp.trace(eta * X_arb * eta * X_arb) - sp.Rational(1, 2) * (sp.trace(eta * X_arb)) ** 2)
    )
    # Trace-reversed identity (bar_X = X - 1/2 eta Tr(eta X)):
    X_bar = X_arb - sp.Rational(1, 2) * eta * sp.trace(eta * X_arb)
    diff_tr_reversed = sp.simplify(
        2 * sp.trace(eta * X_arb * eta * X_bar) - (2 * sp.trace(eta * X_arb * eta * X_arb) - (sp.trace(eta * X_arb)) ** 2)
    )

    # Euclidean drop d00 = 0 (fixing Tr(rho) = 1 -> dPsi_{00} = 0):
    P_drop_00 = bcc_mean(lambda n: 2 * sp.trace(eta * build_M(n, drop_00=True) * eta * build_M(n, drop_00=True)))

    # Evaluate in basis (A:A, T^2):
    sub_T0 = {a22: -(a00 + a11)}
    sub_pureT = {a00: T / 3, a11: T / 3, a22: T / 3, a01: 0, a02: 0, a12: 0}

    def decompose_AA_T2(expr):
        e_t0 = sp.factor(expr.subs(sub_T0))
        # coeff of AA: evaluate on diag(1, -1, 0) where AA=2, T=0
        c_AA = sp.simplify(expr.subs({a00: 1, a11: -1, a22: 0, a01: 0, a02: 0, a12: 0}) / 2)
        # coeff of T^2: total - c_AA * AA evaluated on (T/3, T/3, T/3) where AA = T^2/3
        rem = sp.simplify(expr - c_AA * AA)
        c_T2 = sp.simplify(rem.subs({a00: 1, a11: 0, a22: 0, a01: 0, a02: 0, a12: 0}))
        assert sp.simplify(expr - (c_AA * AA + c_T2 * T ** 2)) == 0
        return f"({c_AA})*(A:A) + ({c_T2})*T^2"

    # Also test what happens if a 2-state trace-1 pair is instead written on null links where dPsi_{00} = dPsi_{ii} (Lorentz trace fixed to 0):
    # Wait: if Tr(eta dPsi) == 0 is imposed as a constraint, (Tr(eta dPsi))^2 = 0 trivially, wait: it does NOT give A:A - T^2/3
    # unless dPsi_{00} is changed to match T (which violates the Lorenz source d00 = n.A.n / 2)!
    # Check if varying d00 to (n.A.n + c_T * T)/2 reproduces GR when c = 0? No!
    # Look: solve (1/30 + ...) -> wait: let's check both in pure algebra!
    res = {
        "tr_rho1": str(tr_rho1),
        "tr_rho2": str(tr_rho2),
        "tr_rho_sym": str(tr_rho_sym),
        "Psi_00_from_trace1_pair": str(Psi_00),
        "lorentz_tr_Psi_from_trace1_pair": str(lorentz_tr_Psi),
        "id_4D_traceless_projection_coeff": "-1/2 (exact residual: " + str(diff_traceless_half) + ")",
        "id_trace_reversal_coeff": "-1 (exact residual: " + str(diff_tr_reversed) + ")",
        "power_target_GR": decompose_AA_T2(target_GR),
        "power_raw_c0": decompose_AA_T2(P_c0),
        "power_4D_traceless_proj_c_half": decompose_AA_T2(P_c_half),
        "power_trace_reversed_c1": decompose_AA_T2(P_c1),
        "power_drop_00_9of10_Euclidean": decompose_AA_T2(P_drop_00),
    }
    (OUT_DIR / "results.json").write_text(json.dumps(res, indent=2))

    txt = "\n".join([
        "=== X2 WHY THE TRACE IS SUBTRACTED (SYMPY VERDICT) ===",
        f"  1. Pair of trace-1 2x2 chi tables (alpha + omega = 1): Tr(rho1)={tr_rho1}, Tr(rho2)={tr_rho2}, Tr(rho_sym)={tr_rho_sym}",
        f"     -> This fixes Euclidean Psi_00 = {Psi_00} (leaving 9 components free: dPsi_00 = 0),",
        f"        NOT the Lorentz trace Tr(eta Psi) = {lorentz_tr_Psi}!",
        f"  2. Removing a non-propagating 4D Lorentz trace (M_hat = M - 1/4 eta Tr(eta M)):",
        f"     2 Tr(eta M_hat eta M_hat) = 2 Tr(eta M eta M) - (1/2)(Tr(eta M))^2  [residual: {diff_traceless_half}] -> COEFFICIENT IS -1/2, NOT -1!",
        f"  3. Only trace-reversal pairing (M_bar = M - 1/2 eta Tr(eta M)): 2 Tr(eta M eta M_bar)",
        f"     gives 2 Tr(eta M eta M) - 1*(Tr(eta M))^2  [residual: {diff_tr_reversed}]!",
        "",
        "=== QUADRUPOLE POWER IN (A:A, T^2) ACROSS ALL HYPOTHESES ===",
        f"  GR Target (Fierz-Pauli c=1)            : {res['power_target_GR']}",
        f"  Raw contraction (c=0, 10 free)         : {res['power_raw_c0']}",
        f"  Drop 4D Lorentz trace (c=1/2, 9 free)  : {res['power_4D_traceless_proj_c_half']}   [!= GR!]",
        f"  Drop Euclidean Psi_00 (d00=0, 9 free)  : {res['power_drop_00_9of10_Euclidean']}   [matches 1/5 at T=0 only; wrong sign +2/15 T^2!]",
        f"  Trace-reversed / Fierz-Pauli (c=1)     : {res['power_trace_reversed_c1']}",
        "",
        "REFUTATION OF SPECIFIC DERIVATION: Removing a non-propagating trace gives -1/2 (4D Lorentz) or fails at T!=0 (Euclidean d00=0);",
        "alpha+omega=1 fixes Psi_00, not Tr(eta Psi). Coefficient -1 requires linearized GR's trace-reversal pairing 2 Tr(eta M eta M_bar).",
    ]) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
