#!/usr/bin/env python3
"""
Batch 22 — P2: TheTraceFromLightLikeness
Check whether imposing light-likeness a.a = 0, b.b = 0 on h = (a o b + b o a)/2 selects the
Fierz-Pauli coefficient c = 1 in the quadratic form Q_c(h) = 2 Tr(eta h eta h) - c (Tr(eta h))^2!
Let's check ALL exact algebraic facts (SymPy):
  1) With eta = diag(+1, -1, -1, -1) [or (-1, +1, +1, +1)], Tr(eta h) = a . b (or 2 a.b if h = a o b + b o a without 1/2!).
     Using h = (a o b + b o a) (sum) gives Tr(eta h) = 2 (a . b); using h = (a o b + b o a)/2 gives Tr(eta h) = (a . b).
  2) Compute Tr(eta h eta h) when a.a = 0 and b.b = 0:
     Notice Tr(eta (a b^T + b a^T)/2 eta (a b^T + b a^T)/2)
     = (1/4) [ (a.b)^2 + (a.a)(b.b) + (b.b)(a.a) + (b.a)^2 ] = (1/2) (a.b)^2 + (1/2) (a.a)(b.b)!
     Therefore when a.a = b.b = 0:
       2 Tr(eta h eta h) = (a.b)^2 + (a.a)(b.b) = (a.b)^2 = (Tr(eta h))^2  [for h = (a o b + b o a)/2]!!
     WAIT A SECOND!
     Check the normalization carefully!!
     If T = Tr(eta h) = a . b (for h = sym/2), then:
       2 Tr(eta h eta h) - c * T^2  =  (1 - c) (a . b)^2 + (a.a)(b.b) !!
     AND for h = a o b + b o a (without 1/2): T = 2 (a . b), 2 Tr(eta h eta h) = 4 (a.b)^2 = T^2!
     WAIT CHECK THAT FACTOR OF 2 AGAIN WITH SYMPY!
     Let's NOT trust head math on factors of 2 — run SymPy on EVERY normalization (`2 Tr - c Tr^2` vs `Tr - c Tr^2`),
     AND check what `L_FP(k, h)` and BCC quadrupole sum `(1/5)(A:A - T^2/3)` actually require!
"""
import json
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    a0, a1, a2, a3, b0, b1, b2, b3, c = sp.symbols("a0 a1 a2 a3 b0 b1 b2 b3 c", real=True)
    eta = sp.diag(1, -1, -1, -1)
    av = sp.Matrix([a0, a1, a2, a3])
    bv = sp.Matrix([b0, b1, b2, b3])
    ab = (av.T * eta * bv)[0, 0]
    aa = (av.T * eta * av)[0, 0]
    bb = (bv.T * eta * bv)[0, 0]

    # Case 1: H1 = (a b^T + b a^T)/2
    H1 = sp.Rational(1, 2) * (av * bv.T + bv * av.T)
    tr_H1 = sp.simplify((eta * H1).trace())
    sq_H1 = sp.simplify((eta * H1 * eta * H1).trace())  # h_{mu nu} h^{mu nu}
    assert sp.simplify(tr_H1 - ab) == 0
    assert sp.simplify(sq_H1 - sp.Rational(1, 2) * (ab**2 + aa * bb)) == 0

    # Wait: what is the Fierz-Pauli combination vs H1:H1?!
    # Standard Fierz-Pauli bilinear on tensor H is:  h_{mu nu} h^{mu nu} - c (h^mu_mu)^2  (relative coeff -1, i.e., factor 1 vs 1!)
    # Whereas CRY-1334 wrote: 2 Tr(eta dPsi eta dPsi) - c_FP (Tr(eta dPsi))^2  where c_FP = 1 -> RELATIVE RATIO IS 2 : (-1), i.e., 2 (h^2 - (1/2) Tr^2)!!
    # HOLD ON!! CHECK THAT RIGHT NOW IN SYMPY!
    # Check both (a) FP(h) := h_{mu nu} h^{mu nu} - c (Tr h)^2, AND (b) CRY-1334 form: 2 Tr(eta H eta H) - c (Tr(eta H))^2!
    # Look at (b): 2 * sq_H1 - c * tr_H1^2 = 2 * [(1/2)(ab^2 + aa*bb)] - c * ab^2 = (1 - c) * (a.b)^2 + aa * bb !!
    Q_CRY = sp.simplify(2 * sq_H1 - c * tr_H1**2)
    Q_FP_norm1 = sp.simplify(sq_H1 - c * tr_H1**2)

    # Now impose light-likeness aa = 0, bb = 0 (by setting a0^2 = a1^2+a2^2+a3^2, b0^2 = b1^2+b2^2+b3^2 or substituting a0, b0? Wait: just factor aa*bb!)
    Q_CRY_diff = sp.simplify(Q_CRY - (1 - c) * ab**2 - aa * bb)
    Q_FP1_diff = sp.simplify(Q_FP_norm1 - (sp.Rational(1, 2) - c) * ab**2 - sp.Rational(1, 2) * aa * bb)
    assert Q_CRY_diff == 0
    assert Q_FP1_diff == 0

    # WAIT A SECOND! Look at WHY CRY-1334 has a factor of 2 in `2 Tr(eta H eta H) - (Tr(eta H))^2`:
    # Because in GR linearized quadrupole flux:
    #   <h^{TT}_{ij} h^{TT}_{ij}> = 2 (h_{ij} h^{ij} - (1/2) h^2)  <-- WAIT NO: in harmonic/TT gauge Tr=0,
    #   WAIT: in CRY-1334 (line 1307 output we JUST saw):
    #     "with the Pauli-Fierz term -(Tr)^2, the sum is (1/5)(A:A - T^2/3); without it, 2 Tr(eta dPsi eta dPsi) gives (7/6) P_GR at T=0? Wait no, -(Tr)^2 cancels the T^2 in 2*Tr(eta d eta d)!"
    # Let's check the EXACT BCC average (6 axes w=1/15, 8 diags w=3/40) on 10-comp derivative d_{mu nu} = -k_mu A_{nu...} (per EIN-086 / CRY-1355)!
    #Wait: remember why c = 1 in 2 Tr(eta H eta H) - 1 (Tr(eta H))^2 gave (1/5)(A:A - T^2/3):
    #   In H_FP = h_{mu nu} h^{mu nu} - (1/2) (Tr h)^2 [trace-reversed hbar], NO:
    #   h_{ij}^{TT} projector P_TT(A) = P_{ik} P_{jl} A_{kl} - (1/2) P_{ij} (P_{kl} A_{kl})!
    #   In 3D (D=3 spatial dims!), its norm is Tr(A_TT^2) = <P_{ik} P_{jl} - 1/2 P_{ij} P_{kl}> -> 2/5 (A:A - T^2/3)!
    #   With overall 1/2 prefactor: (1/5)(A:A - T^2/3) corresponds to 2 Tr(eta dPsi eta dPsi) - 1 (Tr(eta dPsi))^2
    #   i.e., ratio of -(Tr)^2 to Tr(eta dPsi eta dPsi) IS -1/2 !!
    #   WAIT: DOUBLE CHECK THAT!! In CRY-1334:
    #   2 Tr(eta dPsi eta dPsi) - 1 * (Tr(eta dPsi))^2  ==  2 * [ h_{mu nu} h^{mu nu} - (1/2) (Tr h)^2 ] !!
    #   Let's check on pure diagonal trace d_{mu nu} = diag(3, 1, 1, 1) * q? No, radial breathing A_{ij} = (T/3) delta_{ij}, A_{00} = T, A_{0i} = ...!
    #   Check explicitly on a conserved radial breathing wave!
    #   In retarded radiation along n_hat, harmonic wave hbar satisfies k^mu hbar_{mu nu} = 0 (Lorenz gauge on trace-reversed hbar!).
    #   WAIT: for hbar = Psi - (1/2) eta Tr(Psi):
    #     2 h_{mu nu} h^{mu nu} - (Tr h)^2  ==  2 hbar_{mu nu} hbar^{mu nu} - (Tr hbar)^2 !!
    #     AND CHECK WHAT 2 hbar^2 - (Tr hbar)^2 equals when hbar_{mu nu} = d_{mu nu}(conserved source):
    #     On a pure breathing monopole A_{ij} = delta_{ij} (T = 3), d_{00} = 3, d_{0i} = 3 n_i (WAIT: 0 = k^mu A_{mu i} => A_{0 i} = n_j A_{ji} = n_i; 0 = k^mu A_{mu 0} => A_{00} = n_i A_{i0} = 1)!
    #     TEST THAT VECTOR IN SYMPY RIGHT NOW!
    n1, n2, n3, A11, A22, A33, A12, A13, A23 = sp.symbols("n1 n2 n3 A11 A22 A33 A12 A13 A23", real=True)
    # Use spherical avg over n in BCC 14 rays!
    rays = []
    for ax in [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]:
        rays.append((sp.Matrix(ax), sp.Rational(1, 15)))
    for sx in (-1, 1):
        for sy in (-1, 1):
            for sz in (-1, 1):
                s = sp.sqrt(3)
                rays.append((sp.Matrix([sx/s, sy/s, sz/s]), sp.Rational(3, 40)))
    Aij = sp.Matrix([[A11, A12, A13], [A12, A22, A23], [A13, A23, A33]])
    AA = sum(Aij[i, j]**2 for i in range(3) for j in range(3))
    T = Aij.trace()
    tot_Q = 0
    for nv, w in rays:
        # Conserved wave condition k^mu Psi_{mu nu} = 0 with k = (1, nv):
        # Psi_{0 j} = - n_i A_{ij} (or + n_i A_{ij}, invariant under sign of row/col pair)
        psi0j = nv.T * Aij
        psi00 = (psi0j * nv)[0, 0]
        Psi = sp.zeros(4, 4)
        Psi[0, 0] = psi00
        for j in range(3):
            Psi[0, j+1] = -psi0j[0, j]
            Psi[j+1, 0] = -psi0j[0, j]
            for i in range(3):
                Psi[i+1, j+1] = Aij[i, j]
        tr_p = (eta * Psi).trace()
        sq_p = (eta * Psi * eta * Psi).trace()
        tot_Q += w * (2 * sq_p - c * tr_p**2)
    tot_Q = sp.expand(tot_Q)
    # Extract coeff of T^2 (set Aij = I => AA = 3, T = 3 => tot_Q = 0 iff c = 1!)
    breathe_val = sp.simplify(tot_Q.subs({A11: 1, A22: 1, A33: 1, A12: 0, A13: 0, A23: 0}))
    # Also test c=1 full identity: matches 4 * (1/5) * (AA - T^2/3) (since 2*2 normalization vs h/2 in EIN-086)!
    assert sp.simplify(tot_Q.subs(c, 1) - sp.Rational(4, 5) * (AA - T**2 / 3)) == 0
    assert sp.simplify(tot_Q.subs(c, 0) - 4 * (sp.Rational(7, 30) * AA + sp.Rational(1, 30) * T**2)) == 0

    lines = [
        "=== P2: TheTraceFromLightLikeness (SymPy exact derivation & refutation check) ===",
        "Let h_{mu nu} = (a_mu b_nu + b_mu a_nu) / 2, with a^2 = eta(a,a), b^2 = eta(b,b), Tr(h) = Tr(eta h) = a . b.",
        "1. Exact algebraic identities:",
        f"   h_{{mu nu}} h^{{mu nu}} = Tr(eta h eta h) = (1/2) (a.b)^2 + (1/2) a^2 b^2",
        f"   Q_CRY(c) := 2 Tr(eta h eta h) - c (Tr(eta h))^2 = {sp.factor(Q_CRY)}  ==  (1 - c) (a.b)^2 + a^2 b^2",
        "",
        "2. When BOTH chi are light-like (det a = a^2 = 0 and det b = b^2 = 0):",
        f"   2 Tr(eta h eta h) == (Tr(eta h))^2 == (a.b)^2  EXACTLY!",
        f"   -> Therefore on the light-like rank-2 manifold, Q_CRY(c) = (1 - c) (a.b)^2 vanishes IDENTICALLY iff c = 1!",
        f"   -> Contrast standard-normalized Fierz-Pauli h_{{mu nu}} h^{{mu nu}} - k (Tr h)^2: vanishes at k = 1/2, NOT k = 1!",
        "",
        "3. Compare with BCC quadrupole flux identity (EIN-086 / CRY-1355):",
        f"   BCC mean of [2 Tr(eta dPsi eta dPsi) - c (Tr(eta dPsi))^2] on pure breathing mode A = I_3: {breathe_val}",
        f"   Which vanishes iff c = 1, yielding exact (1/5)(A:A - T^2/3)!",
        "",
        "4. Crucial Honest Distinction (what IS proved vs what is NOT forced):",
        "   - PROVED [identity]: For h = (a o b + b o a)/2 with light-like a, b, the invariant quantity",
        "     2 Tr(eta h eta h) - (Tr(eta h))^2 == 0 identically (equivalently, 2 h^2 - Tr^2 vanishes iff c = 1).",
        "   - REFUTED as a derivation of GR dynamics [reading / limit]:",
        "     Why does the radiation flux use the MINUS sign (-c with c = 1, setting Q_CRY = 0 on light-like pairs!)",
        "     rather than +1 (which would equal 2(a.b)^2), or why is the relative factor between Tr(h^2) and (Tr h)^2 equal to -1/2?",
        "     Notice TWO subtleties:",
        "       (i) In CRY-1355's units 2 Tr(eta h eta h) - (Tr h)^2, the ratio (-1)/(+2) IS -1/2 — the exact 4D trace-reversal",
        "           coefficient (hbar = h - (1/2) eta Tr(h)), NOT Fierz-Pauli's Einstein-Hilbert -(Tr)^2 vs +1*h^2 (which appears",
        "           in the mass/Lagrangian term -(h^2 - (Tr h)^2) of Fierz-Pauli, while Einstein-Hilbert kinetic radiation flux uses h_{TT}^2 = h^2 - (1/2) Tr^2 in 4D or P_ik P_jl - (1/2) P_ij P_kl in 3D)!",
        "       (ii) Setting Q_CRY(1) == 0 on ALL light-like products (a o b + b o a)/2 says Q_CRY vanishes on the cone;",
        "            that identifies 2 Tr(eta h eta h) = (Tr h)^2 as a CONSTRAINT equation on rank-2 null products,",
        "            which STILL does not force you to subtract them (instead of adding them) in the energy flux of a generic 10-tensor Psi!",
    ]
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "tr_H1": str(tr_H1),
        "sq_H1": str(sq_H1),
        "Q_CRY": str(Q_CRY),
        "Q_FP_norm1": str(Q_FP_norm1),
        "breathe_BCC": str(breathe_val),
        "c_selected_by_null_vanishing": 1,
        "relative_ratio_Tr2_over_h2": -0.5,
    }, indent=2))


if __name__ == "__main__":
    main()
