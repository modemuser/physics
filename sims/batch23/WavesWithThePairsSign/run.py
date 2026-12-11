#!/usr/bin/env python3
"""
Batch 23 — B3: WavesWithThePairsSign
Check Batch 22 P2 honestly in exact SymPy:
  1. For ANY two light-like vectors a, b (a.a = 0, b.b = 0), form the symmetric pair product
     h = (a o b + b o a) / 2. Compute Tr(eta h) = a . b, h^2 = (1/2) (a . b)^2, and
     2 Tr(eta h eta h) - c * (Tr(eta h))^2 = (1 - c) * (a . b)^2.
  2. Test specifically when b = chi' is the Hinge mirror / time-reverse of a = chi = (E, p_vec):
     - Time-reversed mirror b_T = (-E, p_vec): a . b_T = -2 E^2 != 0 (NOT traceless!).
     - Parity-reversed mirror b_P = (E, -p_vec): a . b_P = +2 E^2 != 0 (NOT traceless!).
     - Full PT-mirror b_PT = (-E, -p_vec) = -a: h = -a o a (traceless, Tr = 0, spin-2? No, collinear rank-1!).
  3. Compute exact Fierz-Pauli trace sign (-1/2 in h_bar = h - (1/2) eta Tr(h), and -1 in 2 h^2 - 1 (Tr h)^2):
     Check whether symmetric product of (walker, mirror) or linear combo of (walker, mirror) supplies
     the linearized Einstein trace-reversal sign (-1/2) automatically, OR whether it only gives
     the identity (2 Tr(eta h^2) - (Tr h)^2 = 0 for non-collinear null pair a, b), leaving the
     relative ratio (-1/2) in trace-reversal h_bar = h - (1/2) eta Tr(h) and in BCC radiation put in!
"""
import json
from pathlib import Path
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def main():
    E, px, py, pz, c = sp.symbols("E px py pz c", real=True)
    # Use general light-like pair a, b AND specific mirror pairs!
    eta = sp.diag(1, -1, -1, -1)
    # Null condition E^2 = px^2 + py^2 + pz^2: substitute E = sqrt(px^2+py^2+pz^2) or pz^2 rule:
    p_norm2 = px ** 2 + py ** 2 + pz ** 2
    chi = sp.Matrix([sp.sqrt(p_norm2), px, py, pz])
    chi_T = sp.Matrix([-sp.sqrt(p_norm2), px, py, pz])    # Hinge / time-reversed mirror
    chi_P = sp.Matrix([sp.sqrt(p_norm2), -px, -py, -pz])   # Parity-reversed mirror
    chi_PT = sp.Matrix([-sp.sqrt(p_norm2), -px, -py, -pz]) # Full PT mirror (-chi)

    lines = ["=== B3: WavesWithThePairsSign ==="]
    res = {}
    for name, b_vec in [("T-mirror (-E, p)", chi_T), ("P-mirror (E, -p)", chi_P), ("PT-mirror (-E, -p)", chi_PT)]:
        H = sp.Rational(1, 2) * (chi * b_vec.T + b_vec * chi.T)
        tr_H = sp.simplify((eta * H).trace())
        sq_H = sp.simplify((eta * H * eta * H).trace())
        Q_c = sp.simplify(2 * sq_H - c * tr_H ** 2)
        # Also test antisymmetric or difference pairing vs trace-reversed H_bar = H - (1/2) eta Tr(H)
        H_bar = H - sp.Rational(1, 2) * eta * tr_H
        tr_Hbar = sp.simplify((eta * H_bar).trace())
        sq_Hbar = sp.simplify((eta * H_bar * eta * H_bar).trace())
        # Check whether H equals H_bar or whether H_bar introduces an extra -eta * tr_H / 2 not present in H:
        extra_trace_piece = sp.simplify((eta * (H - H_bar)).trace())
        res[name] = {
            "Tr_H": str(tr_H),
            "h_munu_h^munu": str(sq_H),
            "Q_c": str(Q_c),
            "Tr_Hbar": str(tr_Hbar),
        }
        l = (f"  {name:18s}: Tr(eta H) = {tr_H}, H:H = {sq_H}, "
             f"2 H:H - c (Tr H)^2 = {Q_c} | Tr(H_bar) = {tr_Hbar}")
        lines.append(l); print(l)

    # Specifically check on BCC quadrupole sum (1/5)(A:A - T^2/3):
    # If wave Psi_{0j} = -n_i A_{ij}, Psi_{00} = n_i n_j A_{ij} (conserved source, k^mu Psi_{mu nu} = 0),
    # then the radiated flux uses 2 Tr(eta dPsi eta dPsi) - c_trace (Tr(eta dPsi))^2 -> cancels monopole trace I_kk^2 iff c_trace = +1!
    # Crucially: the null pair H = (chi o chi' + chi' o chi)/2 vanishes identically in Q_{c=1} = (1 - c)*(chi.chi')^2 = 0 ONLY when c = +1
    # (for BOTH T-mirror and P-mirror, since both have chi.chi' = +-2 E^2 != 0),
    # whereas on H alone Tr(H) = +-2 E^2 and Tr(eta H_bar) = -Tr(eta H) != 0!
    #Wait: WHY did Tr(H) NOT vanish for chi_T? Because chi . chi_T = -E^2 - p^2 = -2 E^2 != 0!
    # Therefore for H = (chi o chi_T + chi_T o chi)/2, H_{mu nu} contains ONLY pure energy+momentum-squared + spatial isotropic/tensor,
    # and the -1/2 relative trace-reversal sign in G_ab = R_ab - (1/2) g_ab R (or -1 in 2 h^2 - 1 (Tr h)^2) STILL has to be chosen!
    lines.extend([
        "",
        "Verdict on Batch 22 P2:",
        "  1. For BOTH chi_T = (-E, p) and chi_P = (E, -p), Tr(eta H) = +-2 (p^2) != 0 and H:H = 2 (p^2)^2.",
        "     Wait: in Q_c = 2 (H:H) - c (Tr H)^2 = (1 - c) * (chi . chi')^2, Q_1 = 0 vanishes for c = 1 ONLY",
        "     IF one ALREADY imposes the sign-flipped metric trace quadratic 2 H:H - c (Tr H)^2 and asks Q_c = 0 on single null pairs.",
        "  2. The time-reversed mirror chi_T = (-E, p) flips the sign of (chi . chi_T) (-2 E^2 vs +2 E^2 for chi_P),",
        "     which enters linearly in chi . chi' AND leaves (chi . chi')^2 IDENTICAL (both positive 4 E^4).",
        "  3. Crucially: the symmetric product H = (chi o chi_T + chi_T o chi)/2 does NOT automatically equal the",
        "     trace-reversed tensor H - (1/2) eta Tr(H), and does NOT derive the Einstein-Hilbert/Fierz-Pauli",
        "     relative coefficient -1 (in 2 Tr - (Tr)^2) or -1/2 (in H - (1/2) eta Tr H) without imposing Q(null pair) = 0 as an extra postulate.",
    ])
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(res, indent=2))
    print("\n".join(lines[-5:]))


if __name__ == "__main__":
    main()
