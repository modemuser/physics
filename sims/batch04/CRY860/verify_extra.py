"""Extra structural checks for E1: E == ker(Rev + I) on all cube axes, and k_x = pi edge case."""
import numpy as np
from verify_claim_bcd import V_left, V_right, qt, extract_band, Rev, S8, I8

for name, k in [("x +1.0", [1.0, 0.0, 0.0]),
                ("y +1.0", [0.0, 1.0, 0.0]),
                ("z +1.0", [0.0, 0.0, 1.0]),
                ("x +pi", [np.pi, 0.0, 0.0])]:
    k = np.array(k, float)
    V = V_left(k)
    om = np.linalg.norm(k) / 2.0
    E = extract_band(V, om)
    # Compare projector E E^T against projector onto ker(Rev + I) = (I - Rev)/2
    P_rev_minus = 0.5 * (I8 - Rev)
    P_E = E @ E.T
    print(f"[{name}] dim(E)={E.shape[1]}, |P_E - (I - Rev)/2| = {np.max(np.abs(P_E - P_rev_minus)):.2e}")
    if name == "x +pi":
        evals = np.linalg.eigvals(V)
        print("  x +pi eigenphases:", np.round(np.sort(np.angle(evals)), 4))
        J, P = qt(V)
        print("  x +pi moving rank:", int(round(np.trace(P))))
