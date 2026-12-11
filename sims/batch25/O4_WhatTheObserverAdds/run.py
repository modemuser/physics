"""O4: What the observer adds that the machine does not have (for the square).
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
items = [
    {"item": "Four null directions (1 - J of E12perp, sig (3,1))", "role": "turns 4 integer C4 daySums into spacetime coordinates (T, x, y, z)", "in_machine": False},
    {"item": "Quadratic interval e2 = sum_{i<j} f_i f_j", "role": "sorts 240 roots into 38 at rest, 2 zero, 144 time-like, 56 space-like, 0 light-like", "in_machine": False},
    {"item": "Space identification of (p1, p2, p3)", "role": "names {alpha1, alpha3, alpha2} as 3D colour-triangle / gluon-hexagon position axes", "in_machine": False},
    {"item": "Hinge map (alpha, omega) -> (theta, phi = (1/2)ln(omega/alpha), N = alpha/omega)", "role": "turns finite E8 counts/shares into logarithmic heights, clocks, and sin^2 lambda = 3/8", "in_machine": False},
    {"item": "Exponential/map amplification and PDG mass fitting", "role": "projects P7 copy-ordering integers onto physical lepton/quark masses", "in_machine": False},
    {"item": "Choice of Reading B vs Reading A species names", "role": "assigns u, d, e, nu, gauge names to the 240 unlabelled E8 vectors", "in_machine": False},
]
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"observer_additions": items, "count": len(items)}, f, indent=2)
print("O4 DONE:", len(items), "additions catalogued")
