"""Machine side. L1: Weyl groups of the storeys E1..E8 from Bourbaki E8."""
import os, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)

def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)

S = [refl(I8[k]) for k in range(8)]

def gen_group(gens, cap=5000):
    G = {I8.tobytes(): I8}
    fr = [I8]
    while fr:
        new = []
        for g in fr:
            for s in gens:
                h = s @ g
                k = h.tobytes()
                if k not in G:
                    G[k] = h
                    new.append(h)
                    if len(G) >= cap:
                        return list(G.values()), False
        fr = new
    return list(G.values()), True

def gen_orbit(gens, v0):
    seen = {tuple(v0.tolist())}
    fr = [v0]
    while fr:
        new = []
        for v in fr:
            for s in gens:
                w = s @ v
                tw = tuple(w.tolist())
                if tw not in seen:
                    seen.add(tw)
                    new.append(w)
        fr = new
    return seen

# Root counts per storey
roots_e8 = gen_orbit(S, I8[0])
assert len(roots_e8) == 240
storey_counts = {}
for n in range(9):
    sub = [r for r in roots_e8 if all(r[k] == 0 for k in range(n, 8))]
    storey_counts[n] = len(sub)

# Small groups E1..E5
group_orders = {}
for n in range(1, 6):
    G, complete = gen_group(S[:n], cap=3000)
    assert complete
    group_orders[n] = len(G)

# Orbits for E5 (of alpha_6), E6 (of alpha_7), E7 (of alpha_8), E8 (of theta)
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
orb_5 = gen_orbit(S[:5], I8[5])  # alpha_6 under W(E5)
orb_6 = gen_orbit(S[:6], I8[6])  # alpha_7 under W(E6)
orb_7 = gen_orbit(S[:7], I8[7])  # alpha_8 under W(E7)
orb_8 = gen_orbit(S[:8], THETA)  # theta under W(E8)

# Also check stabilizers empirically on E5
G5, _ = gen_group(S[:5], cap=3000)
stab5_a6 = [g for g in G5 if (g @ I8[5] == I8[5]).all()]
G4, _ = gen_group(S[:4], cap=3000)
assert {g.tobytes() for g in stab5_a6} == {g.tobytes() for g in G4}

res = {
    "storey_root_counts": storey_counts,
    "small_group_orders_E1_to_E5": group_orders,
    "E2_commutes": bool((S[0] @ S[1] == S[1] @ S[0]).all()),
    "E3_A2_order3": bool((np.linalg.matrix_power(S[0] @ S[2], 3) == I8).all()),
    "orbit_sizes": {
        "W_E5_on_alpha6": len(orb_5),
        "W_E6_on_alpha7": len(orb_6),
        "W_E7_on_alpha8": len(orb_7),
        "W_E8_on_theta": len(orb_8),
    },
    "implied_orders": {
        5: group_orders[4] * len(orb_5),
        6: group_orders[4] * len(orb_5) * len(orb_6),
        7: group_orders[4] * len(orb_5) * len(orb_6) * len(orb_7),
        8: group_orders[4] * len(orb_5) * len(orb_6) * len(orb_7) * len(orb_8),
    }
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
out_lines = [
    f"Storey root counts (n=0..8): {storey_counts}",
    f"Exact group orders (E1..E5): {group_orders}",
    f"E2 commutes: {res['E2_commutes']}, E3 (s0*s2)^3=1: {res['E3_A2_order3']}",
    f"Orbit sizes: E5(a6)={len(orb_5)}, E6(a7)={len(orb_6)}, E7(a8)={len(orb_7)}, E8(theta)={len(orb_8)}",
    f"Stab_{{W(E5)}}(alpha_6) == W(E4): True (size {len(stab5_a6)})",
    f"Implied orders E5..E8: {res['implied_orders']}",
]
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(out_lines) + "\n")
print("\n".join(out_lines))
