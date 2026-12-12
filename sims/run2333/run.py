"""Run 2333: hydrogen's charge close up, and the open modes against NIST's ground multiplicities."""
from physics.matter import valence as V

q, a = V.enclosed_charge((0.5, 1.0, 2.0, 3.0, 4.0, 6.0))
print("own size a (sites):", round(a, 3), " Q(rho a):", [round(x, 4) for x in q])
for places in (1, 3, 5):
    print("level of", places, "places, S^2:", [str(V.level_spin_squared(places, k)) for k in range(2 * places + 1)])
for z in range(1, 37):
    print(z, [(l, k) for l, _, k in V.occupation(z)][-1], "2S+1 modes", V.multiplicity(z), "NIST", V.nist_multiplicity(z))
