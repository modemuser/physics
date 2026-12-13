"""Run 2331: what passes between nucleons, and what arrives on the other side of the modem."""
import itertools
from physics.modem import screen
from physics.nuclei.force import exchange as NF

pr = NF.passing_roots()
print("passing roots:", {k: len(v) for k, v in pr.items()})
print("carriers of a mover:", NF.carriers(pr["keep_kind"][0]), " of W:", NF.carriers(pr["change_kind"][0]))
print("carriers of H:", NF.carriers(NF.nucleon_number_direction()))
print("movers on the links:", {screen.pi5(m) for m in pr["keep_kind"]})
p, n = NF.protons(), NF.neutrons()
for name, a_set, b_set, same in (("pp", p, p, True), ("nn", n, n, True), ("pn", p, n, False)):
    pairs = itertools.combinations(a_set, 2) if same else itertools.product(a_set, b_set)
    kinds = {screen.causal_kind(tuple(x + y for x, y in zip(screen.pi5(a), screen.pi5(b)))) for a, b in pairs}
    print(name, kinds)
for name, z, k in (("d", 1, 1), ("t", 1, 2), ("He3", 2, 1), ("He4", 2, 2), ("Li6", 3, 3), ("O16", 8, 8)):
    print(name, NF.on_the_links(z, k), "norm", NF.link_norm(z, k), "= -6ZN", -6 * z * k)
