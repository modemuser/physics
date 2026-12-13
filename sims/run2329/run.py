"""Run 2329: what two connected E8s exchange between nucleons."""
import itertools
from physics.nuclei.force import exchange as NF

P, N = NF.protons(), NF.neutrons()
print("b:", {NF.nucleon_number(r) for r in P + N}, " tau p:", {NF.kind(r) for r in P}, " tau n:", {NF.kind(r) for r in N})
print("q = (b + tau)/2 on all 20:", all(NF.charge(r) == (NF.nucleon_number(r) + NF.kind(r)) / 2 for r in P + N))
for rd, k in (("b", 1), ("b", 2), ("tau", 1), ("tau", 2), ("q", 1)):
    vals: dict[str, set[float]] = {}
    for a, b in itertools.combinations(P + N, 2):
        key = ("p" if a in P else "n") + ("p" if b in P else "n")
        vals.setdefault(key, set()).add(round(NF.pair(a, b, rd, k), 9))
    print(f"{rd} rank {k}:", {k2: sorted(v) for k2, v in sorted(vals.items())})
for z, n in ((1, 1), (2, 2), (8, 8), (26, 30), (82, 126)):
    a = z + n
    print(f"Z={z} N={n}: b1 {NF.nucleus_sum(z, n, 'b', 1):.0f} (A(A-1)/2 = {a*(a-1)//2}), kind {NF.nucleus_sum(z, n, 'tau', 1):+.0f}"
          f" (((N-Z)^2-A)/2 = {((n-z)**2-a)/2:+.0f}), light {NF.nucleus_sum(z, n, 'q', 1):.0f} (Z(Z-1)/2 = {z*(z-1)//2})")
