"""run 1707 part D: scaling of J-breaking for the best J; pocket Gram of the 30 links (exact integers); W1 flat-band split."""
import sys, math, itertools, json
exec(open("<local-path>").read().split("# ---------- C(i)")[0].replace("print(", "(lambda *a, **k: None)("))
rng = np.random.default_rng(3)
ipsI = ips
# circulant pocket gram of links: g(l) = ips_l + sum_t ips_t ips_{t+l}
g = [ipsI[l] + sum(ipsI[t]*ipsI[(t+l) % 30] for t in range(30)) for l in range(30)]
print("pocket-metric Gram of the links g(l)=(rho_0,rho_l)_G, l=0..29 (exact integers):", g)
print("  g(l)/g(0):", [str(Fr(x, g[0])) for x in g[:8]], "...")
RES2 = {"g": g}
# W1 flat split
x = rng.normal(size=8); x *= 0.5/np.linalg.norm(x)
ph = np.angle(np.linalg.eigvals(U1(x)))
print("W1 flat bands at phase 0:", int(sum(abs(p) < 1e-8 for p in ph)), " at pi:", int(sum(abs(abs(p)-np.pi) < 1e-8 for p in ph)))
# scaling of J-breaking
Cp = Cpow
for eps in ((1, 1, -1, 1), (1, -1, -1, 1), (1, 1, 1, 1)):
    Je = Cp(0, eps)
    row = []
    for sc in (0.05, 0.1, 0.2, 0.4):
        mx = 0; mb = 0
        for _ in range(30):
            x = rng.normal(size=8); x *= sc/np.linalg.norm(x)
            mx = max(mx, abs(np.mean(np.cos(rho@(Je@x)))-np.mean(np.cos(rho@x))))
            b1 = np.sort(np.angle(np.linalg.eigvals(U2(x)))); b2 = np.sort(np.angle(np.linalg.eigvals(U2(Je@x))))
            mb = max(mb, np.max(np.abs(np.exp(1j*b1)-np.exp(1j*b2))))
        row.append((sc, mx, mb))
    print("eps", eps, "(scale, cos-mu asym, W2 band asym):", [(a, "%.1e" % b, "%.1e" % c_) for a, b, c_ in row],
          " exponents cos-mu", [round(math.log(row[i+1][1]/row[i][1], 2), 2) for i in range(3)], " bands", [round(math.log(row[i+1][2]/row[i][2], 2), 2) for i in range(3)])
