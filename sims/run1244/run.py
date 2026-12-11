import itertools, numpy as np
R = 24                       # physical distance of the held shell from the centre, fine units
def avg(f):
    a = np.roll(f, 1, 0) + np.roll(f, -1, 0)
    a = np.roll(a, 1, 1) + np.roll(a, -1, 1)
    a = np.roll(a, 1, 2) + np.roll(a, -1, 2)
    return a / 8
def settle(n, kv, cap=60000):
    c = n // 2
    G = np.indices((n,) * 3)
    shell = (np.abs(G - c).max(axis=0) >= c - 2)
    k = np.zeros((n,) * 3); k[c, c, c] = kv
    tau = np.full((n,) * 3, 0.5); eta = tau.copy(); old = None
    for t in range(cap):
        a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a
        tau[shell] = 0.5; eta[shell] = 0.5
        if t % 500 == 499:
            phi = eta - tau
            if old is not None and np.abs(phi - old).max() < 1e-14: break
            old = phi
    heat = float((k * avg(tau))[c, c, c])
    return eta - tau, heat, t + 1
nf = 2 * R + 4
phif, h1f, tf = settle(nf, 1.0); cf = nf // 2
print("fine net %d^3, k=1: heat %.10f (%d steps)" % (nf, h1f, tf))
for b in (2, 3, 4, 6):
    nc = 2 * (R // b) + 4; cc = nc // 2
    _, h1c, _ = settle(nc, 1.0)
    ht = h1f / b
    kc = 2 / (1 / ht - 1 / h1c + 2)
    phic, hc, tc = settle(nc, kc)
    print("\nb=%d: coarse net %d^3, k=1 heat %.8f, k_c=%.8f, heat %.10f, target %.10f (off %.1e)" % (b, nc, h1c, kc, hc, ht, abs(hc - ht)))
    for name, step, lim in (("axis", (2, 0, 0), (R // b) - 1), ("diag", (1, 1, 1), (R // b) - 1)):
        for d in range(1, lim + 1):
            o = tuple(d * s for s in step)
            if max(o) > R // b - 1: break
            pc = phic[cc + o[0], cc + o[1], cc + o[2]]
            of = tuple(b * x for x in o)
            pf = phif[cf + of[0], cf + of[1], cf + of[2]]
            r = b * np.sqrt(sum(x * x for x in o))
            print("  %s d=%d r=%6.2f fine %.6f coarse %.6f rel diff %+.4f" % (name, d, r, pf, pc, (pc - pf) / pf))
