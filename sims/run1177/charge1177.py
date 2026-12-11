import itertools, numpy as np
n = 32; c = n // 2; S = list(itertools.product((-1, 1), repeat=3))
def avg(f): return sum(np.roll(f, s, axis=(-3, -2, -1)) for s in S) / 8
def vec(f): return np.stack([sum(s[i] * np.roll(f, s, axis=(-3, -2, -1)) for s in S) / 8 for i in range(3)])   # links times what arrives along them
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell
cases = (("(i) neutral", 0.1, 0.1), ("(ii) charged", 0.15, 0.05), ("(iii) balanced", 0.2, 0.0), ("(iv) opposite", 0.05, 0.15))
ks = [kk for _, kp, km in cases for kk in (kp, km)] + [0.15]           # table 8: the neutral k = 0.15 table for C1
centre = np.zeros((n,) * 3); centre[c, c, c] = 1.0
k = np.stack([kk * centre for kk in ks]); tau = np.full(k.shape, 0.5); eta = np.full(k.shape, 0.5)
for t in range(10000):                                                  # every table on its own: k[j] acts only on table j
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[:, shell] = 0.5; eta[:, shell] = 0.5
fit = inner & (rr >= 4) & (rr <= 10); X = np.stack([1 / rr[fit], np.ones(fit.sum())], axis=1)
AB = [np.linalg.lstsq(X, (eta[j] - tau[j])[fit], rcond=None)[0] for j in range(len(ks))]
print("budget: max |tau + eta - 1| over all tables %.1e" % np.abs(tau + eta - 1).max())
print("C1: A of each table (fit 4 <= r <= 10), estimate 4/pi * 0.5k/(1+0.393k)")
for j, kk in enumerate(ks):
    est = 4 / np.pi * 0.5 * kk / (1 + 0.393 * kk)
    print("   table %d k = %.2f: A = %.6f  B = %+.6f  heat %.6f  (pi A/4 %.6f)  estimate %.6f  A/est %.4f" % (j, kk, AB[j][0], AB[j][1], float((k[j] * avg(tau[j])).sum()), np.pi * AB[j][0] / 4, est, AB[j][0] / est if est else np.nan))
print("   A+ (ii) - A(neutral k=0.15) = %.1e;  A+(ii) - A-(iv) = %.1e;  A-(ii) - A+(iv) = %.1e;  max |table3 - table8| %.1e" % (AB[2][0] - AB[8][0], AB[2][0] - AB[7][0], AB[3][0] - AB[6][0], np.abs(eta[2] - eta[8]).max()))
MQ = [(AB[2 * i][0] + AB[2 * i + 1][0], AB[2 * i][0] - AB[2 * i + 1][0]) for i in range(4)]
for (name, kp, km), (M, Q) in zip(cases, MQ): print("   %-15s M = %.6f  Q = %+.6f" % (name, M, Q))
print("   A-/A+ (ii) = %.5f;  M(ii)/M(i) = %.5f" % (AB[3][0] / AB[2][0], MQ[1][0] / MQ[0][0]))
reads = []
for name, d in (("axis", (2, 0, 0)), ("face", (1, 1, 0)), ("body", (1, 1, 1))):
    d = np.array(d)
    for m in range(1, 12):
        x = c + m * d; r = float(np.linalg.norm(m * d))
        if 5 <= r <= 10 and inset[tuple(x)]: reads.append((name, r, tuple(x), d / np.linalg.norm(d)))
pt = [vec(tau[j]) / avg(tau[j]) for j in range(len(ks))]; pe = [vec(eta[j]) / avg(eta[j]) for j in range(len(ks))]
pull = [pt[j] - pe[j] for j in range(len(ks))]; ubar = [avg(eta[j]) - avg(tau[j]) for j in range(len(ks))]
def radial(p, x, e): v = p[:, x[0], x[1], x[2]]; rad = -float(v @ e); return rad, float(np.linalg.norm(v + rad * e))
def body(i, x, e, q):   # pull per unit mass on a test body of charge q*m near case i: ((1-q)/2) pull+ + ((1+q)/2) pull-
    return radial((1 - q) / 2 * pull[2 * i] + (1 + q) / 2 * pull[2 * i + 1], x, e)
for i, (name, kp, km) in enumerate(cases):
    M, Q = MQ[i]; P, Mi = 2 * i, 2 * i + 1
    print("\ncase %s  k+ = %.2f  k- = %.2f  M = %.6f  Q = %+.6f" % (name, kp, km, M, Q))
    cells = inner & (rr >= 5) & (rr <= 10); up, um = (eta[P] - tau[P])[cells], (eta[Mi] - tau[Mi])[cells]
    wp, wm = eta[P][cells] / (tau[P] + eta[P])[cells], eta[Mi][cells] / (tau[Mi] + eta[Mi])[cells]
    Np, Nm = (1 - wp) / wp, (1 - wm) / wm; L = (2 * wp) * (2 * wm); clock = (Np + Nm) / 2; phi = (Nm - Np) / 2
    d1 = max(np.abs(L - (1 + up) * (1 + um)).max(), np.abs(clock - (1 - up * um) / ((1 + up) * (1 + um))).max(), np.abs(phi - (up - um) / ((1 + up) * (1 + um))).max())
    fp, fm = AB[P][0] / rr[cells] + AB[P][1], AB[Mi][0] / rr[cells] + AB[Mi][1]; Lf = (1 + fp) * (1 + fm)
    print("   C2: %d cells; identity max dev %.1e;  from the fit: ruler %.1e, clock %.1e, potential %.1e (max dev)" % (cells.sum(), d1, np.abs(L - Lf).max(), np.abs(clock - (1 - fp * fm) / Lf).max(), np.abs(phi - (fp - fm) / Lf).max()))
    for nm, r, x, e in reads:
        n0, a0 = body(i, x, e, 0.0); npl, apl = body(i, x, e, 1.0); nmi, ami = body(i, x, e, -1.0)
        ub_p, ub_m = float(ubar[P][x]), float(ubar[Mi][x])
        rat = npl / nmi if nmi else np.nan; ratc = (npl * (1 - ub_m ** 2)) / (nmi * (1 - ub_p ** 2)) if nmi else np.nan
        coul = (nmi - npl) * r * r / (2 * Q) if Q else np.nan
        print("   %s r %5.2f: neutral pull r^2/M %.4f | q=+m %.6e  q=0 %.6e  q=-m %.6e | (+m)/(-m) %.6f, corrected - A-/A+ %.1e | Coulomb r^2/2Q %.4f | across/radial %.0e | (+m)/neutral %.2e"
              % (nm, r, n0 * r * r / M, npl, n0, nmi, rat, ratc - AB[Mi][0] / AB[P][0], coul, max(a0, apl, ami) / n0, npl / n0))
