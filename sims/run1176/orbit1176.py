import itertools, math, numpy as np
n = 32; c = n // 2; S = list(itertools.product((-1, 1), repeat=3))
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in S) / 8
def vec(f): return np.stack([sum(s[i] * np.roll(f, s, axis=(0, 1, 2)) for s in S) / 8 for i in range(3)])
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell
k = np.zeros((n,) * 3); k[c, c, c] = 0.1; tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(10000):
    a, b = avg(tau), avg(eta); heat = k * a; tau, eta = a - heat, b + heat; tau[shell] = 0.5; eta[shell] = 0.5
fit = inner & (rr >= 4) & (rr <= 10); A, B = np.linalg.lstsq(np.stack([1 / rr[fit], np.ones(fit.sum())], axis=1), (eta - tau)[fit], rcond=None)[0]
pull = vec(tau) / avg(tau) - vec(eta) / avg(eta); P = pull[:, ::2, ::2, ::2]          # the cells with even coordinates
def at(x):
    q = x / 2; i = np.floor(q).astype(int); f = q - i; out = np.zeros(3)
    for dx, dy, dz in itertools.product((0, 1), repeat=3):
        w = (f[0] if dx else 1 - f[0]) * (f[1] if dy else 1 - f[1]) * (f[2] if dz else 1 - f[2]); out += w * P[:, i[0] + dx, i[1] + dy, i[2] + dz]
    return out
M = 2 * A; r0 = 7.0; v0 = math.sqrt(M / r0); T = 2 * math.pi * math.sqrt(r0 ** 3 / M)
print("fit A = %.5f (heat %.5f, pi A/4 = %.5f); far mass %.5f; speed for a circle at 7: %.4f; Kepler's time for a turn %.1f steps" % (A, float(heat.sum()), math.pi * A / 4, M, v0, T))
for name, f in (("circle", 1.0), ("oval", 0.8)):
    x = np.array([c + r0, c, c], float); phi = np.array([0.0, math.atanh(f * v0), 0.0]); rs = []; ang = []; turns = []; last = 0.0; tot = 0.0
    steps = int(3.2 * T) if f == 1.0 else int(3.2 * T * 0.62)
    for t in range(steps):
        phi = phi + at(x); s = np.linalg.norm(phi); x = x + math.tanh(s) * phi / s
        d = x - c; r = float(np.linalg.norm(d)); th = math.atan2(d[1], d[0]); dth = (th - last + math.pi) % (2 * math.pi) - math.pi; tot += dth; last = th
        rs.append(r); ang.append(tot)
        if len(turns) < 3 and tot >= 2 * math.pi * (len(turns) + 1): turns.append(t + 1)
    rs = np.array(rs); ang = np.array(ang)
    if f == 1.0:
        print("circle: r from %.3f to %.3f (%.1f%% and %.1f%% off 7); turns end at steps %s; one turn %.1f steps, over Kepler's %.4f" % (rs.min(), rs.max(), 100 * (rs.min() / 7 - 1), 100 * (rs.max() / 7 - 1), turns, turns[-1] / len(turns), turns[-1] / len(turns) / T))
    else:
        idx = [i for i in range(1, len(rs) - 1) if rs[i] < rs[i - 1] and rs[i] <= rs[i + 1]]
        print("oval: r from %.3f to %.3f; nearest places at angles (degrees) %s: turning by %s degrees a turn" % (rs.min(), rs.max(), ["%.1f" % math.degrees(ang[i]) for i in idx], ["%.1f" % (math.degrees(ang[idx[j + 1]] - ang[idx[j]]) - 360) for j in range(len(idx) - 1)]))
