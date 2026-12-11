"""Run 1116: a turning body's flow and a second body dragged by it (see lab_notes.md)."""
import os, json, math, numpy as np
F11 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1111", "full1111.py"); src = open(F11).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % F11)
exec(src.split("n0 = (2, 3, 3)")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("C = lambda f")[0])
R2 = math.sqrt(0.5); ZT = [Z, Z, Z]; gF = 0.4; Erest = math.asin(CD * math.sin(MU)); cen = (32, 32, 32)
# ---- part 1: the turning packet and what it writes
u, _ = A.spinor((0.0, 0.0, 0.0), m, bg); P, M = A.packet((0.0, 0.0, 0.0), cen, 6.0, u); wv = (J.GX - cen[0]) + 1j * (J.GY - cen[1]); P, M, kept = A.project(P * wv, M * wv, m, bg)
P1, M1, _ = stepF(P, M, ZT, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); P, M = P / nrm, M / nrm
acc = [Z.copy() for _ in range(3)]; d0 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0)
for t in range(10):
    P, M, fl = stepF(P, M, ZT, sgf); acc = [acc[a] + fl[a] / 10 for a in range(3)]
d1 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); s = [Erest * a for a in acc]; X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]
div = sum(s[a] - np.roll(s[a], 1, axis=a) for a in range(3)); Mom = np.array([[float((X[b] * s[a]).sum()) for a in range(3)] for b in range(3)])     # Mom[b][a] = sum x_b s_a
size = max(np.abs(x).max() for x in s)
print("Part 1. rest energy %.4f; the packet's weight moved in 10 steps by at most %.1e of its largest; source's largest value %.3e" % (Erest, np.abs(d1 - d0).max() / d0.max(), size))
print("   divergence on the lattice: largest %.2e (%.1f%% of the source's largest); weight on the z links over the x, y links %.3f" % (np.abs(div).max(), 100 * np.abs(div).max() / size, np.abs(s[2]).sum() / (np.abs(s[0]).sum() + np.abs(s[1]).sum())))
print("   first moment, rows x_b, columns s_a:\n%s\n   antisymmetric part M_xy %.4f; largest symmetric entry %.2e; total of each s_a %s" % (np.round(Mom, 4), (Mom[0, 1] - Mom[1, 0]) / 2, np.abs(Mom + Mom.T).max() / 2, np.array2string(np.array([float(x.sum()) for x in s]), precision=2)), flush=True)
OUT["Mom"] = Mom.tolist()
# ---- part 2: the flow it lays down at rest
kx = KF.reshape(SHP[0]); ky = KF.reshape(SHP[1]); kz = KF.reshape(SHP[2]); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz); k2 = kx ** 2 + ky ** 2 + kz ** 2
def solve(src_, den):
    ok = np.abs(den) > 1e-9; h = np.zeros_like(np.fft.fftn(src_)); h[ok] = (-gF * np.fft.fftn(src_))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
Fl = [solve(x, c8 - 1) for x in s]; Fc = [solve(x, -k2 / 2) for x in s]; big = max(np.abs(x).max() for x in Fl)
print("Part 2. (a) lattice against the continuum's operator: largest difference %.1f%% of the largest offset (%.3e)" % (100 * max(np.abs(Fl[a] - Fc[a]).max() for a in range(3)) / big, big))
r = np.sqrt(sum(x ** 2 for x in X)); far = [gF / (2 * math.pi) * sum(Mom[b, a] * X[b] for b in range(3)) / np.where(r > 0, r, 1) ** 3 for a in range(3)]
for lo, hi in ((8, 10), (10, 13), (13, 16), (16, 20)):
    sh_ = (r >= lo) & (r < hi) & (np.abs(X[2]) < 0.6 * r); num = np.sqrt(sum(((Fl[a] - far[a]) ** 2)[sh_].sum() for a in range(2))); den = np.sqrt(sum((far[a] ** 2)[sh_].sum() for a in range(2)))
    circ = float(((X[0] * Fl[1] - X[1] * Fl[0])[sh_]).sum() / ((X[0] * far[1] - X[1] * far[0])[sh_]).sum())
    print("   (b) distance %2d to %2d from the centre: lattice against the far form, root mean square difference %.0f%%; the part going round the axis, lattice over far form: %.3f" % (lo, hi, 100 * num / den, circ))
    OUT["far_%d" % lo] = [float(num / den), circ]
# ---- part 3: a second body turned by that flow
def stepB(P, M, th): Pn, Mn, _ = stepF(P, M, th, sgf); return Pn, Mn
def U8B(n): return np.stack([coefs(*stepB(*build(np.eye(8)[i], n), ZT), n) for i in range(8)], axis=1)
n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N; E0 = bare_law(p); scale = 1e-4 / (E0 * big); th = [E0 * scale * f for f in Fl]; lam, Qk = eigpair(U8B(n0), E0); hh = 1e-4
print("Part 3. second body: momentum %s, energy %.4f; link phases up to 1e-4" % (np.round(p, 3), E0), flush=True)
for dn in ((1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 0, 1), (2, 1, 0), (-1, 2, 1), (3, -2, 0), (0, 4, 0), (-4, 1, 2)):
    n1 = tuple(n0[i] + dn[i] for i in range(3)); p1 = 2 * math.pi * np.array(n1) / N; l1, Q1 = eigpair(U8B(n1), lam[0] + (bare_law(p1) - E0)); pm = (p + p1) / 2
    Mb = np.stack([Q1.conj().T @ coefs(*stepB(*build(Qk[:, sp_], n0), th), n1) for sp_ in range(2)], axis=1); sv = np.linalg.svd(Mb, compute_uv=False) ** 2
    vm = np.array([(bare_law(pm + np.eye(3)[a] * hh) - bare_law(pm - np.eye(3)[a] * hh)) / (2 * hh) for a in range(3)]); q = p1 - p; tq = np.array([complex((th[a] * np.exp(-1j * (q[0] * J.GX + q[1] * J.GY + q[2] * J.GZ))).mean()) for a in range(3)])
    want = abs(vm @ tq) ** 2
    print("   turned by %-11s strength %.3e; predicted %.3e; ratio %.3f; spin states apart %.3f" % (dn, sv.mean(), want, sv.mean() / want, (sv[0] - sv[1]) / sv.mean()), flush=True); OUT["D3_%s" % (dn,)] = [float(sv.mean()), float(want)]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
