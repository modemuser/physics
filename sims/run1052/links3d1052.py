"""Run 1052: the octonion body on the lattice with links that offset the step count (see lab_notes.md)."""
import os, json, itertools, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
N = 48; I8 = np.eye(8); L = [Lm(I8[n]) for n in range(8)]; J = -L[6] @ L[7]; Z = -L[1] @ L[2] @ L[3]
Mir = [L[a + 1] @ L[6] @ L[7] for a in range(3)]
STEPS = list(itertools.product((1, -1), repeat=3))
A_e = {}
for e in STEPS:
    Px, Py, Pz = ((I8 + e[a] * Mir[a]) / 2 for a in range(3)); A_e[e] = (I8 + Z) / 2 @ Px @ Py @ Pz + (I8 - Z) / 2 @ Pz @ Py @ Px
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
GX, GY, GZ = np.meshgrid(np.arange(N), np.arange(N), np.arange(N), indexing="ij")


def contrib(psi, e):
    """what the neighbour at x - e sends to x"""
    return np.roll(psi @ A_e[e].T, shift=e, axis=(0, 1, 2))


def masks(planes, y0):
    """for each link direction: the sites x whose link from x - e crosses an offset link"""
    mp = {}; mm = {}
    for e in STEPS:
        ymid = GY - e[1] / 2.0; ok = np.ones((N, N, N), bool) if y0 is None else (ymid > y0)
        if e[0] == 1:
            mp[e] = np.isin(GX, planes) & ok                      # arriving at x = c from c - 1: one step later
        else:
            mm[e] = np.isin(GX, [c - 1 for c in planes]) & ok     # arriving at x = c - 1 from c: one step earlier
    return mp, mm


def run(psi, mu, steps, planes=(), y0=None, track=None):
    Q = np.cos(mu) * I8 + np.sin(mu) * L[4]; mp, mm = masks(list(planes), y0); prev = psi.copy(); rec = []; norms = []
    early = np.zeros((N, N, N), bool)
    for e in mm:
        early |= mm[e]
    for k in range(steps):
        new = np.zeros_like(psi)
        for e in STEPS:
            C = contrib(psi, e)
            if planes and e[0] == 1:
                C = np.where(mp[e][..., None], contrib(prev, e), C)
            if planes and e[0] == -1:
                C = np.where(mm[e][..., None], 0, C)
            new += C
        nxt = new @ Q.T
        if planes:
            for e in mm:
                new += np.where(mm[e][..., None], contrib(nxt, e), 0)
            nxt = np.where(early[..., None], new @ Q.T, nxt)
        prev, psi = psi, nxt
        rho = (np.abs(psi) ** 2).sum(axis=-1); norms.append(float(rho.sum()))
        if track is not None:
            rec.append(track(rho))
    return psi, np.array(norms), np.array(rec)


def waves(p, mu):
    S = (np.cos(mu) * I8 + np.sin(mu) * L[4]) @ Lm(emb(weyl(p))); ev, vec = np.linalg.eig(S); E = np.arccos(np.clip(np.cos(mu) * weyl(p)[0], -1, 1))
    V = vec[:, np.abs(ev - np.exp(-1j * E)) < 1e-8]; W = (I8 - 1j * J) / 2 @ V; u, sv, _ = np.linalg.svd(W); return u[:, :len(sv)][:, sv > 1e-8]


def packet(p0, centre, mu, width=5.0):
    kk = 2 * np.pi * np.fft.fftfreq(N); psik = np.zeros((N, N, N, 8), complex); ref = np.array([1, 0.3j, 0.2, -0.1j, 0.5, 0.1, -0.4j, 0.2])
    for a in range(N):
        for b in range(N):
            for c in range(N):
                k = np.array([kk[a], kk[b], kk[c]]); d = (k - p0 + np.pi) % (2 * np.pi) - np.pi; g = np.exp(-(d @ d) * width ** 2)
                if g < 1e-7:
                    continue
                B = waves(k, mu); psik[a, b, c] = g * (B @ (B.conj().T @ ref)) * np.exp(-1j * (k @ np.array(centre)))
    psi = np.fft.ifftn(psik, axes=(0, 1, 2)); return psi / np.sqrt((np.abs(psi) ** 2).sum())


def angle(axis):
    g = (GX, GY, GZ)[axis]; ph = np.exp(2j * np.pi * g / N)
    return lambda rho: np.angle((rho * ph).sum())


def lap(psi, mu, planes, axis, steps):
    _, norms, a = run(psi, mu, steps, planes, None, angle(axis)); a = np.unwrap(a); a = a - a[0]; s = np.sign(a[-1]); i = np.argmax(s * a >= 2 * np.pi)
    return i + (s * 2 * np.pi - a[i - 1]) / (a[i] - a[i - 1]), norms


t0 = time.time(); planes = (6, 18, 30, 42)
print("sheets: four planes of offset links", flush=True); rows = {}
for mu, T in ((0.0, 60), (0.3, 110)):
    for name, p0, axis in (("+x", (0.6, 0, 0), 0), ("-x", (-0.6, 0, 0), 0), ("+y", (0, 0.6, 0), 1)):
        psi = packet(np.array(p0, float), (24, 24, 24), mu); t_plain, n0 = lap(psi, mu, (), axis, T); t_cut, n1 = lap(psi, mu, planes, axis, T)
        rows[f"mu{mu} {name}"] = (float(t_plain), float(t_cut), float(t_cut - t_plain), float(n1.min()), float(n1.max()))
        print("   mass %.1f going %s: lap %.2f plain, %.2f with the sheets: %+.3f steps; plain sum of squares with the sheets between %.4f and %.4f   [%.0f s]" %
              (mu, name, t_plain, t_cut, t_cut - t_plain, n1.min(), n1.max(), time.time() - t0), flush=True)
OUT["sheets"] = rows
print("line: one half-plane of offset links between x = 23 and 24, for y > 24", flush=True); rows = {}
cx = lambda rho: float((rho * ((GX - 24 + N // 2) % N - N // 2)).sum() / rho.sum())
for name, p0, c in (("+x through the half-plane", (0.6, 0, 0), (12, 36, 24)), ("+x on the other side of the line", (0.6, 0, 0), (12, 12, 24)),
                    ("-x through the half-plane", (-0.6, 0, 0), (36, 36, 24)), ("+x, aimed at the line itself", (0.6, 0, 0), (12, 24, 24))):
    psi = packet(np.array(p0, float), c, 0.0); _, n0, r0 = run(psi, 0.0, 24, (), None, cx); _, n1, r1 = run(psi, 0.0, 24, (24,), 24, cx)
    late = -(r1[-1] - r0[-1]) * np.sign(p0[0]); _, n2, _ = run(psi, 0.0, 100, (24,), 24)
    rows[name] = (float(r0[-1]), float(r1[-1]), float(late), float(n2.min()), float(n2.max()))
    print("   light going %-34s after 24 steps at x - 24 = %+.3f plain, %+.3f with the half-plane: %+.3f steps late; sum of squares over 100 steps between %.4f and %.4f   [%.0f s]" %
          (name + ":", r0[-1], r1[-1], late, n2.min(), n2.max(), time.time() - t0), flush=True)
OUT["line"] = rows
json.dump(OUT, open(os.path.join(HERE, "res_links3d.json"), "w"), indent=1)
