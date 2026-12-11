"""Run 1052, exact check: with a sheet of offset links the run should be the plain run read one step earlier beyond
the sheet, amplitude by amplitude (see lab_notes.md)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "links3d1052.py")).read().split("t0 = time.time(); planes = (6, 18, 30, 42)")[0].replace("N = 48;", "N = 32;")
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}


def back(psi, mu):
    """the plain step undone"""
    Q = np.cos(mu) * I8 + np.sin(mu) * L[4]; phi = psi @ Q; out = np.zeros_like(psi)       # Q^{-1} = Q^T
    for e in STEPS:
        out += np.roll(phi, shift=tuple(-c for c in e), axis=(0, 1, 2)) @ A_e[e]
    return out


def run2(psi, prev, mu, steps, planes, y0):
    """as run(), with the amplitudes of the step before given, and every step kept"""
    Q = np.cos(mu) * I8 + np.sin(mu) * L[4]; mp, mm = masks(list(planes), y0); hist = [psi]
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
        prev, psi = psi, nxt; hist.append(psi)
    return hist


c = 16; T = 8
for mu in (0.0, 0.3):
    psi0 = packet(np.array([0.6, 0.0, 0.0]), (12, 16, 16), mu, 2.0); pm1 = back(psi0, mu); pm2 = back(pm1, mu)
    plain = run2(psi0, pm1, mu, T, (), None); plain = [pm1] + plain                         # plain[k + 1] = step k
    chk = np.abs(run2(pm1, pm2, mu, 1, (), None)[1] - psi0).max()
    far = (GX >= c)                                                                        # beyond the sheet: one step later
    start = np.where(far[..., None], pm1, psi0); startprev = np.where(far[..., None], pm2, pm1)
    # whole sheet
    cut = run2(start, startprev, mu, T, (c,), None); d = 0.0; scale = max(np.abs(p).max() for p in plain)
    inner = (GX >= 10) & (GX <= 22) & (GY >= 9) & (GY <= 23)                                # what the edges of the box (where the count cannot be matched) cannot have reached in T steps
    for k in range(T + 1):
        want = np.where(far[..., None], plain[k], plain[k + 1]); d = max(d, np.abs((cut[k] - want)[inner]).max())
    OUT[f"sheet mu{mu}"] = float(d / scale)
    print("mass %.1f: the step undone and redone: %.1e. A whole sheet at x = %d: largest difference from the plain run read one step earlier beyond the sheet, over %d steps: %.1e of the largest amplitude" % (mu, chk, c, T, d / scale))
    # a sheet that stops at a line (y > 16)
    y0 = 16; farh = far & (GY > y0); start = np.where(farh[..., None], pm1, psi0); startprev = np.where(farh[..., None], pm2, pm1)
    cut = run2(start, startprev, mu, T, (c,), y0); print("   a sheet for y > %d only. Difference from 'plain, one step earlier beyond the sheet', by distance of the site from the line, at steps 2, 5, 8:" % y0)
    rows = {}
    for k in (2, 5, 8):
        want = np.where(farh[..., None], plain[k], plain[k + 1]); diff = np.abs(cut[k] - want).max(axis=-1) / scale
        dist = np.sqrt((GX - (c - 0.5)) ** 2 + (GY - y0) ** 2); row = []
        for lo, hi in ((0, 1.5), (1.5, 3), (3, 5), (5, 7), (7, 9)):
            sel = (dist >= lo) & (dist < hi) & inner; row.append(float(diff[sel].max()))
        rows[k] = row; print("      step %2d: distance 0-1.5: %.1e   1.5-3: %.1e   3-5: %.1e   5-7: %.1e   7-9: %.1e" % (k, *row))
    hist_n = [float((np.abs(p) ** 2).sum()) for p in cut]; OUT[f"line mu{mu}"] = dict(rows=rows, norm=(min(hist_n), max(hist_n)))
    print("      plain sum of squares over the %d steps: between %.5f and %.5f" % (T, min(hist_n), max(hist_n)))
json.dump(OUT, open(os.path.join(HERE, "res_exact.json"), "w"), indent=1)
