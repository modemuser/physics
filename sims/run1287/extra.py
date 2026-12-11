"""Run 1287, extra: a packet near rest spread by the plain rule for t1 ticks, then run under the mirrored rule (no reversal, no edge) for t2 ticks:
is there a re-focus, at what t2, how good? And the Bloch-vector mismatch that limits it. See lab_notes.md."""
import numpy as np, json
OUT = '<local-path>'
M = 4001; x = np.arange(-2000, 2001)
def tick(A, B, th):
    c, s = np.cos(th), np.sin(th); return np.roll(c * A - 1j * s * B, 1), np.roll(-1j * s * A + c * B, -1)
def dens(A, B): return abs(A) ** 2 + abs(B) ** 2
def wid(A, B): e = dens(A, B); t = e.sum(); m = (e * x).sum() / t; return float(np.sqrt((e * (x - m) ** 2).sum() / t))
def Bl(th, k):
    c, s = np.cos(th), np.sin(th); return np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]])
res = {'bloch_mismatch': {}, 'refocus': {}}
# mismatch: the plain eigenvector with eigenvalue e^{-i om} (om>0), carried by S_th, against the eigenvectors of S_{-th}(k) = conj S_th(-k): overlap with the one of eigenvalue e^{-i om}... (the one that keeps the band's phase sign flipped is e^{+i om})
for th in (0.1, 0.3, 0.8):
    row = []
    for k in (0.0, 0.05, 0.1, 0.2, 0.4, 0.7, 1.0):
        w, V = np.linalg.eig(Bl(th, k)); j = np.argmin(abs(w - np.exp(-1j * np.arccos(np.cos(th) * np.cos(k)))))  # the band with e^{-i om}
        v = V[:, j]; wm, Vm = np.linalg.eig(Bl(-th, k)); jm = np.argmin(abs(wm - np.exp(+1j * np.arccos(np.cos(th) * np.cos(k)))))  # mirrored rule's band with e^{+i om}
        row.append((k, float(abs(np.vdot(v, Vm[:, jm])) ** 2)))
    res['bloch_mismatch'][str(th)] = row; print('th', th, 'overlap^2 of plain band e^{-i om} vector with mirrored band e^{+i om} vector at k:', [(k, round(o, 4)) for k, o in row])
for th in (0.1, 0.3, 0.8):
    for sigma, t1 in ((4, 100), (4, 400), (30, 300), (30, 1000)):
        A0 = np.exp(-x ** 2 / (4 * sigma ** 2)).astype(complex); B0 = A0.copy(); nr = np.sqrt(dens(A0, B0).sum()); A0 /= nr; B0 /= nr
        A, B = A0.copy(), B0.copy()
        for t in range(t1): A, B = tick(A, B, th)
        w1 = wid(A, B); a, b = A.copy(), B.copy(); best = (9e9, 0, 0); ws = []
        for t2 in range(0, 3 * t1 + 1):
            wd = wid(a, b); ws.append(wd)
            ovl = abs(np.vdot(np.concatenate([A0, B0]), np.concatenate([a, b])))
            if wd < best[0]: best = (wd, t2, float(ovl))
            a, b = tick(a, b, -th)
        # overlap with start at t2 = t1 and the best
        a, b = A.copy(), B.copy()
        for t in range(t1): a, b = tick(a, b, -th)
        o1 = float(abs(np.vdot(np.concatenate([A0, B0]), np.concatenate([a, b])))); w_at_t1 = wid(a, b)
        res['refocus'][f'th{th}_s{sigma}_t1{t1}'] = {'width0': wid(A0, B0), 'width_after_t1_plain': w1, 'min_width_under_mirrored': best[0], 'at_t2': best[1], 'overlap_with_start_there': best[2], 'at_t2_equals_t1': {'width': w_at_t1, 'overlap_with_start': o1}}
        print(f"th {th} sigma {sigma} t1 {t1}: width {wid(A0,B0):.1f} -> {w1:.1f}; mirrored rule: smallest width {best[0]:.1f} at t2 = {best[1]} (overlap with start {best[2]:.3f}); at t2=t1: width {w_at_t1:.1f}, overlap {o1:.3f}")
json.dump(res, open(OUT + 'results_extra.json', 'w'), indent=1)
