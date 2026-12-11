"""Run 1247, frames for the movie page (scene 6): four things meeting a wall that marks.
Line of run 1246 (N 1500, packet at 400, wall at place 600), same step and wall, packet width 40 (as run 1247 used, so the share matches the law).
Each tick: turn (body), move, then at place W the wall takes off what is there and adds its square to a count ('mark');
for the mirror, the turn at W is a quarter turn (run 1246's code).  Saves sims/run1247/frames.npz."""
import numpy as np
N, X0, W, SIG = 1500, 400, 600, 40.0
A, B, NF = 50, 600, 240         # places shown: A .. B-1, pairs summed
CASES = [('light', 0.0, 0.5, 'mark'), ('slow body', 0.8, 0.1, 'mark'), ('faster body', 0.3, 0.9, 'mark'), ('body, mirror', 0.3, 0.5, 'mirror')]

def law(m, k):
    E = np.arccos(np.cos(m) * np.cos(k)); v = np.cos(m) * np.sin(k) / np.sin(E); return v
def avg_law(m, k):
    ks = k + np.linspace(-5, 5, 201) * (1 / (2 * SIG)); w = np.exp(-(ks - k) ** 2 / (2 * (1 / (2 * SIG)) ** 2))
    return float((w * np.array([(1 - law(m, q)) / (1 + law(m, q)) for q in ks])).sum() / w.sum())

def packet(light, m, k):
    x = np.arange(N).astype(float); env = np.exp(-(x - X0) ** 2 / (4 * SIG ** 2)) * np.exp(1j * k * x)
    if light: f = env; b = 0 * env
    else:
        c, s = np.cos(m), np.sin(m); U = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]])
        w, v = np.linalg.eig(U); e = v[:, np.argmin(np.angle(w))]; e = e / np.linalg.norm(e); f, b = env * e[0], env * e[1]
    n = np.sqrt((abs(f) ** 2 + abs(b) ** 2).sum()); return (f / n).astype(complex), (b / n).astype(complex)

def run(light, m, k, wall, ticks):
    f, b = packet(light, m, k); c, s = np.cos(m), np.sin(m); count = 0.0; want = set(ticks); fr = {}; cn = {}
    for t in range(0, ticks[-1] + 1):
        if t in want: fr[t] = (abs(f) ** 2 + abs(b) ** 2)[A:B].copy(); cn[t] = count
        if t == ticks[-1]: break
        if light: f2, b2 = f.copy(), b.copy()
        else: f2 = c * f - 1j * s * b; b2 = -1j * s * f + c * b
        if wall == 'mirror': f2[W] = -1j * b[W]; b2[W] = -1j * f[W]
        f = np.zeros_like(f2); b = np.zeros_like(b2); f[1:] = f2[:-1]; b[:-1] = b2[1:]
        if wall == 'mark': count += abs(f[W]) ** 2 + abs(b[W]) ** 2; f[W] = 0; b[W] = 0
    return fr, cn

inc_all, ret_all, cnt_all, back_all, tick_all, meta = [], [], [], [], [], []
for name, m, k, wall in CASES:
    light = name == 'light'; v = 1.0 if light else float(law(m, k)); T = int(np.ceil((W - X0 + 130) / v))
    ticks = [int(round(x)) for x in np.linspace(0, T, NF)]
    fw, cw = run(light, m, k, wall, ticks); fo, _ = run(light, m, k, 'open', ticks)
    inc = np.array([np.minimum(fw[t], fo[t]) for t in ticks]); ret = np.array([np.maximum(fw[t] - fo[t], 0) for t in ticks])
    pair = lambda a: a[:, 0::2] + a[:, 1::2]
    inc_all.append(pair(inc)); ret_all.append(pair(ret)); cnt_all.append([cw[t] for t in ticks]); back_all.append(ret.sum(1)); tick_all.append(ticks)
    R = 0.0 if light else (1 - v) / (1 + v)
    meta.append(dict(name=name, m=m, k=k, wall=wall, v=v, law=R, avg=0.0 if light else avg_law(m, k)))
inc = np.array(inc_all); ret = np.array(ret_all); pm = float(max(inc.max(), ret.max()))
i8 = np.clip(np.sqrt(inc / pm) * 255, 0, 255).astype(np.uint8); r8 = np.clip(np.sqrt(ret / pm) * 255, 0, 255).astype(np.uint8)
np.savez_compressed('sims/run1247/frames.npz', inc=i8, ret=r8, count=np.array(cnt_all), back=np.array(back_all), tick=np.array(tick_all),
                    names=np.array([d['name'] for d in meta]), v=np.array([d['v'] for d in meta]), law=np.array([d['law'] for d in meta]), avg=np.array([d['avg'] for d in meta]),
                    mk=np.array([d['wall'] == 'mirror' for d in meta]), W=W, A=A, B=B)
for d, c, b in zip(meta, cnt_all, back_all): print(f"{d['name']:13s} v {d['v']:.4f} law {d['law']:.4f} avg {d['avg']:.4f}  count {c[-1]:.4f}  back {b[-1]:.4f}  total {c[-1] + b[-1]:.4f}")
