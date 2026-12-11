"""Run 1246. A wall that marks every arriving tick and only adds, against a mirror and against none.  See lab_notes.md.
One line of N places.  Two amounts a place: f (goes right) and b (goes left), one link a tick.
Light: no turn.  Body: turn m each tick, f' = cos m f - i sin m b, b' = -i sin m f + cos m b, then move.
Wall at place W.  kind 'mark': what is at W after the step is taken off the line, its square added to a count.
kind 'mirror': at W the turn is a quarter turn (all of f goes to b, with a factor -i).  kind 'open': nothing."""
import sys, json, numpy as np
N, X0, W, SIG, M = 1500, 400, 600, 20.0, 0.3
SC = '/private/tmp/the assistant-501/<local-path>'

def packet(kind, k, glob=1.0, chirp=0.0):
    x = np.arange(N).astype(float); env = np.exp(-(x - X0) ** 2 / (4 * SIG ** 2))
    ph = np.exp(1j * (k * x + chirp * (x - X0) ** 2)) * glob
    if kind == 'light': f = env * ph; b = 0 * f
    else:
        c, s = np.cos(M), np.sin(M); C = np.array([[c, -1j * s], [-1j * s, c]]); U = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ C
        w, v = np.linalg.eig(U); e = v[:, np.argmin(np.angle(w))]; e = e / np.linalg.norm(e)   # the right-going one (the first try took argmax: the left-going one)
        f = env * ph * e[0]; b = env * ph * e[1]
    n = np.sqrt((abs(f) ** 2 + abs(b) ** 2).sum()); return (f / n).astype(complex), (b / n).astype(complex)

def run(kind, wall, k, T, glob=1.0, chirp=0.0):
    f, b = packet(kind, k, glob, chirp); c, s = np.cos(M), np.sin(M)
    count = 0.0; hist = np.zeros(T + 1); atW = np.zeros(T + 1)
    for t in range(1, T + 1):
        if kind == 'body': f2 = c * f - 1j * s * b; b2 = -1j * s * f + c * b
        else: f2, b2 = f.copy(), b.copy()
        if wall == 'mirror': f2[W], b2[W] = -1j * b[W] * 0 - 1j * b2[W] * 0 + (-1j) * 0, 0  # placeholder, replaced below
        if wall == 'mirror':
            f2[W] = -1j * b[W]; b2[W] = -1j * f[W]       # quarter turn at W
        f = np.roll(f2, 1); b = np.roll(b2, -1); f[0] = 0; b[-1] = 0   # f' moves right, b' moves left
        atW[t] = abs(f[W]) ** 2 + abs(b[W]) ** 2
        if wall == 'mark':
            count += atW[t]; f[W] = 0; b[W] = 0
        hist[t] = count
    e = abs(f) ** 2 + abs(b) ** 2
    return dict(count=count, hist=hist, atW=atW, left=e[:W].sum(), right=e[W + 1:].sum(), atWend=e[W], total=e.sum() + count,
                back_share_left_of_start=e[:X0 - 100].sum(), e=e)

out = {}
rows = []
for kind, k, T in (('light', 0.5, 700), ('body', 0.5, 700)):
    op = run(kind, 'open', k, T)
    for wall in ('mark', 'mirror', 'open'):
        r = run(kind, wall, k, T) if wall != 'open' else op
        out[(kind, wall)] = r
        print(f"{kind:5s} wall {wall:6s}: count {r['count']:.6f}  on the line left of W {r['left']:.6f}  right of W {r['right']:.2e}  at W {r['atWend']:.2e}  total {r['total']:.12f}")
# one for one: what the mark wall took each tick against what the open line had at W that tick (open ones are the same until something comes back from beyond W)
chk = {}
for kind in ('light', 'body'):
    op = out[(kind, 'open')]; mk = out[(kind, 'mark')]
    inc = np.diff(mk['hist']); a = op['atW'][1:]
    first = np.argmax(inc > 1e-30)
    mono = bool((inc >= 0).all()); active = np.nonzero(inc > 1e-12)[0]
    chk[kind] = dict(max_abs_diff_per_tick=float(abs(inc - a).max()), sum_diff=float(abs(inc.sum() - a.sum())), monotone=mono,
                     ticks_growing=[int(active[0]) + 1, int(active[-1]) + 1], open_total_at_W=float(a.sum()))
    # the open line's squares past W at the end equal what it took ... and the wall's count compared with that
    print(kind, 'one-for-one:', chk[kind])
# phases: same initial squares, different phases
ph = {}
for kind, variants in (('light', [(0.5, 1.0, 0.0), (1.3, 1.0, 0.0), (0.5, np.exp(0.7j), 0.0), (0.5, 1.0, 0.004), (-2.0, 1.0, 0.0)]),
                       ('body', [(0.5, 1.0, 0.0), (0.5, np.exp(0.7j), 0.0), (0.9, 1.0, 0.0)])):
    hs = [run(kind, 'mark', k, 700, g, ch) for (k, g, ch) in variants]
    base = hs[0]['hist']
    ph[kind] = [dict(k=float(v[0]), global_phase=bool(abs(v[1] - 1) > 0), chirp=v[2], count=float(h['count']),
                     max_hist_diff=float(abs(h['hist'] - base).max()), arrival_tick_half=int(np.argmax(h['hist'] > h['count'] / 2))) for v, h in zip(variants, hs)]
    for p in ph[kind]: print(kind, 'phases test:', p)
rec = {}
for key, r in out.items(): rec[key[0] + '/' + key[1]] = dict(count=float(r['count']), left=float(r['left']), right=float(r['right']), total=float(r['total']))
json.dump(dict(rec=rec, chk=chk, ph=ph), open('<local-path>', 'w'), indent=1, default=float)
