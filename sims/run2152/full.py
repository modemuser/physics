"""run2152, variant F: both reflections as full E12 reflections with the position term (run 2142's form), on the four
link coordinates.  Exact integers (int64, 50 ticks; sizes asserted).
    full hop (theta):  a1 = c a,  p = S_j(x) - <a1, theta>,  a <- a1 + p theta,  x_j <- x_j + p,   S_j(x) = sum_(i != j) x_i
    meeting of two on one pixel that make a root (n(a + b) = 2: r = a + b; n(a - b) = 2: r = a - b, 'own' or 'one'):
        reflection in -n_j - s r:   p = S_j(x) - <a, s r>,  a <- a + p s r,  x_j <- x_j + p.
        s = +1 is run 2142's form (theta -> r); s = -1 is the brief's hop +<a, r>.
    A-F: full hop of all, then the meeting.   B-F: a chronon that meets at the start of the tick gets c and the meeting
    (run 2151's version F) INSTEAD of the full hop with theta."""
from common import *
from collections import Counter
RES = {}
G = C8
ip = lambda u, v: np.einsum('...i,ij,...j->...', u, G, v)
THG = TH @ C8


def meet_part(a, x, j, s, plus1, cfirst):
    A = a @ CM.T if cfirst else a
    same = (x[:, 0] == x[:, 1]).all(1)
    nA = ip(A[:, 0], A[:, 0]); nB = ip(A[:, 1], A[:, 1]); nab = ip(A[:, 0], A[:, 1])
    rp = nA + nB + 2 * nab == 2; rm = (nA + nB - 2 * nab == 2) & ~rp
    meet = same & (rp | rm)
    r0 = s * np.where(rp[:, None], A[:, 0] + A[:, 1], A[:, 0] - A[:, 1])
    r1 = np.where((rm & (plus1 == 'own'))[:, None], -r0, r0)
    Sj = x[:, 0].sum(1) - x[:, 0, j]
    p0 = np.where(meet, Sj - ip(A[:, 0], r0), 0); p1 = np.where(meet, Sj - ip(A[:, 1], r1), 0)
    An = A.copy()
    An[:, 0] += p0[:, None] * r0; An[:, 1] += p1[:, None] * r1
    return meet, An, np.stack([p0, p1], 1)


def hop_part(a, x, j):
    a1 = a @ CM.T
    p = x.sum(2) - x[:, :, j] - a1 @ THG
    return a1 + p[:, :, None] * TH, p


def run(var, a, x, s, plus1="own", nt=50, phase=0):
    a = a.copy(); x = x.copy(); N = len(a)
    nmeet = np.zeros(N, np.int64); last = np.zeros(N, np.int64); size = []
    for t in range(nt):
        j = (phase + t) % 4
        if var == 'A':
            a, p = hop_part(a, x, j); x[:, :, j] += p
            meet, a, p = meet_part(a, x, j, s, plus1, False); x[:, :, j] += p
        else:
            meet, am, pm = meet_part(a, x, j, s, plus1, True)
            ah, ph = hop_part(a, x, j)
            a = np.where(meet[:, None, None], am, ah); x[:, :, j] += np.where(meet[:, None], pm, ph)
        nmeet += meet; last[meet] = t + 1
        assert np.abs(x).max() < 2 ** 27 and np.abs(a).max() < 2 ** 27, t
        size.append(float(np.abs(x).max(axis=(1, 2)).mean()))
    na = ip(a[:, 0], a[:, 0]); nb = ip(a[:, 1], a[:, 1])
    q = lambda v: (v * v).sum(-1) - v.sum(-1) ** 2
    return dict(nmeet=nmeet, last=last, roots_at_end=(na == 2) & (nb == 2), norm_kept=(na + q(x[:, 0]) == 2) & (nb + q(x[:, 1]) == 2),
                growth=[size[k + 4] / size[k] for k in (30, 36, 42)] if nt >= 48 else None, sep=np.abs(x[:, 0] - x[:, 1]).sum(1), x=x)


A0, B0 = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
A0, B0 = A0.ravel(), B0.ravel(); PR0 = PR[A0, B0]
a0 = np.stack([R[A0], R[B0]], 1)
cnt = lambda v: {str(k): int(c) for k, c in zip(*np.unique(np.asarray(v), return_counts=True))}
# the full hop alone: how long do the E8 parts stay roots, and the stretch
af = a0[:240 * 240:241].copy(); xf = np.zeros((240, 2, 4), np.int64)
left = np.zeros(240, np.int64)
for t in range(70):
    af, p = hop_part(af, xf, t % 4); xf[:, :, t % 4] += p
    isr = ip(af[:, 0], af[:, 0]) == 2
    left[(left == 0) & ~isr] = t + 1
RES['full_hop_alone'] = dict(tick_the_E8_part_first_leaves_the_roots=cnt(left), note='240 roots from x = 0; 0 = still a root at tick 70')
log(f"full hop alone: leaves roots at {RES['full_hop_alone']}")
for var in ('A', 'B'):
    for s in (1, -1):
        for plus1 in ('own', 'one'):
            S = run(var, a0, np.zeros((len(a0), 2, 4), np.int64), s, plus1)
            o = dict(stretch_per_4_ticks=S['growth'], stretch_per_tick=[g ** 0.25 for g in S['growth']])
            for prod in (-1, 1, 0):
                m = PR0 == prod
                o[str(prod)] = dict(starts=int(m.sum()), meetings=cnt(S['nmeet'][m]), last_meeting_tick=cnt(S['last'][m]),
                                    E8_parts_roots_at_tick_50=int(S['roots_at_end'][m].sum()), E12_norm_kept=int(S['norm_kept'][m].sum()),
                                    on_one_pixel_at_tick_50=int((S['sep'][m] == 0).sum()),
                                    median_separation_at_50=float(np.median(S['sep'][m])))
            RES[f"{var}-F,s={s:+d},{plus1},x0=0"] = o
            log(f"{var}-F s={s:+d} {plus1}: -1 meetings {o['-1']['meetings']} last {o['-1']['last_meeting_tick']} | +1 meetings {o['1']['meetings']} last {o['1']['last_meeting_tick']} | 0: {o['0']['meetings']} | stretch/tick {o['stretch_per_tick']}")
# other start pixels: box {-2..2}^4 x 4 phases, 40 pairs of product -1
rng = np.random.default_rng(2152)
box = np.array(np.meshgrid(*[np.arange(-2, 3)] * 4, indexing='ij')).reshape(4, -1).T
pick = rng.choice(np.nonzero(PR0 == -1)[0], 40, replace=False)
for var in ('A', 'B'):
    for s in (1, -1):
        tot = Counter(); lastc = Counter()
        for ph in range(4):
            X = np.repeat(box, 40, 0); pa = np.tile(pick, len(box))
            S = run(var, a0[pa], np.repeat(X[:, None, :], 2, 1), s, 'own', nt=40, phase=ph)
            tot.update(S['nmeet'].tolist()); lastc.update(S['last'].tolist())
        RES[f"{var}-F,s={s:+d},box"] = dict(starts=int(len(box) * 40 * 4), meetings=dict(sorted(tot.items())), last_meeting_tick=dict(sorted(lastc.items())))
        log(f"{var}-F box s={s:+d}: meetings {dict(sorted(tot.items()))}; last meeting {dict(sorted(lastc.items()))}")
save('full_forms', RES)
