"""Run 1032: turning rules on the 27 links that mix kinds of the same sort (see lab_notes.md).
usage: mixed1032.py check | one | direction | two"""
import itertools, json, os, sys
import numpy as np
from scipy.optimize import minimize
HERE = os.path.dirname(os.path.abspath(__file__))
what = sys.argv[1]; OUT = {}
D = np.array(list(itertools.product((-2, 0, 2), repeat=3)), float)
p = [lambda d: np.ones_like(d) / np.sqrt(3), lambda d: d / np.sqrt(8), lambda d: (d * d - 8 / 3) / np.sqrt(32 / 3)]
mono = {abc: p[abc[0]](D[:, 0]) * p[abc[1]](D[:, 1]) * p[abc[2]](D[:, 2]) for abc in itertools.product(range(3), repeat=3)}


def m(i=None, one=0, rest=0, k=None, at_k=0):
    """a monomial: `one` on axis i, `at_k` on axis k, `rest` elsewhere"""
    return mono[tuple(one if a == i else (at_k if a == k else rest) for a in range(3))]


s2, s3, s6 = np.sqrt(2), np.sqrt(3), np.sqrt(6)
# aligned components of every kind
A = [[mono[(0, 0, 0)]], [sum(m(i, 2, 0) for i in range(3)) / s3], [sum(m(i, 0, 2) for i in range(3)) / s3], [mono[(2, 2, 2)]]]            # one number
T = [[m(i, 1, 0) for i in range(3)],
     [sum(m(i, 1, 0, k, 2) for k in range(3) if k != i) / s2 for i in range(3)],
     [m(i, 1, 2) for i in range(3)]]                                                                                                 # a direction
G = [[m(k, 0, 1) for k in range(3)], [m(k, 2, 1) for k in range(3)]]                                                                  # two directions (k: the axis left out)
def eg(f):
    return [(f(0) - f(1)) / s2, (f(0) + f(1) - 2 * f(2)) / s6]
Eg = [eg(lambda i: m(i, 2, 0)), eg(lambda i: m(i, 0, 2))]                                                                             # the diagonal parts
def others(i):
    return [k for k in range(3) if k != i]
U = [[(m(i, 1, 0, others(i)[0], 2) - m(i, 1, 0, others(i)[1], 2)) / s2 for i in range(3)]]                                            # three more
X = [[mono[(1, 1, 1)]]]                                                                                                               # all three directions
allv = np.array([v for kind in A + T + G + Eg + U + X for v in kind])
assert allv.shape == (27, 27) and np.allclose(allv @ allv.T, np.eye(27), atol=1e-12)


def Q(q):
    """going one link, to first order: the pattern v becomes (q.d / 2) v; speeds in sites per original step"""
    return (D @ q) / 2


def mix(kinds, w):
    """the components of the mixture sum_k w_k kinds[k]"""
    return [sum(wk * kind[c] for wk, kind in zip(w, kinds)) for c in range(len(kinds[0]))]


def speeds(thing, partner, q):
    """singular values of the block that going one link makes between a thing and its partner"""
    Cm = np.array([[pv @ (Q(q) * tv) for tv in thing] for pv in partner])
    return np.sort(np.linalg.svd(Cm, compute_uv=False))[::-1][:len(thing)]


rng = np.random.default_rng(7)
QS = [v / np.linalg.norm(v) for v in ([1, 0, 0], [1, 1, 0], [1, 1, 1], [0.36, 0.48, 0.8], *rng.standard_normal((6, 3)))]


def spread(thing, partner):
    S = np.array([np.pad(speeds(thing, partner, q), (0, max(0, len(thing) - len(partner))))[:len(thing)] for q in QS])
    return float(S.std(axis=0).max()), S.mean(axis=0)


def unit(a):
    a = np.asarray(a, float); return a / np.linalg.norm(a)


def flat(kinds):
    return [v for kind in kinds for v in kind]


if what == "check":
    # run 1031's simplest rule with a travelling direction: the thing is the third kind with a direction, the partner all even kinds
    sp, mean = spread(T[2], flat(A + G + Eg))
    print(f"the third kind with a direction, all even kinds as partner: speeds {np.round(mean, 4)} (run 1031: 1.0, 0.577, 0.577); spread over directions {sp:.1e}")
    sp, mean = spread(X[0], flat(G))
    print(f"all three directions with two directions: speed {np.round(mean, 4)} (run 1031: 1.0); spread {sp:.1e}")
    OUT = dict(direction=mean.tolist())

elif what == "one":
    # a field of one number a (mixture of the four kinds), partner: all kinds with a direction
    K = np.array([[sum((tv @ (Q(QS[3]) * A[i][0])) * (tv @ (Q(QS[3]) * A[j][0])) for tv in flat(T)) for j in range(4)] for i in range(4)])
    w, v = np.linalg.eigh(K)
    print("a field of one number, with every kind of direction as its partner: the four speeds it can have at most, by mixture:", np.round(np.sqrt(np.maximum(w, 0)), 4))
    print("   the fastest mixture of the four kinds (nothing; moved on one, two, three axes):", np.round(v[:, -1], 3))
    for i in range(4):
        print(f"   kind {i} alone: {np.sqrt(K[i, i]):.4f}")
    OUT = dict(speeds=np.sqrt(np.maximum(w, 0)).tolist(), fastest=v[:, -1].tolist())

elif what == "direction":
    found = []
    def build(x):
        t = unit(x[0:3]); g = unit(x[3:5]); e = unit(x[5:7]); a = x[7:11]
        thing = mix(T, t); partner = mix(G, g) + mix(Eg, e)
        if np.linalg.norm(a) > 1e-9:
            partner = partner + mix(A, unit(a))
        return thing, partner, t, g, e
    for trial in range(120):
        with_a = trial % 2 == 0
        x0 = rng.standard_normal(11)
        if not with_a:
            x0[7:11] = 0
        f = (lambda x: spread(*build(x)[:2])[0]) if with_a else (lambda x: spread(*build(np.concatenate([x, np.zeros(4)]))[:2])[0])
        r = minimize(f, x0 if with_a else x0[:7], method="Nelder-Mead", options=dict(xatol=1e-10, fatol=1e-13, maxiter=6000, maxfev=6000))
        if r.fun < 1e-6:
            x = r.x if with_a else np.concatenate([r.x, np.zeros(4)])
            thing, partner, t, g, e = build(x); _, mean = spread(thing, partner)
            if mean[1] > 1e-3:
                found.append((float(mean[0]), float(mean[1]), with_a, t.tolist()))
    F = np.array([(a, b) for a, b, _, _ in found])
    ratio = F[:, 0] / F[:, 1]
    OUT = dict(n=len(found), cT_min=float(F[:, 1].min()), cT_max=float(F[:, 1].max()), cL_min=float(F[:, 0].min()), cL_max=float(F[:, 0].max()),
               ratio_min=float(ratio.min()), ratio_max=float(ratio.max()), sample=found[:40])
    print(f"rules alike in all directions with a travelling direction, found by search: {len(found)} of 120 starts")
    print(f"   speed across its direction: {F[:, 1].min():.4f} to {F[:, 1].max():.4f}; along: {F[:, 0].min():.4f} to {F[:, 0].max():.4f}; along over across: {ratio.min():.4f} to {ratio.max():.4f} (2/sqrt(3) = {2 / np.sqrt(3):.4f})")
    na = [r for (a, b, wa, _), r in zip(found, ratio) if not wa]
    print(f"   without a one-number partner ({len(na)} cases): along over across {min(na):.4f} to {max(na):.4f}")

elif what == "two":
    # the thing: a mixture of the two kinds with two directions and of the two kinds of diagonal parts, as one thing of five numbers
    best = {}
    for label, use_t, use_u, use_x in (("a direction only", True, False, False), ("a direction and three more", True, True, False), ("a direction and all three", True, False, True),
                                       ("all three sorts", True, True, True), ("three more and all three", False, True, True)):
        sols = []
        def build(x):
            g = unit(x[0:2]); e = unit(x[2:4])
            thing = mix(G, g) + mix(Eg, e); partner = []
            if use_t:
                k = 3 if len(x) >= 13 else 1                  # up to three mixtures of the kinds with a direction
                tm = np.linalg.qr(np.array(x[4:4 + 3 * k]).reshape(k, 3).T)[0].T
                for row in tm:
                    partner = partner + mix(T, row)
            if use_u:
                partner = partner + U[0]
            if use_x:
                partner = partner + X[0]
            return thing, partner
        for nmix in (1, 3):
            for trial in range(24):
                x0 = rng.standard_normal(4 + (3 * nmix if use_t else 0))
                if nmix == 1 and use_t:
                    x0 = x0[:7]
                elif not use_t:
                    x0 = x0[:4]
                r = minimize(lambda x: spread(*build(x))[0], x0, method="Nelder-Mead", options=dict(xatol=1e-10, fatol=1e-13, maxiter=6000, maxfev=6000))
                thing, partner = build(r.x); sp, mean = spread(thing, partner)
                sols.append((sp, tuple(np.round(mean, 3)), nmix))
                if not use_t:
                    break
        ok = sorted({s[1] for s in sols if s[0] < 1e-6})
        least = min(s[0] for s in sols)
        best[label] = dict(alike=[list(o) for o in ok], least_spread=least)
        print(f"partners: {label}: smallest spread over directions reached {least:.1e}; speeds of the five parts where alike in all directions: {ok[:8] if ok else 'none found'}", flush=True)
    OUT = best
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1, default=float)
