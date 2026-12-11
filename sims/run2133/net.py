"""run2133: a net grown from meetings alone (BRIEF.md).

Things are chi: E8 roots (exact integer simple-root coordinates, src/python/physics/e8.py). Clocks synchronized: every chi ticks
together, so the day phase is common and drops out of every product and of the rule (checked in check_projection.py);
roots are carried as their frame-zero representatives. Per tick: a matching (each chi meets at most one other); a pair may
meet only if <a, b> = +-1 (orthogonal pass; equal/opposite pass). A meeting is one event (a place) with links to the
two events the chi came from.
  X1  (CRY-1579, joining, parents stay): a child chi is born with s_b(a) = a - <a,b> b (a+b for -1, a-b for +1);
       a and b keep their roots. One root out.
  X2  (reflection): a -> s_b(a), b -> s_a(b): each changes by exactly one root (-<a,b> b, -<a,b> a).
  X1m (side arm: two in, one out): a and b end, one chi with s_b(a) goes on.
Bodies (with-bodies arms): seeded groups of four chi with all mutual products +-1; each tick a body's members meet
each other first (a perfect matching inside the body if one is possible, else one pair), and only the rest meet outside.
Run's choices (not the structure's): the start (random roots with their opposites, seeds), the random maximal matching,
the body seeding and its priority, one seed event per starting chi at tick 0.
"""
import sys, json, time, argparse, os
import numpy as np
sys.path.insert(0, '<local-path>')
from physics.e8 import ROOTS, CARTAN, INDEX
from physics.tick import tick_matrix

HERE = '<local-path>'
R = np.array(ROOTS, dtype=np.int64)
P = R @ CARTAN @ R.T                                  # products, exact integers
NEG = np.array([INDEX[tuple(-x for x in r)] for r in ROOTS])
REFL = np.full((240, 240), -1, dtype=np.int64)        # index of s_{r_j}(r_i)
for i in range(240):
    for j in range(240):
        v = R[i] - P[i, j] * R[j]
        t = tuple(int(x) for x in v)
        if t in INDEX:
            REFL[i, j] = INDEX[t]
NB = [np.nonzero(np.abs(P[i]) == 1)[0] for i in range(240)]   # 112 partners each
W = tick_matrix()
WPERM = np.array([INDEX[tuple(int(x) for x in W @ R[i])] for i in range(240)])
WPOW = [np.arange(240)]
for _ in range(29):
    WPOW.append(WPERM[WPOW[-1]])
WPOW = np.array(WPOW)                                  # WPOW[t][i] = index of W^t r_i


def write_progress(key, info):
    fn = f'{HERE}/progress.json'
    try:
        d = json.load(open(fn))
    except Exception:
        d = {'started': time.time(), 'arms': {}}
    d['arms'][key] = info
    d['now'] = time.time()
    tmp = f'{fn}.{os.getpid()}.tmp'
    json.dump(d, open(tmp, 'w'), indent=1)
    os.replace(tmp, fn)


def find_body(rng, tries=100000):
    """Four roots with all six mutual products +-1 (none equal or opposite)."""
    for _ in range(tries):
        a = rng.integers(240)
        b = rng.choice(NB[a])
        common = [c for c in NB[a] if abs(P[b, c]) == 1]
        if not common:
            continue
        c = rng.choice(common)
        common2 = [d for d in common if abs(P[c, d]) == 1 and d != c]
        if not common2:
            continue
        d = rng.choice(common2)
        return [int(a), int(b), int(c), int(d)]
    raise RuntimeError('no body')


def grow(rule, n_free_roots, n_bodies, seed, max_events, max_ticks, key):
    rng = np.random.default_rng(seed)
    root = []          # chi -> root index
    last = []          # chi -> last event
    body = []          # chi -> body id or -1
    alive = []
    ev_tick, ev_par = [], []
    chi_events = []    # chi -> list of events
    def new_event(t, pars):
        ev_tick.append(t); ev_par.append(tuple(sorted(set(pars)))); return len(ev_tick) - 1
    def new_chi(r, e, bid=-1):
        root.append(int(r)); last.append(e); body.append(bid); alive.append(True); chi_events.append([e])
        return len(root) - 1
    starts = rng.choice(240, size=n_free_roots, replace=n_free_roots > 120)
    for r in starts:
        for rr in (r, NEG[r]):
            new_chi(rr, new_event(0, ()))
    bodies = []
    for k in range(n_bodies):
        members = []
        for r in find_body(rng):
            members.append(new_chi(r, new_event(0, ()), bid=k))
        bodies.append(members)
    log = []           # (tick, event, chi_a, chi_b, link_root_a, link_root_b, product)
    per_tick = []
    t0 = time.time()
    t = 0
    while len(ev_tick) < max_events and t < max_ticks:
        t += 1
        live = [i for i in range(len(root)) if alive[i]]
        matched = {}
        cnt = np.zeros(240, dtype=np.int64)
        lists = [[] for _ in range(240)]
        order = rng.permutation(live)
        for i in order:
            cnt[root[i]] += 1; lists[root[i]].append(i)
        pairs = []
        def take(i):
            matched[i] = True; cnt[root[i]] -= 1
        # bodies first
        for members in bodies:
            ms = [m for m in members if alive[m] and m not in matched]
            ok = lambda x, y: abs(P[root[x], root[y]]) == 1
            done = False
            if len(ms) == 4:
                pm = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
                for q in rng.permutation(3):
                    (i1, j1), (i2, j2) = pm[q]
                    if ok(ms[i1], ms[j1]) and ok(ms[i2], ms[j2]):
                        for x, y in ((ms[i1], ms[j1]), (ms[i2], ms[j2])):
                            take(x); take(y); pairs.append((x, y))
                        done = True
                        break
            if not done:
                cand = [(x, y) for ii, x in enumerate(ms) for y in ms[ii + 1:] if ok(x, y)]
                if cand:
                    x, y = cand[rng.integers(len(cand))]
                    take(x); take(y); pairs.append((x, y))
        # the rest: random maximal matching
        for a in order:
            if a in matched:
                continue
            take(a)
            nb = NB[root[a]]
            w = cnt[nb]
            s = w.sum()
            if s == 0:
                continue
            rb = nb[np.searchsorted(np.cumsum(w), rng.integers(s) + 1)]
            lst = lists[rb]
            while lst and lst[-1] in matched:
                lst.pop()
            b = lst.pop()
            take(b)
            pairs.append((a, b))
        # apply
        births = 0
        for a, b in pairs:
            ra, rb = root[a], root[b]
            p = int(P[ra, rb])
            e = new_event(t, (last[a], last[b]))
            sa, sb = int(REFL[ra, rb]), int(REFL[rb, ra])
            if rule == 'X1':
                la, lb = sa, sb
                c = new_chi(sa, e); births += 1
                last[a] = e; last[b] = e
                chi_events[a].append(e); chi_events[b].append(e)
            elif rule == 'X2':
                la = int(rb) if p == -1 else int(NEG[rb])       # a changes by -p * r_b
                lb = int(ra) if p == -1 else int(NEG[ra])
                root[a], root[b] = sa, sb
                last[a] = e; last[b] = e
                chi_events[a].append(e); chi_events[b].append(e)
            elif rule == 'X1m':
                la, lb = sa, sb
                alive[a] = False; alive[b] = False
                chi_events[a].append(e); chi_events[b].append(e)
                new_chi(sa, e)
            log.append((t, e, a, b, la, lb, p))
        nlive = sum(alive)
        per_tick.append(dict(t=t, meetings=len(pairs), live=nlive, events=len(ev_tick),
                             distinct_roots=len(set(root[i] for i in range(len(root)) if alive[i]))))
        if t % 5 == 0 or len(pairs) == 0:
            write_progress(key, dict(stage='grow', tick=t, events=len(ev_tick), live=nlive, meetings=len(pairs),
                                     secs=round(time.time() - t0, 1)))
        if len(pairs) == 0:
            break
    return dict(root=root, last=last, body=body, alive=alive, ev_tick=ev_tick, ev_par=ev_par,
                chi_events=chi_events, log=log, per_tick=per_tick, bodies=bodies, grow_secs=time.time() - t0)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--rule', default='X2')
    ap.add_argument('--roots', type=int, default=8)
    ap.add_argument('--bodies', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--max_events', type=int, default=400)
    ap.add_argument('--max_ticks', type=int, default=200)
    a = ap.parse_args()
    G = grow(a.rule, a.roots, a.bodies, a.seed, a.max_events, a.max_ticks, 'test')
    print(len(G['ev_tick']), 'events', G['per_tick'][-1], round(G['grow_secs'], 2), 's')
