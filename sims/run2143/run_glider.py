"""run2143, measure (4) continued: finite patterns of the reduced rule (x <- -(x + h) mod 3, uniform background) that
translate exactly (gliders) or repeat in place (oscillators).
EXACT and EXHAUSTIVE over every pattern supported in the patch (all 3^n of them at once), by linear algebra over F_3:
the rule is linear, so a pattern v in the patch P with  U^t v = sigma T_s v  (sigma = +-1, T_s a lattice translation)
is a null vector of (U^t - sigma T_s) restricted to P.  For every t = 1..TMAX, every start phase t0 and every
translation s on a torus; hits are checked again on a second torus size and by direct simulation.
Cross-check: brute force over all 3^9 seeds of a 3x3 patch by direct simulation (two arms)."""
from plate import *
import itertools
RES = {}
TMAX = 200


def patch_sites(A, w):
    if A.kind != 'BCC':
        return A.index(np.array(list(itertools.product(range(w), repeat=2)))), w
    c = np.array(list(itertools.product(range(w), repeat=3)))
    return np.concatenate([A.index(2 * c), A.index(2 * c + 1)]), 2 * w


def search(name, L, w, t0, tmax=TMAX, only=None):
    A = make(name, L)
    patch, W = patch_sites(A, w)
    ncol = len(patch)
    X = np.zeros((ncol, A.N), dtype=np.int8); X[np.arange(ncol), patch] = 1
    hits = []
    strips = [[(((A.coords[:, d] - s) % A.M) >= W) for s in range(A.M)] for d in range(A.D)]     # rows OUTSIDE the strip at s
    for t in range(1, tmax + 1):
        A.tick3(X, t0 + t - 1)
        if only is not None and t not in only:
            continue
        M = X.T.astype(np.int16)
        ok = [[s for s in range(A.M) if rank3(M[strips[d][s]]) < ncol] for d in range(A.D)]
        if not all(ok):
            continue
        for s in itertools.product(*ok):
            if A.kind == 'BCC' and len(set(v % 2 for v in s)) != 1:
                continue
            j = int(A.index(np.array(s)))
            tr = A.translate(j)                               # site i -> site i + s
            win = tr[patch]
            out = np.ones(A.N, dtype=bool); out[win] = False
            Kb = null3(M[out])
            if Kb.shape[1] == 0:
                continue
            MK = (M[win] @ Kb) % 3                            # U^t v on the window, v = Kb w
            for sg in (1, 2):
                Wn = null3((MK - sg * Kb) % 3)               # (T_s v) on the window = v in patch order
                if Wn.shape[1]:
                    V = (Kb @ Wn) % 3
                    sup = (V != 0).sum(0)
                    hits.append(dict(t=t, shift=[int(x) for x in ((np.array(s) + A.M // 2) % A.M - A.M // 2)], sign=1 if sg == 1 else -1,
                                     dim=int(Wn.shape[1]), least_support_among_basis=int(sup.min()),
                                     example=[int(x) for x in V[:, int(np.argmin(sup))]]))
    return hits, A, patch


def verify(name, hit, patch_coords, t0, L=96, M1=None):
    """direct simulation on a larger torus (no wrap up to tick 40): the pattern after hit['t'] ticks is sign x the pattern
    shifted, and again after 2t, 3t.  The shift found on the small torus is known only modulo its size M1: all lifts are tried;
    hit['shift'] is replaced by the lift that works."""
    A = make(name, L)
    v = np.zeros(A.N, dtype=np.int8); v[A.index(patch_coords)] = hit['example']
    reps = max(1, min(3, 40 // hit['t']))
    lifts = [np.array(hit['shift']) + M1 * np.array(k) for k in itertools.product((-1, 0, 1), repeat=A.D)] if M1 else [np.array(hit['shift'])]
    lifts = [l for l in lifts if np.abs(l).max() <= (hit['t'] if A.kind != 'BCC' else 2 * hit['t']) + 1]
    for lift in lifts:
        X = v.copy(); good = True
        for rep in range(1, reps + 1):
            for t in range(hit['t']):
                A.tick3(X, t0 + (rep - 1) * hit['t'] + t)
            sh = np.zeros(A.N, dtype=np.int8)
            sh[A.index(A.coords + rep * lift)] = v
            sg = 1 if hit['sign'] == 1 or rep % 2 == 0 else 2
            good &= bool(((sg * sh) % 3 == X).all())
            if not good: break
        if good:
            hit['shift'] = [int(x) for x in lift]
            return True, reps
    return False, reps


def even_shift(A, sh):
    """is the translation a symmetry of the schedule (it keeps every parity functional)?"""
    j = int(A.index(np.array(sh)))
    return all(int(A.phi[k][j]) == int(A.phi[k][0]) for k in range(len(A.dirs)))


GL = {}
plan = [(n, 24, 28, 4) for n in ['Q2', 'SQ3a', 'SQ3b', 'TRI123', 'TRI132', 'TRI123B', 'TRI132B', 'SQ3bu', 'SQ3br']] + \
       [(n, 6, 8, 2) for n in ['BCC3', 'BCC3m', 'BCC4c', 'BCC4cm', 'BCC4p', 'BCC4pm', 'BCC4cu']]
for name, L1, L2, w in plan:
    per = make(name, L1).period
    row = {}
    for t0 in range(per):
        h1, A, patch = search(name, L1, w, t0)
        pc = A.coords[patch]
        confirmed, coincid, late = [], [], []
        for h in h1:
            if h['t'] <= 40:                                   # judged by direct simulation on a torus of 96 (no wrap)
                good, reps = verify(name, h, pc, t0, M1=A.M)
                (confirmed if good else coincid).append(h)
            else:
                late.append(h)
        late_ticks = sorted(set(h['t'] for h in late))
        on2 = set()
        if late_ticks:                                        # a pattern of the plane shows on every torus: look on a second one
            h2, _, _ = search(name, L2, w, t0, only=set(late_ticks))
            on2 = set(h['t'] for h in h2)
        fam = set(h['t'] for h in confirmed)
        multiples = [t for t in sorted(on2) if any(t % f == 0 for f in fam)]
        unresolved = [t for t in sorted(on2) if t not in multiples]
        row[f"start_phase_{t0}"] = dict(hits_on_first_torus=len(h1),
                                         confirmed_on_the_plane=[dict(period=h['t'], shift=h['shift'], sign=h['sign'], dim=h['dim'], least_support=h['least_support_among_basis'],
                                                                      shift_keeps_the_schedule=even_shift(A, h['shift']), period_is_a_multiple_of_the_schedule=h['t'] % per == 0,
                                                                      pattern_in_patch_order=h['example']) for h in confirmed][:16],
                                         confirmed_count=len(confirmed),
                                         speeds=sorted(set((tuple(round(x / h['t'], 3) for x in h['shift'])) for h in confirmed)),
                                         dims_by_period_and_shift={f"{h['t']} {h['shift']}": h['dim'] for h in confirmed},
                                         hits_that_fail_on_the_plane_ticks=sorted(set(h['t'] for h in coincid)),
                                         hits_after_tick_40_ticks=late_ticks, of_these_also_on_second_torus=sorted(on2),
                                         of_these_multiples_of_a_confirmed_period=multiples, unresolved_after_tick_40=unresolved)
    allconf = sum(v['confirmed_count'] for v in row.values())
    unres = sorted(set(t for v in row.values() for t in v['unresolved_after_tick_40']))
    wrap = sorted(set(t for v in row.values() for t in v['hits_after_tick_40_ticks'] if t not in v['of_these_also_on_second_torus']))
    coin = sorted(set(t for v in row.values() for t in v['hits_that_fail_on_the_plane_ticks']))
    GL[name] = dict(torus=[L1, L2], patch=f"{w}x{w}" + (f"x{w} cubes ({2 * w ** 3} sites)" if make(name, L1).kind == 'BCC' else f" ({w * w} sites)"),
                    ticks_searched=TMAX, by_start_phase=row, any_glider_or_oscillator=bool(allconf), unresolved_ticks=unres,
                    torus_wraps_ticks_first_torus_only=wrap, hits_to_tick_40_that_fail_on_the_plane_ticks=coin)
    sp = sorted(set(s for v in row.values() for s in v['speeds']))
    progress('glider', name, f"patch {GL[name]['patch']}, t <= {TMAX}, all {per} start phases: " + (f"FOUND {allconf} exact (period <= 40, shift, sign) solutions; least period {min(h['period'] for v in row.values() for h in v['confirmed_on_the_plane'])}; "
             f"speeds (lattice coordinates a tick) {sp}" if allconf else "NONE translates or repeats") + f"; hits up to tick 40 that fail on the plane (one-tick coincidences, wraps of the small torus) at ticks {coin}; wraps of the first torus only at ticks {wrap[:12]}; unresolved ticks {unres[:12]}")
    save('glider', dict(RES, linear_search=GL))
RES['linear_search'] = GL

# ---- brute force cross-check: all 3^9 seeds in a 3x3 patch, direct simulation on the plane (torus 64, 28 ticks: no wrap)
BF = {}
for name in ('TRI123', 'SQ3b'):
    A = make(name, 64); TB = 28
    patch = A.index(np.array(list(itertools.product(range(3), repeat=2))))
    seeds = np.array(list(itertools.product(range(3), repeat=9)), dtype=np.int8)[1:]
    X0 = np.zeros((len(seeds), A.N), dtype=np.int8); X0[:, patch] = seeds
    X = X0.copy(); n0 = (X0 != 0).sum(1)
    found = {}
    for t in range(TB):
        A.tick3(X, t)
        if (t + 1) % A.period:
            continue
        cand = np.nonzero((X != 0).sum(1) == n0)[0]
        for i in cand:
            if int(i) in found: continue
            w0 = np.nonzero(X0[i])[0]; w1 = np.nonzero(X[i])[0]
            for j in w1:                                           # the first seed pixel lands on pixel j
                d = A.coords[j] - A.coords[w0[0]]
                im = A.index(A.coords[w0] + d)
                for sg in (1, 2):
                    if (X[i][im] == (sg * X0[i][w0]) % 3).all():
                        found[int(i)] = dict(period=t + 1, shift=[int(x) for x in ((d + A.M // 2) % A.M - A.M // 2)], sign=1 if sg == 1 else -1, pixels=int(n0[i]))
                        break
                if int(i) in found: break
    per = {}
    for i, f in found.items():
        per.setdefault((f['period'], tuple(f['shift']), f['sign']), []).append(i)
    BF[name] = dict(seeds=len(seeds), ticks=TB, torus=64, start_phase=0, seeds_that_translate_or_repeat=len(found),
                    by_period_shift_sign={str(k): len(v) for k, v in sorted(per.items())},
                    note="a seed counts when at a tick that is a multiple of the schedule's period the plate is +- the seed translated")
    progress('glider', f'brute force {name}', f"{len(seeds)} seeds of a 3x3 patch, {TB} ticks on the plane: {len(found)} translate or repeat; by (period, shift, sign): {BF[name]['by_period_shift_sign']}")
RES['brute_force_3x3'] = BF
save('glider', RES)
