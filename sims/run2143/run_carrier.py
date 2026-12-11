"""run2143, measure (4): carriers.  Uniform, period-2 and period-3 backgrounds with one pixel changed; the reduced
rule over F_3 and its impulse response; exhaustive search for finite patterns that translate or repeat (gliders,
oscillators) on the reduced rule, by linear algebra over F_3 (exact) and by brute force (3^9 seeds, cross-check)."""
from plate import *
import itertools
RES = {}
MAIN = ['Q2', 'SQ3a', 'SQ3b', 'TRI123', 'TRI132', 'BCC3', 'BCC3m', 'BCC4c', 'BCC4p']
a0 = 0
cands = {int(p): int(np.nonzero(PR[a0] == p)[0][0]) for p in (-2, -1, 0, 1)}


def classify(ns, moved):
    """ns: differing chronons by tick; moved: displacement of their centre between the middle and the last tick."""
    T = len(ns)
    if max(ns) == 0: return 'nothing differs'
    if max(ns) <= 1: return 'stays put (one pixel)'
    m1 = max(ns[T // 4:T // 2]); m2 = max(ns[3 * T // 4:])
    if m2 > m1 + 1: return 'wake (grows)'
    if moved > 2: return 'CARRIER (compact, does not grow, moves)'
    return 'compact, does not grow, not moved'


def signal(A, bg, imp, src, T):
    """bg: (N,) roots; imp: list of roots put at site src; differing CHRONONS against the undisturbed run."""
    S = np.repeat(bg[None], len(imp), 0); S2 = S.copy(); S2[np.arange(len(imp)), src] = imp
    rr = A.relreal(src)
    ns = np.zeros((T, len(imp)), dtype=int); com = np.zeros((T, len(imp), A.D))
    for t in range(T):
        A.tick(S, t); A.tick(S2, t)
        Dm = LINE[S] != LINE[S2]
        ns[t] = Dm.sum(1)
        com[t] = (Dm[:, :, None] * rr[None]).sum(1) / np.maximum(1, ns[t])[:, None]
    return ns, com, S2


def Tmax(A):
    return (A.L - 6) if A.sched == 'one' else (A.L // 2 - 2 if A.kind != 'BCC' else A.L // 2 - 1)


# ---- C1: uniform background, all 240 single impurities
C1 = {}
for name in MAIN:
    kind = make(name, 8).kind
    A = make(name, 48 if kind != 'BCC' else 16); T = Tmax(A)
    bg = np.full(A.N, a0)
    ns, com, _ = signal(A, bg, np.arange(240), 0, T)
    kinds = {}
    for c in range(240):
        mv = float(np.linalg.norm(com[-1, c] - com[T // 2, c]))
        key = (int(PR[a0, c]), classify(ns[:, c], mv))
        kinds.setdefault(key, []).append(int(ns[-1, c]))
    bycls = {}
    srcs = [tuple(cc) for cc in itertools.product((0, 1), repeat=2)] if kind != 'BCC' else [(0, 0, 0), (1, 1, 1)]
    for t0 in range(A.period):
        for cc in srcs:
            s_ = int(A.index(np.array(cc)))
            S = np.full(A.N, a0); S2 = S.copy(); S2[s_] = cands[-1]; rr = A.relreal(s_); nn = []; cm = []
            for t in range(T):
                A.tick(S, t0 + t); A.tick(S2, t0 + t); Dm = LINE[S] != LINE[S2]; nn.append(int(Dm.sum())); cm.append((Dm[:, None] * rr).sum(0) / max(1, Dm.sum()))
            bycls[f"start phase {t0}, pixel class {cc}"] = dict(kind=classify(nn, float(np.linalg.norm(cm[-1] - cm[T // 2]))), differing_at_last_tick=nn[-1], most=max(nn),
                                                             moved_per_tick=[round(float(x), 3) for x in (cm[-1] - cm[T // 2]) / (T - 1 - T // 2)])
    C1[name] = dict(L=A.L, ticks=T, one_pixel_with_product_minus_1_by_start_phase_and_pixel_class=bycls, by_product_with_background={f"<a,c>={k[0]}: {k[1]}": dict(roots=len(v), differing_at_last_tick=sorted(set(v))) for k, v in sorted(kinds.items())},
                    differing_by_tick_product_minus_1=[int(v) for v in ns[:, cands[-1]]], differing_by_tick_product_plus_1=[int(v) for v in ns[:, cands[1]]])
    car = [k for k, v in bycls.items() if v['kind'].startswith('CARRIER')]
    progress('carrier', f'uniform {name}', '; '.join(f"{k}: {v['roots']} roots, differing at tick {T}: {v['differing_at_last_tick']}" for k, v in C1[name]['by_product_with_background'].items())
             + f"; <a,c> = -1 over all start phases and pixel classes: kinds {sorted(set(v['kind'] for v in bycls.values()))}; carriers at: {car}")
RES['C1_uniform_background'] = C1
save('carrier', RES)

# ---- C2: the reduced rule.  <a,c> = -1: chronons a (0), c (1), a + c (2); every third: x <- -(x + h) mod 3.
c = cands[-1]
third = INDEX[tuple(int(v) for v in R[a0] + R[c])]
code = np.full(240, -1); code[[a0, NEG[a0]]] = 0; code[[c, NEG[c]]] = 1; code[[third, NEG[third]]] = 2
C2 = {}
for name in MAIN:
    kind = make(name, 8).kind
    A = make(name, 16 if kind != 'BCC' else 8)
    r2 = np.random.default_rng(3)
    X = r2.integers(0, 3, size=A.N); S = np.array([a0, c, third])[X]
    ok = True
    for t in range(200):
        A.tick(S, t); A.tick3(X, t); ok &= bool((code[S] == X).all())
    # a full tick on a pixel that is target in every third (h_k = the actor's value when third k happens)
    okf = None; form = None
    if name in ('BCC3', 'BCC4p'):
        X = r2.integers(0, 3, size=A.N); X0 = X.copy(); A.tick3(X, 0)
        tg = np.nonzero(A.phi[0] == 0)[0]
        h = [X0[A.nbr[k][tg]] for k in A.order]
        if name == 'BCC3':
            okf = bool((X[tg] == (-X0[tg] - h[0] + h[1] - h[2]) % 3).all()); form = "x' = -x - h1 + h2 - h3 (mod 3), all h old values"
        else:
            okf = bool((X[tg] == (X0[tg] + h[0] - h[1] + h[2] - h[3]) % 3).all()); form = "x' = x + h1 - h2 + h3 - h4 (mod 3), all h old values"
    C2[name] = dict(reduced_rule_equals_the_root_rule_on_random_A2_plates_200_ticks=bool(ok), full_tick_formula=form, full_tick_formula_holds=okf)
progress('carrier', 'reduced rule', '; '.join(f"{n}: {v['reduced_rule_equals_the_root_rule_on_random_A2_plates_200_ticks']}" + (f", {v['full_tick_formula']}: {v['full_tick_formula_holds']}" if v['full_tick_formula'] else '') for n, v in C2.items()))
RES['C2_reduced_rule'] = C2

# ---- C3: impulse response of the reduced rule (= the difference field on ANY background inside the A2, by linearity)
def group2(kind):
    g = []
    if kind == 'SQ':
        for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            g.append((f'rot e1->({a},{b})', np.array([[a, -b], [b, a]]))); g.append((f'mir e1->({a},{b})', np.array([[a, b], [b, -a]])))
    else:
        d = [np.array((1, 0)), np.array((0, 1)), np.array((-1, -1))]
        for perm in itertools.permutations(range(3)):
            for sgn in (1, -1):
                even = perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
                g.append((('rot' if even else 'mir') + f" d->{'-' if sgn < 0 else ''}{[p + 1 for p in perm]}", np.stack([sgn * d[perm[0]], sgn * d[perm[1]]], 1)))
    return g


C3 = {}
IMP = {}
for name in MAIN:
    kind = make(name, 8).kind
    A = make(name, 128 if kind != 'BCC' else 32); T = Tmax(A)
    if kind != 'BCC': T = min(T, 60)
    srcs = [int(A.index(np.array(cc))) for cc in itertools.product((0, 1), repeat=2)] if kind != 'BCC' else [int(A.index(np.zeros(3, dtype=int))), int(A.index(np.ones(3, dtype=int)))]
    X = np.zeros((len(srcs), A.N), dtype=np.int8); X[np.arange(len(srcs)), srcs] = 1
    cnt = []
    for t in range(T):
        A.tick3(X, t); cnt.append([int(v) for v in (X != 0).sum(1)])
    IMP[name] = X.copy()
    cnt = np.array(cnt)
    tt = np.arange(1, T + 1); m = tt >= T // 2
    ent = dict(L=A.L, ticks=T, nonzero_by_tick_per_source_class=cnt.T.tolist(),
               growth_exponent_fit=[round(float(np.polyfit(np.log(tt[m]), np.log(np.maximum(1, cnt[m, i])), 1)[0]), 3) for i in range(len(srcs))],
               least_nonzero_after_tick_4=int(cnt[4:].min()), ticks_at_which_count_is_at_most_4=[int(t) for t in tt if cnt[t - 1].min() <= 4])
    if kind != 'BCC':
        rr = A.rel(srcs[0])
        syms = []
        for lab, Mx in group2(kind):
            idx = A.index(rr @ Mx.T + A.coords[srcs[0]])
            for sg in (1, 2):
                if ((sg * X[0][idx]) % 3 == X[0]).all(): syms.append(lab + (' (times -1)' if sg == 2 else ''))
        ent['exact_symmetries_of_the_impulse_response_class0_last_tick'] = syms
        Lh = 20; pic = []
        for b2 in range(Lh, -Lh - 1, -1):
            pic.append(''.join('.12'[X[0][A.index(np.array((a1, b2)))]] for a1 in range(-Lh, Lh + 1)))
        ent['impulse_response_class0_last_tick_x1_right_x2_up'] = pic
    C3[name] = ent
    progress('carrier', f'impulse {name}', f"nonzero by tick (class 0): {cnt[:, 0].tolist()[:24]}; exponent {ent['growth_exponent_fit']}; least after tick 4: {ent['least_nonzero_after_tick_4']}"
             + (f"; exact symmetries {ent['exact_symmetries_of_the_impulse_response_class0_last_tick']}" if kind != 'BCC' else ''))
# the two orders against each other, exactly: is the impulse response of (1,3,2) an image of that of (1,2,3)?
A = make('TRI123', 128)
rel = {}
for lab, Mx in group2('TRI'):
    for sh in itertools.product((0, 1), repeat=2):
        for sg in (1, 2):
            for ca in range(4):
                idx = A.index(A.coords @ Mx.T + np.array(sh))
                if ((sg * IMP['TRI132'][ca][idx]) % 3 == IMP['TRI123'][0]).all(): rel[f"{lab} shift {sh} class {ca} sign {sg}"] = True
C3['TRI132_impulse_is_an_image_of_TRI123_impulse_class0'] = list(rel.keys())
progress('carrier', 'impulse orders', f"images of the (1,3,2) impulse response equal to the (1,2,3) one: {list(rel.keys())}")
RES['C3_impulse_response'] = C3
save('carrier', RES)

# ---- C4: backgrounds of period 2 and 3 along direction 1, all 240 impurities; random 3x3 patches on a uniform background
C4 = {}
orth = [int(v) for v in np.nonzero(PR[a0] == 0)[0]]
o1 = orth[0]; o2 = [v for v in orth if PR[o1, v] == 0][0]
for name in MAIN:
    kind = make(name, 8).kind
    A = make(name, 48 if kind != 'BCC' else 18); T = Tmax(A)
    c1 = A.coords[:, 0] if kind != 'BCC' else A.coords[:, 0] // 2
    out = {}
    bgs = {'period 2, <c0,c1> = -1': np.array([a0, c])[c1 % 2], 'period 2, <c0,c1> = 0': np.array([a0, o1])[c1 % 2],
           'period 3, the three chronons of an A2': np.array([a0, c, third])[c1 % 3], 'period 3, three orthogonal roots': np.array([a0, o1, o2])[c1 % 3]}
    for lab, bg in bgs.items():
        imp = np.arange(240)
        ns, com, _ = signal(A, bg, imp, 0, T)
        kinds = {}
        for cc in range(240):
            if cc == bg[0]: continue
            mv = float(np.linalg.norm(com[-1, cc] - com[T // 2, cc]))
            kinds.setdefault(classify(ns[:, cc], mv), []).append(int(ns[-1, cc]))
        out[lab] = {k: dict(roots=len(v), differing_at_last_tick_min_max=[min(v), max(v)]) for k, v in kinds.items()}
    if kind != 'BCC':                                       # random 3x3 patches of roots on the uniform background
        r2 = np.random.default_rng(11); npat = 2000
        S = np.full((npat, A.N), a0); S2 = S.copy()
        patch = A.index(np.array(list(itertools.product(range(3), repeat=2))))
        S2[:, patch] = r2.integers(0, 240, size=(npat, 9))
        rr = A.relreal(0); n0 = (LINE[S] != LINE[S2]).sum(1)
        hist = []
        for t in range(T):
            A.tick(S, t); A.tick(S2, t)
            hist.append((LINE[S] != LINE[S2]).sum(1))
        hist = np.array(hist)
        out['2000 random 3x3 patches on a uniform background'] = dict(differing_at_last_tick_min_median_max=[int(hist[-1].min()), float(np.median(hist[-1])), int(hist[-1].max())],
                                                                       patches_never_above_12_differing=int((hist.max(0) <= 12).sum()),
                                                                       patches_with_at_most_9_differing_at_last_tick=int((hist[-1] <= 9).sum()))
    C4[name] = dict(L=A.L, ticks=T, backgrounds=out)
    progress('carrier', f'backgrounds {name}', '; '.join(f"{lab}: " + ', '.join(f"{k} x{v['roots']} {v['differing_at_last_tick_min_max']}" if 'roots' in v else '' for k, v in o.items() if isinstance(v, dict)) if 'random' not in lab else f"{lab}: {o}" for lab, o in out.items()))
RES['C4_other_backgrounds'] = C4
save('carrier', RES)
