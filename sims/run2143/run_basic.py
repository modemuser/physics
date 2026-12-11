"""run2143, measure (1): reversibility, counts, W drops out, freezing, recurrence.  Exact integers (root indices)."""
from plate import *
RES = {}
ALL = ARMS2D + ARMS3D

# ---- 0: the pair map; Q2 is run 2142's 'plus'
invol = bool(all((REFL[b, REFL[b]] == np.arange(240)).all() for b in range(240)))
wcomm = bool(all((WPERM[REFL[b]] == REFL[WPERM[b], WPERM]).all() for b in range(240)))
linemap = bool(all((LINE[REFL[b]] == LINE[REFL[NEG[b]]]).all() and (LINE[REFL[b][NEG]] == LINE[REFL[b]]).all() for b in range(240)))


def step2142_plus(S, t):                                # run 2142's arm_b.step with conv = 'plus', copied
    L = S.shape[0]; k = t % 4; ax = k % 2; par = 0 if k < 2 else 1
    c = np.arange(par, L, 2); o = np.arange(L)
    if ax == 0:
        lo = np.ix_(c, o); hi = np.ix_((c + 1) % L, o)
    else:
        lo = np.ix_(o, c); hi = np.ix_(o, (c + 1) % L)
    S = S.copy(); S[lo] = REFL[S[hi], S[lo]]
    return S


rng = np.random.default_rng(2143)
A = make('Q2', 16)
S0 = rng.integers(0, 240, size=(16, 16)); Sa = S0.copy(); Sb = S0.ravel().copy()
same = True
for t in range(80):
    Sa = step2142_plus(Sa, t); A.tick(Sb, t); same &= bool((Sa.ravel() == Sb).all())
RES['B0'] = dict(pair_map_is_an_involution_57600_pairs=invol, W_commutes_with_pair_map=wcomm,
                 rule_is_well_defined_on_chronons_lines=linemap, arm_Q2_equals_run2142_plus_80_ticks=bool(same))
progress('basic', 'pair map', f"involution {invol}; W commutes {wcomm}; well defined on chronons {linemap}; Q2 = run 2142 'plus' {same}")

# ---- 1: reversible; each third an involution; W drops out (once per arm, middle size)
B1 = {}
for name in ALL:
    kind = make(name, 8).kind
    row = {}
    for L in SIZES[kind]:
        A = make(name, L)
        S0 = rng.integers(0, 240, size=A.N); S = S0.copy()
        okthird = True
        N = 120
        for t in range(N):
            if t < 8:
                for tg, ac, k in A.thirds(t):
                    X = S.copy(); X[tg] = REFL[X[ac], X[tg]]; X[tg] = REFL[X[ac], X[tg]]
                    okthird &= bool((X == S).all())
            A.tick(S, t)
        Sf = S.copy()
        for t in range(N - 1, -1, -1):
            A.untick(S, t)
        okW = None
        if L == SIZES[kind][0]:
            SW = S0.copy(); Wt = np.arange(240)
            for t in range(60):
                SW = WPERM[A.tick(SW, t)]; Wt = WPERM[Wt]
            S1 = S0.copy()
            for t in range(60):
                A.tick(S1, t)
            okW = bool((SW == Wt[S1]).all())
        row[str(L)] = dict(each_third_twice_is_identity=bool(okthird), forward_120_ticks_and_back_returns_start=bool((S == S0).all()),
                           moved=bool((Sf != S0).any()), with_W_at_every_pixel_equals_W_t_of_run_without=okW)
    B1[name] = row
RES['B1_reversible'] = B1
progress('basic', 'reversible, W', '; '.join(f"{n}: back {all(v['forward_120_ticks_and_back_returns_start'] for v in B1[n].values())}, thirds invol {all(v['each_third_twice_is_identity'] for v in B1[n].values())}, "
                                              f"W out {[v['with_W_at_every_pixel_equals_W_t_of_run_without'] for v in B1[n].values()][0]}" for n in ALL))
save('basic', RES)

# ---- 2: freezing: changes a pixel a tick over 2000 ticks, 3 seeds (batched), all sizes
B2 = {}
TF = 2000
for name in ALL:
    kind = make(name, 8).kind
    out = {}
    for L in SIZES[kind]:
        A = make(name, L)
        r2 = np.random.default_rng(100 * L + 7)
        S = r2.integers(0, 240, size=(3, A.N))
        ever = np.zeros((3, A.N), dtype=bool)
        ch = np.zeros((TF, 3))
        for t in range(TF):
            P = S.copy()
            A.tick(S, t)
            d = S != P
            ever |= d; ch[t] = d.mean(1)
        nthirds = len(A.dirs_of_tick(0))
        out[str(L)] = dict(changes_per_pixel_per_tick_first_100=[round(float(v), 4) for v in ch[:100].mean(0)],
                           changes_per_pixel_per_tick_last_100=[round(float(v), 4) for v in ch[-100:].mean(0)],
                           least_changes_in_any_tick=float(ch.min()),
                           share_of_pixels_that_ever_change=[float(v) for v in ever.mean(1)],
                           roots_in_use_at_end=[int(len(set(S[i].tolist()))) for i in range(3)],
                           sub_steps_a_tick=nthirds)
    B2[name] = out
    progress('basic', f'freeze {name}', '; '.join(f"L={L}: late {np.mean(out[L]['changes_per_pixel_per_tick_last_100']):.3f} changes a pixel a tick, ever {np.mean(out[L]['share_of_pixels_that_ever_change']):.2f}, roots {out[L]['roots_in_use_at_end']}" for L in out))
RES['B2_freeze'] = B2
save('basic', RES)

# ---- 3: recurrence on small lattices (8 seeds batched), as roots and as chronons
B3 = {}
CAP = 400000
for name in ['Q2', 'SQ3a', 'SQ3b', 'TRI123', 'TRI132', 'BCC3', 'BCC4c', 'BCC4p']:
    kind = make(name, 8).kind
    for L in ((2, 4) if kind != 'BCC' else (2,)):
        A = make(name, L)
        r2 = np.random.default_rng(7000 + L)
        S0 = r2.integers(0, 240, size=(8, A.N)); S = S0.copy()
        per = [None] * 8; perl = [None] * 8
        L0 = LINE[S0]
        for t in range(CAP):
            A.tick(S, t)
            if (t + 1) % A.period == 0:
                eq = (S == S0).all(1)
                for i in np.nonzero(eq)[0]:
                    if per[i] is None: per[i] = t + 1
                if any(p is None for p in perl):
                    eql = (LINE[S] == L0).all(1)
                    for i in np.nonzero(eql)[0]:
                        if perl[i] is None: perl[i] = t + 1
                if all(p is not None for p in per):
                    break
        B3[f"{name}_L{L}_sites{A.N}"] = dict(period_as_roots=per, period_as_chronons=perl)
        progress('basic', f'recurrence {name} L={L}', f"{A.N} sites: periods (roots) {per}; (chronons) {perl}")
RES['B3_recurrence'] = dict(cap_ticks=CAP, note="None = not back within the cap", periods=B3)
save('basic', RES)
