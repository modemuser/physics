"""run2143: the carriers found on arm SQ3b (the idle direction cycles), on E8 roots.  Not predicted; added after
run_carrier.py / run_glider.py found them.  Exact integers.  Everything here is on the put-in rule with the run's
own partition (target parity = tick parity)."""
from plate import *
import itertools
RES = {}
a0 = 0
A = make('SQ3b', 64)
src = int(A.index(np.array((1, 0))))

# ---- 1: uniform plate of root a, one pixel c at (1, 0), start phase 0: all 240 roots c
S = np.full((240, A.N), a0); S2 = S.copy(); S2[np.arange(240), src] = np.arange(240)
T = 400
ns = np.zeros((T, 240), dtype=int); pos_ok = np.ones(240, dtype=bool)
for t in range(T):
    A.tick(S, t); A.tick(S2, t)
    Dm = LINE[S] != LINE[S2]
    ns[t] = Dm.sum(1)
    if (t + 1) % 4 == 0:
        k = (t + 1) // 4
        want = int(A.index(np.array((1 + 2 * k, 2 * k))))
        pos_ok &= (ns[t] == 1) & Dm[:, want]
by = {}
for c in range(240):
    by.setdefault(int(PR[a0, c]), []).append((tuple(sorted(set(ns[:, c].tolist()))), bool(pos_ok[c])))
RES['uniform_plate_one_pixel_at_(1,0)'] = {f"<a,c>={p}": dict(roots=len(v), differing_chronons_values_over_400_ticks=sorted(set(x[0] for x in v)),
                                                              one_pixel_at_1_plus_2k_and_2k_after_4k_ticks_k_to_100=all(x[1] for x in v)) for p, v in sorted(by.items())}
c = int(np.nonzero(PR[a0] == -1)[0][0])
RES['count_by_tick_first_12'] = [int(v) for v in ns[:12, c]]
progress('SQ3b carrier', 'roots', '; '.join(f"{k}: {v['roots']} roots, differing chronons take values {v['differing_chronons_values_over_400_ticks']}, one pixel at (1+2k, 2k) every 4 ticks: {v['one_pixel_at_1_plus_2k_and_2k_after_4k_ticks_k_to_100']}" for k, v in RES['uniform_plate_one_pixel_at_(1,0)'].items()))

# ---- 2: the same pixel on a random plate, and on a plate uniform but for a sprinkle of other roots
r2 = np.random.default_rng(1)
S = r2.integers(0, 240, size=(16, A.N)); S2 = S.copy(); S2[:, src] = (S[:, src] + 1 + r2.integers(0, 238, size=16)) % 240
rnd = []
for t in range(24):
    A.tick(S, t); A.tick(S2, t); rnd.append(float((S != S2).sum(1).mean()))
dil = {}
for share in (0.001, 0.01, 0.05):
    S = np.full((16, A.N), a0); m = r2.random((16, A.N)) < share; S[m] = r2.integers(0, 240, size=int(m.sum()))
    S2 = S.copy(); S2[:, src] = c
    life = []
    for t in range(200):
        A.tick(S, t); A.tick(S2, t)
        life.append((LINE[S] != LINE[S2]).sum(1))
    life = np.array(life)
    dil[str(share)] = dict(plates=16, still_at_most_4_differing_at_tick_40=int((life[39] <= 4).sum()), at_tick_100=int((life[99] <= 4).sum()), at_tick_200=int((life[199] <= 4).sum()),
                           mean_differing_at_tick_200=float(life[199].mean()))
RES['on_a_random_plate_differing_by_tick'] = [round(v, 1) for v in rnd]
RES['on_a_uniform_plate_with_a_share_of_random_pixels'] = dil
progress('SQ3b carrier', 'disorder', f"random plate: differing {rnd[3]:.0f}, {rnd[11]:.0f}, {rnd[23]:.0f} at ticks 4, 12, 24 (a wake); sprinkle: {dil}")

# ---- 3: two carriers meet.  Reduced patterns at phase 0 for the four directions (from the exhaustive search, moved back to phase 0)
def untick3(A, X, t):
    for tg, ac, k in reversed(A.thirds(t)):
        X[..., tg] = (-(X[..., tg] + X[..., ac])) % 3
    return X


pats = {'(+,+)': (0, [((1, 0), 1)]),
        '(-,+)': (1, [((1, 0), 2), ((2, 0), 2), ((3, 0), 1)]),            # phase 1: patch order (x1, x2) = (1,0), (2,0), (3,0)
        '(+,-)': (3, [((1, 0), 2), ((1, 1), 1), ((1, 2), 1)]),
        '(-,-)': (2, [((1, 0), 1), ((1, 1), 1), ((1, 2), 2), ((2, 0), 2), ((2, 1), 2), ((2, 2), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 1)])}
B = make('SQ3b', 96)
P0 = {}
dirs = {'(+,+)': (2, 2), '(-,+)': (-2, 2), '(+,-)': (2, -2), '(-,-)': (-2, -2)}
info = {}
for lab, (ph, cells) in pats.items():
    X = np.zeros(B.N, dtype=np.int8)
    for (xy, v) in cells:
        X[B.index(np.array(xy) + 48)] = v
    for t in range(ph - 1, -1, -1):                      # back to phase 0
        untick3(B, X, t)
    Y = X.copy()
    for t in range(8):
        B.tick3(Y, t)
    sh = np.zeros_like(X); sh[B.index(B.coords + 2 * np.array(dirs[lab]))] = X
    w = np.nonzero(X)[0]
    P0[lab] = [(tuple(int(v) for v in B.coords[i] - 48), int(X[i])) for i in w]
    cnt = []
    Y2 = X.copy()
    for t in range(4):
        B.tick3(Y2, t); cnt.append(int((Y2 != 0).sum()))
    info[lab] = dict(pixels_at_phase_0=len(w), moves_by_twice_the_shift_in_8_ticks=bool((sh == Y).all()), pixels_through_one_period=cnt, cells=P0[lab])
RES['the_four_directions_at_phase_0'] = info
progress('SQ3b carrier', 'four directions', '; '.join(f"{k}: {v['pixels_at_phase_0']} pixels at phase 0, through a period {v['pixels_through_one_period']}, exact {v['moves_by_twice_the_shift_in_8_ticks']}" for k, v in info.items()))


def lay(S, cells, origin, a, cc):
    """put a reduced pattern on a root plate: value 1 -> root cc, value 2 -> root a + cc (if <a,cc> = -1) or a - cc."""
    third = INDEX[tuple(int(v) for v in (R[a] + R[cc] if PR[a, cc] == -1 else R[a] - R[cc]))]
    for (xy, v) in cells:
        S[B.index(np.array(xy) + np.array(origin))] = cc if v == 1 else third


c1 = c
partners = {}
for p in (2, 1, 0, -1):
    cand = [int(v) for v in np.nonzero((PR[a0] == -1) & (PR[c1] == p))[0]]
    if cand: partners[p] = cand[0]
COL = {}
TC = 100
B = make('SQ3b', 128); H = 64
near = (np.abs(B.coords - H).max(1) <= 12)
OFFS = list(range(-3, 4))
for lab2 in ('(-,-)', '(-,+)', '(+,-)', '(+,+)'):
    for p, c2 in partners.items():
        S = np.full((len(OFFS), 4, B.N), a0)             # per offset: background, first alone, second alone, both
        for io, off in enumerate(OFFS):
            o1 = np.array((H - 10, H - 10))
            d2 = np.array(dirs[lab2]) // 2
            perp = np.array((1, -1)) if lab2 in ('(-,-)', '(+,+)') else np.array((1, 1))
            o2 = np.array((H, H)) - 10 * d2 + 2 * off * perp + (np.array((0, 0)) if lab2 != '(+,+)' else np.array((6, 6)))
            lay(S[io, 1], P0['(+,+)'], o1, a0, c1); lay(S[io, 3], P0['(+,+)'], o1, a0, c1)
            lay(S[io, 2], P0[lab2], o2, a0, c2); lay(S[io, 3], P0[lab2], o2, a0, c2)
        snap = {}
        for t in range(TC):
            B.tick(S, t)
            if t + 1 in (60, TC): snap[t + 1] = LINE[S].copy()
        rows = []
        for io, off in enumerate(OFFS):
            Ln = snap[TC][io]
            d1 = Ln[1] != Ln[0]; d2m = Ln[2] != Ln[0]; d12 = Ln[3] != Ln[0]
            expect = np.where(d1, Ln[1], np.where(d2m, Ln[2], Ln[0]))
            touched = bool((Ln[3] != expect).any())
            row = dict(offset=off, touched=touched)
            if touched:
                far_same = bool((Ln[3][~near] == expect[~near]).all())
                far_places = bool(((Ln[3] != Ln[0])[~near] == (expect != Ln[0])[~near]).all())
                rem = d12 & near
                L60 = snap[60][io]
                rem60 = (L60[3] != L60[0]) & near
                row.update(carriers_go_on_unchanged=far_same, carriers_go_on_at_the_same_places=far_places,
                           mark_left_pixels=int(rem.sum()), mark_is_still_between_ticks_60_and_100=bool((rem == rem60).all() and (Ln[3][rem] == L60[3][rem]).all()),
                           chronons_in_the_mark=int(len(set(Ln[3][rem].tolist()))), differing_at_end=int(d12.sum()), both_alone=int(d1.sum() + d2m.sum()))
            rows.append(row)
        hit = [r for r in rows if r['touched']]
        COL[f"(+,+) meets {lab2}, <c1,c2>={p}"] = dict(offsets_that_pass_exactly_as_alone=[r['offset'] for r in rows if not r['touched']], offsets_that_touch=hit)
RES['two_carriers_meet'] = dict(ticks=TC, roots="background a; first carrier root c1 (<a,c1> = -1); second c2 with <a,c2> = -1 and <c1,c2> as said (2: c2 = c1; -1: c2 = -a - c1, the same A2; 1, 0: a, c1, c2 span an A3)",
                                offsets="the second carrier's track moved by 2 x offset pixels across; seven offsets -3..3", table=COL)
for k, v in COL.items():
    progress('SQ3b carrier', f'meet {k}', f"exactly as alone at offsets {v['offsets_that_pass_exactly_as_alone']}; touch: " + ('; '.join(f"offset {r['offset']}: carriers go on unchanged {r['carriers_go_on_unchanged']} (same places {r['carriers_go_on_at_the_same_places']}), mark left {r['mark_left_pixels']} pixels, still {r['mark_is_still_between_ticks_60_and_100']}" for r in v['offsets_that_touch']) or 'none'))
save('sq3b_carrier', RES)
