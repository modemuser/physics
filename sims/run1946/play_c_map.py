"""Run 1946, the main play: the tick carried to E12 THROUGH THE WALL'S MAP.  A play-through, an exploration.
(S) dots only hop (the pixel never acts back on the tower);  (F) node 9's full reflection (the pixel acts back: W_12).
Both read raw (ticks, links) and through the map (events / own time, ruled lengths, light's speed N/psi^2).  Exact integers."""
import sys
sys.dont_write_bytecode = True
import os, json, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick

OUT = open(os.path.join(HERE, "out_play_c_map.txt"), "w")


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n")


THETA = e8.THETA
CE8 = [[int(v) for v in row] for row in e8.CARTAN]
THROW = [sum(THETA[i] * CE8[i][j] for i in range(8)) for j in range(8)]       # <., theta>
Lmat = [[int(v) for v in row] for row in e8.word((4, 2, 3, 5, 1, 6, 7, 8))]   # the loop up through the eight nodes
RHO = 1.2612309611371388
LNR = math.log(RHO)
NT = 700
RINGS = tick.rings()
ROOTS = [r for ring in RINGS for r in ring]
BITS = {r: tick.bits(r) for r in ROOTS}
CLS = {r: tick.counts(r) for r in ROOTS}
Wm = tick.tick_matrix()


def loop(a):
    return tuple(sum(Lmat[i][j] * a[j] for j in range(8)) for i in range(8))


def pth(a):
    return sum(THROW[j] * a[j] for j in range(8))


def run(r, full):
    """Returns per tick: link content c(t), the hop p(t), and (for S) the dot read at the wall."""
    a, c = r, (0, 0, 0, 0)
    cs, hops = [c], []
    for t in range(NT):
        a1 = loop(a)
        g = pth(a1)
        m = (c[1] + c[2] + c[3]) if full else 0
        p = m - g
        a = tuple(a1[i] + p * THETA[i] for i in range(8))
        c = (c[1], c[2], c[3], c[0] + p)
        cs.append(c); hops.append(p)
    return cs, hops


def spc2(c):                       # 4 x (space distance)^2
    S = sum(c)
    return 4 * sum(z * z for z in c) - S * S


def xyz2(c):                       # 2 x space coordinates (integers)
    return (c[0] + c[1] - c[2] - c[3], c[0] - c[1] + c[2] - c[3], c[0] - c[1] - c[2] + c[3])


def Qrun(r, t):
    g = BITS[r]
    full, rem = divmod(t, 30)
    return full * sum(1 for x in g if x) + sum(1 for x in g[:rem] if x)


say("=" * 100)
say("THE MAIN PLAY: the tick carried to E12 through the wall's map (a play-through, an exploration).")
say("counted side: the tower's loop and its dots (whole numbers). at the wall: a dot is a hop along link 1, an empty tick is rest; the counts so far")
say("give alpha, omega, and the map gives u, N = alpha/omega, own time alpha a tick, the ruler (2 omega)^2. on the screen: positions in links;")
say("observer's time in events; lengths by the ruler; light's speed N/psi^2 links a tick.")
say("=" * 100)

PS, PF = {}, {}
for r in ROOTS:
    PS[r] = run(r, False)
    PF[r] = run(r, True)
# checks: (S) keeps the tower on the roots with its own dots; hop = -g_(t+1)
ok = all(PS[r][1][t] == BITS[r][(t + 1) % 30] for r in ROOTS for t in range(120))
say(f"\n(S) check: the hop on tick t is the tower's own dot g_(t+1) = -<loop a, theta> (what s_0 reads; the stack's rule with the link n_1 = -delta), for all 240 x 120 ticks: {ok}")
say("    so in (S) a tick with a dot is a hop of one step (two for a dot of size two) along link 1 and an empty tick is rest; hops per day = Q.")
# without the turn the position is the level on link 1
okl = all(sum(PS[r][0][t]) == -tick.stack_level_after(r, t) for r in ROOTS[::9] for t in range(0, 91, 7))
say(f"    the sum of the four link contents is minus the level on the stack at every tick (n_1 = -delta) (without the turn all of it would sit on link 1): {okl}")

say("\n--- (S) dots only: raw description (ticks, links)")
drift = {}
for r in ROOTS:
    c0, c1, c2 = PS[r][0][60], PS[r][0][120], PS[r][0][180]
    d1 = tuple(u - v for u, v in zip(c1, c0)); d2 = tuple(u - v for u, v in zip(c2, c1))
    assert d1 == d2
    drift[r] = d1
say("    the displacement over 60 ticks is the same every 60 ticks for every chi (checked 60..120 against 120..180): True: uniform motion, no expansion")
g = lambda r, par: sum(BITS[r][t] for t in range(30) if t % 2 == par)
shape = all(drift[r][0] == drift[r][2] and drift[r][1] == drift[r][3] for r in ROOTS)
say(f"    its link content has the shape (A, B, A, B): {shape}; A + B = f (the day sum): {all(drift[r][0] + drift[r][1] == tick.day_sum(r) for r in ROOTS)}; "
    f"{{A, B}} = the sums of the day's bits on even and on odd ticks: {all(sorted(drift[r][:2]) == sorted((g(r, 0), g(r, 1))) for r in ROOTS)}")
kinds, sp = {}, []
axes = set()
for r in ROOTS:
    d = drift[r]
    q = sum(z * z for z in d) - sum(d) ** 2
    k = "at rest (no drift)" if not any(d) else "time-like" if q < 0 else "null" if q == 0 else "space-like"
    kinds[k] = kinds.get(k, 0) + 1
    x = xyz2(d)
    axes.add(tuple(1 if v else 0 for v in x))
    if sum(d):
        sp.append((math.sqrt(Fr(spc2(d), 3 * sum(d) ** 2)), d))
say(f"    kinds of the 240 drifts: {kinds}")
say(f"    which space axes the drift uses (pattern of non-zero coordinates): {sorted(axes)}: one axis only")
table = {}
for r in ROOTS:
    d = drift[r]
    key = (CLS[r], tick.day_sum(r), abs(d[0] - d[1]))
    table[key] = table.get(key, 0) + 1
say("    class (E, Q) | day sum f | |A - B| | chi | time advanced per 60 ticks (sqrt3 x (A + B)) | space per 60 ticks |A - B| | speed relative to w | light's N/psi^2 (links a tick) | chi's space links a tick")
for (cl, f, dab), n in sorted(table.items()):
    al, om = Fr(cl[0], 30), Fr(cl[1], 30)
    light = (al / om) / (2 * om) ** 2
    v = "-" if f == 0 else f"{dab / (math.sqrt(3) * abs(f)):.4f}"
    say(f"      {str(cl):9s} | {f:3d} | {dab:2d} | {n:3d} | {math.sqrt(3) * f:8.3f} | {dab:2d} | {v:>7s} | {float(light):8.4f} | {dab / 60:.4f}")
sps = sorted(s for s, _ in sp)
say(f"    speeds relative to w over the {len(sps)} chi that advance in time: min {sps[0]:.4f}, median {sps[len(sps) // 2]:.4f}, max {sps[-1]:.4f}; faster than 1: {sum(1 for s in sps if s > 1)}; exactly 1: {sum(1 for s, d in sp if spc2(d) == 3 * sum(d) ** 2)}")
over = sum(1 for r in ROOTS if CLS[r][0] and Fr(abs(drift[r][0] - drift[r][1]), 60) > (Fr(CLS[r][0], CLS[r][1])) / (Fr(CLS[r][1], 15)) ** 2)
say(f"    chi whose space links a tick exceed light's N/psi^2 of their own class (alpha > 0): {over} of {sum(1 for r in ROOTS if CLS[r][0])}; the two with alpha = 0 have light's speed 0")
say("    the cloud of 240 in (S) at t = 30, 60, 120, 600: largest |x| (form's unit), future / past / no time:")
for t in (30, 60, 120, 600):
    cs = [PS[r][0][t] for r in ROOTS]
    m2 = max(spc2(c) for c in cs)
    pts = np.array([[v / 2 for v in xyz2(c)] for c in cs], dtype=float)
    ev = np.linalg.eigvalsh(pts.T @ pts)
    say(f"      t = {t:3d}: size {math.sqrt(m2) / 2:.3f}; {sum(1 for c in cs if sum(c) > 0)} / {sum(1 for c in cs if sum(c) < 0)} / {sum(1 for c in cs if sum(c) == 0)}; "
        f"second moments (largest = 1): {[float('%.3g' % (v / ev[-1])) for v in ev[::-1]]}; distinct positions: {len(set(cs))}")
say("    so (S): each chi is a free body at constant velocity along one space axis; the cloud spreads linearly along that axis; no expansion, no growth law.")

say("\n--- (S) through the map (events, own time, ruled lengths)")
say("    per chi: events per 60 ticks = 2 Q; own time per 60 ticks = 2 E; ruled space per 60 ticks = (2 omega)^2 |A - B|")
say("    class (E, Q) | |A - B| | chi | ruled space per event | ruled space per own time | light: ruled per own time = 1/omega | ratio chi/light")
for (cl, f, dab), n in sorted(table.items()):
    al, om = Fr(cl[0], 30), Fr(cl[1], 30)
    ru = (2 * om) ** 2
    per_ev = ru * dab / (2 * cl[1])
    per_own = (ru * dab / (2 * cl[0])) if cl[0] else None
    ratio = (per_own * om) if per_own is not None else None
    say(f"      {str(cl):9s} | {dab:2d} | {n:3d} | {float(per_ev):.4f} | {('%.4f' % float(per_own)) if per_own is not None else 'no own time'} | {float(1 / om):.4f} | {('%.4f' % float(ratio)) if ratio is not None else '-'}")
say("    (the ratio chi/light is the same number in the raw and the mapped description: (|A - B|/60)/(N/psi^2).)")

# ---------------------------------------------------------------------------------------------------
say("\n--- (F) node 9's full reflection (the pixel acts back on the tower: W_12): raw description (ticks, links): Play C's table stands:")
say("    one line, 120 forward and 120 backward in time, speed 0.148356 relative to w, ln(size) + 0.232088 a tick, 10^61 after 613 ticks.")
say("--- (F) through the map")
say("    time: each chi's own events n = Q(t) and own time E(t); one clock for the cloud: the world's events 19 t/40 and own time 21 t/40;")
say("    length: each chi's ruled distance (2 omega_r(t))^2 |x_r(t)| with its own running share omega_r(t).")


def ruled2(r, t, P):               # (ruled |x|)^2 as a Fraction
    if t == 0:
        return Fr(0)
    om = Fr(Qrun(r, t), t)
    return (2 * om) ** 4 * Fr(spc2(P[r][0][t]), 4)


sizeR, sizeM = [], []
for t in range(NT + 1):
    sizeR.append(max(Fr(spc2(PF[r][0][t]), 4) for r in ROOTS))
    sizeM.append(max(ruled2(r, t, PF) for r in ROOTS))
ln = lambda fr: None if fr == 0 else 0.5 * (math.log(fr.numerator) - math.log(fr.denominator))
lr, lm = [ln(x) for x in sizeR], [ln(x) for x in sizeM]
say("    ln(size) raw    at t = 1, 2, 4, 8, 15, 30, 60, 120: " + ", ".join(f"{lr[t]:.3f}" for t in (1, 2, 4, 8, 15, 30, 60, 120)))
say("    ln(size) mapped at t = 1, 2, 4, 8, 15, 30, 60, 120: " + ", ".join(f"{lm[t]:.3f}" for t in (1, 2, 4, 8, 15, 30, 60, 120)))
say(f"    mapped minus raw at t = 30, 60, 600: {lm[30] - lr[30]:.4f}, {lm[60] - lr[60]:.4f}, {lm[600] - lr[600]:.4f} (a constant: the ruler of the largest chi's class)")
big = max(ROOTS, key=lambda r: ruled2(r, 600, PF)); bigr = max(ROOTS, key=lambda r: spc2(PF[r][0][600]))
say(f"    the largest chi: raw: class {CLS[bigr]}; mapped: class {CLS[big]}")
H = [(lm[t + 30] - lm[t]) / 30 for t in (30, 60, 120, 300, 600)]
say("    growth of mapped ln(size) per tick (30-tick mean) at t = 30, 60, 120, 300, 600: " + ", ".join(f"{h:.6f}" for h in H) + f"; ln rho = {LNR:.6f}")
say(f"    per world event: {LNR * 40 / 19:.5f}; per tick of world own time: {LNR * 40 / 21:.5f}; (dH/dtau)/H^2 -> 0 in every one of these times (they are linear in t)")
t61 = next(t for t in range(NT + 1) if sizeM[t] >= 10 ** 122)
say(f"    mapped size reaches 10^61 at tick {t61} = {t61 * 19 / 40:.0f} world events = {t61 * 21 / 40:.0f} ticks of world own time (raw: 613 ticks)")
say("    first day, mapped: ln(size) per world event is not steady: differences per tick t = 1..20: " + ", ".join(f"{lm[t + 1] - lm[t]:.2f}" for t in range(1, 21)))
say("    the Hubble-like relation: recession (d ruled length / d time) over ruled length, at t = 300 (30-tick mean), by class:")
for cl in sorted(set(CLS.values())):
    rs = [r for r in ROOTS if CLS[r] == cl]
    rates = [(ln(ruled2(r, 330, PF)) - ln(ruled2(r, 300, PF))) / 30 for r in rs]
    om, al = Fr(cl[1], 30), Fr(cl[0], 30)
    say(f"      class {str(cl):9s} x {len(rs):2d}: per tick {min(rates):.6f}..{max(rates):.6f}; per own event {LNR / float(om):.5f}; per own time "
        + (f"{LNR / float(al):.5f}" if al else "infinite") + f"; ruler (2 omega)^2 = {float((2 * om) ** 2):.4f}; light's N/psi^2 = {float((al / om) / (2 * om) ** 2):.4f} links a tick")
say("    with one clock for all (the world's events) the relation is one line: recession = 0.4886 x distance per event, exactly in the limit;")
say("    with each chi's own events there are seven rates (0.232 to 1.160 per event). Either way it is the linear map's own rate, on one line in space.")
# speeds against light
say("    against light's speed N/psi^2 (links a tick, class values): the tick from which a chi's space links a tick (|x(t+1)| - |x(t)|) stay above it:")
cross = {}
for r in ROOTS:
    cl = CLS[r]
    if cl[0] == 0:
        continue
    light = Fr(cl[0], cl[1]) / Fr(cl[1], 15) ** 2
    tt = None
    for t in range(200, -1, -1):
        d = math.sqrt(spc2(PF[r][0][t + 1])) / 2 - math.sqrt(spc2(PF[r][0][t])) / 2
        if d <= float(light):
            tt = t + 1; break
    cross.setdefault(cl, []).append(tt if tt is not None else 0)
for cl in sorted(cross):
    v = sorted(cross[cl])
    say(f"      class {str(cl):9s}: from tick {v[0]} .. {v[-1]} (median {v[len(v) // 2]})")
say(f"    'Hubble radius' of the world: (N/psi^2)/ln rho = {float(Fr(21, 19) / Fr(361, 400)) / LNR:.3f} links raw = {float(Fr(21, 19)) / LNR:.3f} ruled; every chi is beyond it within about two days.")
say("    in the invariant sense nothing outruns light: every link part is time-like, speed 0.148356 relative to w; the coordinate recession beyond light's")
say("    N/psi^2 is of the same kind as recession beyond the Hubble radius, but here it is the chi that move, not a ruler that grows (the ruler is constant after day one).")

# ---- page clouds (integers 0..999)
def cloud(P, mapped):
    rows, logs = [], []
    for t in range(121):
        if mapped:
            sc = [(2 * Fr(Qrun(r, t), t)) ** 2 if t else Fr(0) for r in ROOTS]
        else:
            sc = [Fr(1)] * 240
        pts = [[sc[i] * v / 2 for v in xyz2(P[r][0][t])] for i, r in enumerate(ROOTS)]
        m2 = max(sum(v * v for v in p) for p in pts)
        if m2 == 0:
            rows.append([[0, 0, 0, 0]] * 240); logs.append(None); continue
        M = Fr(math.isqrt(int(m2 * 10 ** 6)) + 1, 1000)
        row = []
        for i, r in enumerate(ROOTS):
            S = sum(P[r][0][t])
            row.append([int(round(float(v / M) * 999)) for v in pts[i]] + [1 if S > 0 else -1 if S < 0 else 0])
        rows.append(row); logs.append(round(float(mp_log10(M)), 3))
    return rows, logs


def mp_log10(fr):
    return (math.log(fr.numerator) - math.log(fr.denominator)) / math.log(10)


PAGE = {}
for nm, P, mp_ in (("F_map", PF, True), ("F_raw", PF, False), ("S_map", PS, True)):
    rows, logs = cloud(P, mp_)
    PAGE[nm] = dict(cloud=rows, logsize=logs)
json.dump(PAGE, open(os.path.join(HERE, "page_clouds.json"), "w"), separators=(",", ":"))
say("\nwritten: out_play_c_map.txt, page_clouds.json")
OUT.close()
