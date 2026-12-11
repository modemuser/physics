"""Run 1946: a cold start played through three ways.  AN EXPLORATION (a play-through, not a result for the map).

Exact integers and Fractions throughout; floats only for the printed digits and the plot data.
PLAY A: one chi on E8 and the stack (counted side; nothing added).
PLAY B: all 240 chi at once (counted side; added: all 240 are there from the first tick).
PLAY C: the tick carried to E10, E11, E12 by node 9's full reflection, in the RAW description (ticks, links).
(our ruling during the run: the tick may be carried to E12 through the wall's map; the mapped description and the
'dots only' variant are in play_c_map.py.)
PLAY C': C re-timed by the counted side's events and own time.
"""
import sys
sys.dont_write_bytecode = True
import os, json, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
import sympy as sp
import mpmath as mp
from physics import e8, tick, spacetime

mp.mp.dps = 40
OUT = open(os.path.join(HERE, "out.txt"), "w")
RES, PLOT = {}, {}


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    OUT.write(s + "\n")


def fl(x, d=6):
    return None if x is None else round(float(x), d)


THETA = e8.THETA
A1 = (1, 0, 0, 0, 0, 0, 0, 0)
U2 = (1, 2, 2, 3, 2, 2, 1, 1)
ORDER = tick.STANDARD_ORDER           # (4,2,3,5,1,6,7,8,0): first listed applied first
NT_A = 30000

# =====================================================================================================
say("=" * 100)
say("PLAY A: one chi ticking on E8 and the stack. Counted side only (E8, E9). Nothing added.")
say("=" * 100)
assert tick.tick_order() == 30


def play_a(root, name):
    g = tick.bits(root)                      # g_t = <W^t alpha, theta>, t = 0..29
    f = tick.day_sum(root)
    Ecl, Qcl = tick.counts(root)
    # tick by tick, 30 000 ticks: the bits repeat with the day (W^30 = 1 on E8, checked above)
    E = Q = lvl = 0
    rows, maxdev = [], {}
    first_dot = None
    exact_ticks = []
    for t in range(0, NT_A + 1):
        if t == 0:
            al, om = Fr(1), Fr(0)             # the first distinction: no tick yet, alpha = 1, omega = 0
        else:
            al, om = Fr(E, t), Fr(Q, t)
        u = om - al
        N = None if om == 0 else al / om
        ruler = (2 * om) ** 2
        if t <= 90 or t % 30 == 0:
            rows.append((t, g[t % 30], E, Q, al, om, lvl, u, N, ruler))
        if t >= 1:
            d = (t - 1) // 30 + 1
            maxdev[d] = max(maxdev.get(d, Fr(0)), abs(om - Fr(Qcl, 30)))
            if om == Fr(Qcl, 30) and t <= 60:
                exact_ticks.append(t)
        # apply tick t: the dot is g_t
        b = g[t % 30]
        if b != 0:
            Q += 1
            if first_dot is None:
                first_dot = t
        else:
            E += 1
        lvl -= b                                # paper's level: level_(t+1) = level_t - g_t
    assert tick.level_after(root, 30) == -f and tick.stack_level_after(root, 30) == -f
    say(f"\n--- {name} = {root}: class (E, Q) = ({Ecl}, {Qcl}), day sum f = {f}, bits of day one: {g}")
    say(f"    first dot at tick {first_dot}; dots of size two in a day: {sum(1 for x in g if abs(x) == 2)}")
    say("    t   bit_t   E(t)  Q(t)   alpha(t)   omega(t)   level   u = om - al   clock N = al/om   ruler (2 om)^2   own time per tick")
    for (t, b, E_, Q_, al, om, lv, u, N, ru) in rows:
        if t in (0, 1, 2, 3, 4, 5, 6, 10, 15, 20, 29, 30, 31, 45, 60, 90, 300, 3000, 30000):
            say(f"  {t:6d}  {b:3d}  {E_:6d} {Q_:6d}  {str(al):>9s}  {str(om):>9s}  {lv:7d}  {str(u):>9s}  {str(N):>9s}  {str(ru):>9s}  {str(al):>9s}")
    say(f"    running omega equals the class value Q/30 exactly at ticks (first 60): {exact_ticks}")
    say(f"    max |omega(t) - Q/30| within day 1, 2, 3, 10, 100, 1000: " + ", ".join(
        f"{str(maxdev[d])} ({float(maxdev[d]):.5f})" for d in (1, 2, 3, 10, 100, 1000)))
    say(f"    day d x max deviation in day d (d = 2, 10, 100, 1000): " + ", ".join(f"{float(d * maxdev[d]):.4f}" for d in (2, 10, 100, 1000)))
    say(f"    level after 1000 days: {rows[-1][6]} = -f x 1000 = {-f * 1000}")
    assert rows[-1][6] == -f * 1000 and rows[-1][5] == Fr(Qcl, 30)
    PLOT.setdefault("playA", {})[name] = dict(
        t=[r[0] for r in rows if r[0] <= 90], bit=[r[1] for r in rows if r[0] <= 90],
        alpha=[fl(r[4]) for r in rows if r[0] <= 90], omega=[fl(r[5]) for r in rows if r[0] <= 90],
        level=[r[6] for r in rows if r[0] <= 90], ruler=[fl(r[9]) for r in rows if r[0] <= 90],
        clock=[fl(r[8]) for r in rows if r[0] <= 90])
    RES.setdefault("playA", {})[name] = dict(root=root, E=Ecl, Q=Qcl, f=f, first_dot=first_dot, bits=g,
                                             exact_ticks_first_60=exact_ticks,
                                             maxdev={str(d): str(maxdev[d]) for d in (1, 2, 3, 10, 100, 1000)})


for root, name in ((A1, "a_1 (node 1's simple root)"), (e8.neg(A1), "-a_1"), (THETA, "theta"), (e8.neg(THETA), "-theta"),
                   (U2, "u2"), (e8.neg(U2), "-u2")):
    play_a(root, name)
say("\nPlay A in one line: one chi; its running shares go from (1, 0) to its class's shares, exact at the end of day one and of")
say("every later day; the level on the stack moves by -f a day. Nothing is created.")

# =====================================================================================================
say("\n" + "=" * 100)
say("PLAY B: all 240 chi at once. Counted side only. Added: 'all 240 roots are there from the first tick'.")
say("=" * 100)
BITS = {r: tick.bits(r) for r in e8.ROOTS}
classes = {}
for r in e8.ROOTS:
    classes.setdefault(tick.counts(r), []).append(r)
say("classes (E, Q) x count:", sorted((k, len(v)) for k, v in classes.items()))
dots_per_tick = [sum(1 for r in e8.ROOTS if BITS[r][t] != 0) for t in range(30)]
plus = [sum(1 for r in e8.ROOTS if BITS[r][t] > 0) for t in range(30)]
two = [sum(1 for r in e8.ROOTS if abs(BITS[r][t]) == 2) for t in range(30)]
say("roots with a dot on tick t, t = 0..29:", dots_per_tick)
say("  of them with a positive bit:", sorted(set(plus)), "; with a dot of size two:", sorted(set(two)))
assert set(dots_per_tick) == {114}
omw = [Fr(0)] + [Fr(sum(dots_per_tick[s % 30] for s in range(t)), 240 * t) for t in range(1, 61)]
say("world's cumulative share omega_w(t), t = 0..60:", sorted(set(str(x) for x in omw)), " (0 at t = 0; 19/40 at every t >= 1)")
assert all(x == Fr(19, 40) for x in omw[1:])
uw = Fr(19, 40) - Fr(21, 40)
say(f"through the wall, from tick 1 on: u = {uw}, clock N = {Fr(21, 19)}, ruler (2 omega)^2 = {(2 * Fr(19, 40)) ** 2} = {float((2 * Fr(19, 40)) ** 2):.4f}, "
    f"own time per tick {Fr(21, 40)}; T/T_final = 1 at every tick >= 1; at t = 0: ruler 0 (T infinite by 1/ruler), clock undefined.")
say("so: the step (1, 0) -> (21/40, 19/40) takes ONE tick; a = const afterwards; H = 0; (dH/dtau)/H^2 is undefined (0/0) in every time reading.")

# secondary readings that do move
first_dot = {r: next(t for t in range(30) if BITS[r][t] != 0) for r in e8.ROOTS}
lit = [Fr(sum(1 for r in e8.ROOTS if first_dot[r] < t), 240) for t in range(0, 31)]     # lit at least once after t ticks
say("\nsecondary reading (a): share of chi lit at least once after t ticks, t = 0..8:", [str(x) for x in lit[:9]])
say("   (at the first tick itself 114 are lit: CRY-1570's '114 at tick 0'); all 240 after", next(t for t in range(31) if lit[t] == 1), "ticks")
say("   first dot tick histogram:", sorted((t, sum(1 for r in e8.ROOTS if first_dot[r] == t)) for t in set(first_dot.values())))


def running_Q(r, t):
    g = BITS[r]
    full, rem = divmod(t, 30)
    return full * sum(1 for x in g if x) + sum(1 for x in g[:rem] if x)


mean_ruler, spread = [], []
for t in range(0, 121):
    if t == 0:
        mean_ruler.append(Fr(0)); spread.append(Fr(0)); continue
    oms = [Fr(running_Q(r, t), t) for r in e8.ROOTS]
    mean_ruler.append(sum((2 * o) ** 2 for o in oms) / 240)
    spread.append(sum((o - Fr(19, 40)) ** 2 for o in oms) / 240)
final_ruler = mean_ruler[30]
say("secondary reading (b): mean over the 240 chi of each one's own ruler (2 omega_r(t))^2:")
say("   t = 1, 2, 3, 5, 10, 15, 20, 29, 30, 31, 45, 60, 90, 120:",
    ", ".join(f"{t}: {float(mean_ruler[t]):.5f}" for t in (1, 2, 3, 5, 10, 15, 20, 29, 30, 31, 45, 60, 90, 120)))
say(f"   exact at t = 1: {mean_ruler[1]}; at t = 30: {mean_ruler[30]} = {float(mean_ruler[30]):.6f}; world's own ruler (2 x 19/40)^2 = 0.9025")
say("   variance of omega_r(t) over chi at t = 1, 5, 10, 30, 60:", ", ".join(f"{float(spread[t]):.5f}" for t in (1, 5, 10, 30, 60)))
say("   T/T_final by 1/ruler for (b), t = 1, 2, 3, 5, 10, 20, 30:", ", ".join(f"{float(final_ruler / mean_ruler[t]):.4f}" for t in (1, 2, 3, 5, 10, 20, 30)))
mono = all(mean_ruler[t + 1] <= mean_ruler[t] for t in range(1, 30))
say("   (b) falls monotonically through day one:", mono)

# the two requirements on the secondary readings (discrete, a guide only)
say("\nthe two requirements (H ~ T^2 early; decelerate then accelerate), on the readings that move (a guide, small whole numbers):")


def history(a_list, om_list, label):
    """a_list[t], om_list[t] for t = t0..; four time readings; forward differences."""
    readings = {"ticks": lambda al, om: Fr(1), "own time per tick (alpha)": lambda al, om: al,
                "event time (N = alpha/omega)": lambda al, om: al / om if om else None, "events counted (omega)": lambda al, om: om}
    for nm, fn in readings.items():
        H = []
        for i in range(len(a_list) - 1):
            a0, a1 = float(a_list[i]), float(a_list[i + 1])
            om = om_list[i]
            dt = fn(1 - om, om)
            if dt is None or dt == 0 or a0 <= 0 or a1 <= 0:
                H.append(None); continue
            H.append(math.log(a1 / a0) / float(dt))
        D = []
        for i in range(len(H) - 1):
            if H[i] is None or H[i + 1] is None or H[i] == 0:
                D.append(None); continue
            om = om_list[i]; dt = fn(1 - om, om)
            D.append((H[i + 1] - H[i]) / float(dt) / H[i] ** 2)
        ks = []
        for i in range(len(H) - 1):
            if H[i] and H[i + 1] and H[i] * H[i + 1] > 0 and a_list[i + 1] != a_list[i + 2 if i + 2 < len(a_list) else i + 1]:
                # T ~ 1/a at the left ends of the two intervals
                ks.append(math.log(H[i + 1] / H[i]) / math.log(float(a_list[i]) / float(a_list[i + 1])))
        say(f"   {label} | {nm:30s}: H = {[None if h is None else round(h, 4) for h in H]}")
        say(f"   {'':{len(label)}s} | {'':30s}  D = {[None if d is None else round(d, 3) for d in D]}   k (H ~ T^k) = {[round(k, 3) for k in ks]}")


L = lit[1:8]                     # 114/240 .. 1
history(L, L, "(a) a = lit share, omega := lit share      ")
history([(2 * x) ** 2 for x in L], L, "(a') a = (2 x lit share)^2                 ")
mr = mean_ruler[1:31]
history(mr[:12], [Fr(19, 40)] * 12, "(b) a = mean own ruler, omega = 19/40      ")
say("   needed (CRY-1570, from memory, a GUIDE): D = -2, then -3/2, then about -0.47; k = 2 early.")
RES["playB"] = dict(dots_per_tick=114, omega_w="19/40 for every t >= 1", ticks_to_half_final=1,
                    lit=[str(x) for x in lit[:9]], mean_ruler_t1=str(mean_ruler[1]), mean_ruler_t30=str(mean_ruler[30]),
                    first_dot_hist=sorted((t, sum(1 for r in e8.ROOTS if first_dot[r] == t)) for t in set(first_dot.values())))
PLOT["playB"] = dict(t=list(range(121)), omega_w=[0.0] + [0.475] * 120, lit=[fl(lit[min(t, 30)]) for t in range(121)],
                     mean_ruler=[fl(x) for x in mean_ruler])

# =====================================================================================================
say("\n" + "=" * 100)
say("PLAY C: the tick carried to E_n (W_n, n = 10, 11, 12), RAW description (ticks, links). A play-through. The mapped description: out_play_c_map.txt.")
say("=" * 100)
NT_C = 900
RINGS = tick.rings()
ROOTS_ORDERED = [r for ring in RINGS for r in ring]


def order_n(n):
    return (4, 2, 3, 5, 1, 6, 7, 8) + tuple(range(9, n + 1))


def step(x, C, order):
    """One continued tick: the reflections s_k, k in order, first listed first: x -> x - <x, a_k> a_k."""
    x = list(x)
    for k in order:
        row = C[k - 1]
        x[k - 1] -= sum(row[j] * x[j] for j in range(len(x)) if row[j])
    return x


def split(x, n):
    """E8 part (simple-root coordinates) and the complement part in the null links n_1..n_(n-8) (integers)."""
    v9 = x[8]
    e = tuple(x[i] - v9 * THETA[i] for i in range(8))
    v = list(x[8:])                         # coefficients of delta (= a_9 + theta), a_10, ..., a_n
    k = n - 8
    c = [0] * k
    c[0] = -v[0] + (v[1] if k > 1 else 0)
    for j in range(1, k):
        c[j] = (v[j + 1] if j + 1 < k else 0) - v[j]
    return e, c


def qc(c):
    S = sum(c)
    return sum(z * z for z in c) - S * S


def space_xyz(c, scale=None):
    """Space coordinates (orthonormal, perpendicular to w), as floats after dividing by 'scale' (an integer or 1)."""
    k = len(c)
    den = scale if scale else 1
    f = lambda num: float(Fr(num, den))
    if k == 4:
        return (f(c[0] + c[1] - c[2] - c[3]) / 2, f(c[0] - c[1] + c[2] - c[3]) / 2, f(c[0] - c[1] - c[2] + c[3]) / 2)
    if k == 3:
        s = math.sqrt(2 / 3)
        ang = [2 * math.pi * i / 3 for i in range(3)]
        return (s * sum(f(c[i]) * math.cos(ang[i]) for i in range(3)), s * sum(f(c[i]) * math.sin(ang[i]) for i in range(3)), 0.0)
    return (f(c[0] - c[1]) / math.sqrt(2), 0.0, 0.0)


PAGE = {}
for n in (12, 11, 10):
    k = n - 8
    C = spacetime.cartan(n)
    order = order_n(n)
    say(f"\n--- E{n}: {k} null links, complement of signature ({k - 1}, 1); order of the reflections as applied: {order}")
    # checks of the frame
    links = spacetime.null_links(n)
    G = [[int(spacetime.form(n, a, b)) for b in links] for a in links]
    assert all(G[i][j] == (0 if i == j else -1) for i in range(k) for j in range(k))
    assert spacetime.signature(n) == (k - 1, 1)
    # the matrix and its characteristic polynomial
    W = sp.zeros(n, n)
    for j in range(n):
        col = step([1 if i == j else 0 for i in range(n)], C, order)
        for i in range(n):
            W[i, j] = col[i]
    x = sp.symbols("x")
    cp = sp.factor(W.charpoly(x).as_expr())
    Wlit = sp.zeros(n, n)
    for j in range(n):
        col = step([1 if i == j else 0 for i in range(n)], C, tuple(range(1, n + 1)))
        for i in range(n):
            Wlit[i, j] = col[i]
    same = sp.expand(Wlit.charpoly(x).as_expr() - W.charpoly(x).as_expr()) == 0
    rts = sp.Poly(W.charpoly(x).as_expr(), x).nroots(n=30)
    real = sorted(float(sp.re(r)) for r in rts if abs(sp.im(r)) < 1e-20)
    rho = max(sp.re(r) for r in rts if abs(sp.im(r)) < 1e-20)
    rho_f = float(rho)
    say(f"    characteristic polynomial: {cp}")
    say(f"    the literal order s_1 ... s_{n} (1 applied first) has the same polynomial: {same}")
    say(f"    real eigenvalues: {[round(r, 10) for r in real]}; rho_{n} = {sp.N(rho, 20)}; ln rho = {math.log(rho_f):.8f}; "
        f"boost velocity (rho^2-1)/(rho^2+1) = {(rho_f ** 2 - 1) / (rho_f ** 2 + 1):.5f}")
    # first tick restricted: E8 part is W alpha
    Wm = tick.tick_matrix()
    for r in (A1, THETA, U2):
        e, c = split(step(list(r) + [0] * k, C, order), n)
        assert e == e8.act(Wm, r), (e, e8.act(Wm, r))
    say("    check: after one continued tick the E8 part of every tested lift is W alpha (the standard tick): True")
    # asymptotic direction: (1, rho, .., rho^(k-1)) in the links
    cdir = [rho_f ** j for j in range(k)]
    Sd = sum(cdir)
    speed_inf = math.sqrt((k * sum(z * z for z in cdir) - Sd * Sd) / ((k - 1) * Sd * Sd))
    say(f"    link part of the expanding null eigenvector (CRY-1206): (1, rho, .., rho^{k - 1}); its speed relative to w: {speed_inf:.6f}; "
        f"rapidity {math.atanh(speed_inf):.6f}")

    # ---- all 240 paths
    paths = {}                # root -> list over t of (c tuple)
    e8norm = {}
    lastroot = {}
    kinds_at = {}
    for r in ROOTS_ORDERED:
        xv = list(r) + [0] * k
        cs, en = [], []
        for t in range(NT_C + 1):
            e, c = split(xv, n)
            cs.append(tuple(c))
            if t <= 130 or t % 30 == 0:
                en.append((t, e8.inner(e, e) if max(abs(z) for z in e) < 10 ** 8 else None))
            xv = step(xv, C, order)
        paths[r] = cs
        e8norm[r] = en
    # exact identity: E8 norm = 2 - complement norm (checked where the E8 norm fits in machine integers)
    for r in ROOTS_ORDERED:
        for (t, en) in e8norm[r]:
            if en is not None:
                assert en == 2 - qc(paths[r][t])
    say("    check: <E8 part>^2 = 2 - <complement part>^2 on every path (wherever tested): True")

    def kind(c):
        if not any(c):
            return "zero"
        q = qc(c)
        return "time-like" if q < 0 else "null" if q == 0 else "space-like"

    say("    kinds of the 240 complement parts by tick (zero / null / time-like / space-like):")
    for t in list(range(0, 13)) + [15, 20, 30, 60, 120, 600]:
        cnt = {}
        for r in ROOTS_ORDERED:
            kk = kind(paths[r][t]); cnt[kk] = cnt.get(kk, 0) + 1
        say(f"      t = {t:3d}: " + ", ".join(f"{cnt.get(z, 0):3d}" for z in ("zero", "null", "time-like", "space-like")))
    anyspace = sum(1 for r in ROOTS_ORDERED for t in range(NT_C + 1) if qc(paths[r][t]) > 0)
    say(f"    (root, tick) pairs with a space-like complement part over {NT_C} ticks: {anyspace}")
    sl = [(t, paths[r][t]) for r in ROOTS_ORDERED for t in range(NT_C + 1) if qc(paths[r][t]) > 0]
    assert all(qc(c) == 2 for _, c in sl)
    say(f"      every one has norm exactly 2, so its E8 part is ZERO on that tick (the chi is wholly on the links); ticks: {sorted(set(t for t, _ in sl))}; "
        f"the vectors: {sorted(set(c for _, c in sl))}")
    # how long the E8 part stays a root (complement null or zero)
    last_root_tick = {r: max(t for t in range(NT_C + 1) if qc(paths[r][t]) == 0 and all(qc(paths[r][s]) == 0 for s in range(t + 1))) for r in ROOTS_ORDERED}
    fd = {r: first_dot[r] for r in ROOTS_ORDERED}
    hist = {}
    for r in ROOTS_ORDERED:
        d = last_root_tick[r] - fd[r]
        hist[d] = hist.get(d, 0) + 1
    say(f"    E8 part is still a root up to tick T_r; histogram of T_r - (tick of the root's first dot): {sorted(hist.items())}")
    say(f"    histogram of T_r itself: {sorted((v, sum(1 for r in ROOTS_ORDERED if last_root_tick[r] == v)) for v in set(last_root_tick.values()))}")

    def spc2(c):               # k x (space distance)^2 as an integer
        S = sum(c)
        return k * sum(z * z for z in c) - S * S

    def speed(c):
        S = sum(c)
        if S == 0:
            return None
        return math.sqrt(Fr(spc2(c), (k - 1) * S * S))

    # ---- one path: a_1
    for r, nm in ((A1, "a_1"), (THETA, "theta"), (U2, "u2")):
        say(f"    path of {nm} (link coordinates c_j; S = sum; time = sqrt((k-1)/k) S; |x| = space distance; q = <c,c> = 2 - <E8 part>^2):")
        prev = None
        for t in list(range(0, 13)) + [20, 30, 31, 60, 120, 300, 600]:
            c = paths[r][t]
            S = sum(c)
            sx = math.sqrt(Fr(spc2(c), k)) if spc2(c) < 10 ** 600 else float("inf")
            lx = 0.5 * (math.log(spc2(c)) - math.log(k)) if spc2(c) > 0 else None
            sv = speed(c)
            c1 = paths[r][t + 1]
            dl = None
            if spc2(c) > 0 and spc2(c1) > 0:
                dl = 0.5 * (math.log(spc2(c1)) - math.log(spc2(c)))
            cstr = str(c) if t <= 31 else "(" + ", ".join(f"{float(z):.4e}" for z in c) + ")"
            say(f"      t = {t:3d}: c = {cstr}; q = {qc(c) if t <= 31 else '%.3e' % float(qc(c))}; {kind(c):10s}; "
                f"speed = {('%.6f' % sv) if sv is not None else '-'}; rapidity = {('%.6f' % math.atanh(sv)) if sv is not None and sv < 1 else ('inf' if sv else '-')}; "
                f"ln|x| = {('%.4f' % lx) if lx is not None else '-'}; growth to next tick = {('%.6f' % dl) if dl is not None else '-'}")
        c = paths[r][600]
        say(f"      at t = 600: c_2/c_1, c_3/c_2, .. = {[float(Fr(c[j + 1], c[j])) for j in range(k - 1)]} against rho = {rho_f:.10f}")

    # ---- the cloud
    say(f"    the cloud of the 240 complement parts (space part perpendicular to w; unit: the form's length; a link's space length is sqrt({k - 1}/{k})):")
    for t in (30, 60, 120, 300, 600):
        cs = [paths[r][t] for r in ROOTS_ORDERED]
        m2 = max(spc2(c) for c in cs)
        M = math.isqrt(m2)                              # sqrt(k) x largest distance, integer part
        pts = np.array([space_xyz(c, M) for c in cs])     # in units of M (so largest distance = sqrt-ish of k factor)
        dist = np.array([math.sqrt(Fr(spc2(c), m2)) for c in cs])
        sp_ = np.array([speed(c) if speed(c) is not None else np.nan for c in cs])
        fut = sum(1 for c in cs if sum(c) > 0); past = sum(1 for c in cs if sum(c) < 0); zero = sum(1 for c in cs if sum(c) == 0)
        I = pts.T @ pts
        ev, evec = np.linalg.eigh(I)
        ax = evec[:, -1]
        log10size = 0.5 * (math.log10(m2) - math.log10(k))
        ok = ~np.isnan(sp_)
        corr = float(np.corrcoef(dist[ok], sp_[ok])[0, 1]) if np.nanstd(sp_) > 1e-14 else float("nan")
        say(f"      t = {t:3d}: size (largest |x|) = 10^{log10size:.3f}; |x|/max: min {dist.min():.4f}, quartiles {np.quantile(dist, .25):.4f} {np.quantile(dist, .5):.4f} {np.quantile(dist, .75):.4f}; "
            f"future/past/S=0: {fut}/{past}/{zero}")
        say(f"               second moments (principal, largest = 1): {[float('%.3g' % (v / ev[-1])) for v in ev[::-1]][:max(k - 1, 1)]}; main axis cosines {[round(abs(float(a)), 4) for a in ax][:max(k - 1, 1)]}")
        say(f"               speed relative to w: min {np.nanmin(sp_):.6f}, median {np.nanmedian(sp_):.6f}, max {np.nanmax(sp_):.6f}; correlation(distance, speed) = {corr:.4f}")
    # size against time; ticks to 10^61
    size2 = [max(spc2(paths[r][t]) for r in ROOTS_ORDERED) for t in range(NT_C + 1)]      # k x max |x|^2
    lnsize = [None if s == 0 else 0.5 * (math.log(s) - math.log(k)) for s in size2]
    target = k * 10 ** 122
    t61 = next((t for t in range(NT_C + 1) if size2[t] >= target), None)
    say(f"    ticks for the cloud's size to reach 10^61 (a GUIDE: the observable universe in Planck lengths, from memory): {t61} "
        f"= {t61 / 30:.2f} days; from rho alone 61 ln 10 / ln rho = {61 * math.log(10) / math.log(rho_f):.1f}; doublings of size: {61 * math.log2(10):.1f}; "
        f"ticks per doubling: {math.log(2) / math.log(rho_f):.3f}")
    Hs = [None if (lnsize[t] is None or lnsize[t + 1] is None) else lnsize[t + 1] - lnsize[t] for t in range(NT_C)]
    say("    growth of ln(size) per tick, t = 0..39: " + ", ".join("-" if h is None else f"{h:.3f}" for h in Hs[:40]))
    say("    growth per tick at t = 40, 60, 90, 120, 300, 600: " + ", ".join(f"{Hs[t]:.8f}" for t in (40, 60, 90, 120, 300, 600)) + f"; ln rho = {math.log(rho_f):.8f}")
    within = next(t for t in range(1, NT_C) if all(Hs[s] is not None and abs(Hs[s] - math.log(rho_f)) < 0.01 * math.log(rho_f) for s in range(t, min(t + 60, NT_C))))
    say(f"    growth rate within 1 per cent of ln rho from tick {within} on (checked 60 ticks ahead)")
    Dt = [None if (Hs[t] is None or Hs[t + 1] is None or Hs[t] == 0) else (Hs[t + 1] - Hs[t]) / Hs[t] ** 2 for t in range(NT_C - 1)]
    say("    D = (dH/dt)/H^2 in tick time at t = 1..12: " + ", ".join("-" if d is None else f"{d:.2f}" for d in Dt[1:13])
        + "; at t = 30, 60, 120, 300: " + ", ".join(f"{Dt[t]:.2e}" for t in (30, 60, 120, 300)))
    # c_plus spread: ln|x| at t = 600 minus 600 ln rho
    amp = sorted(0.5 * (math.log(spc2(paths[r][600])) - math.log(k)) - 600 * math.log(rho_f) for r in ROOTS_ORDERED)
    say(f"    spread of the amplitudes (|x| rho^-t at t = 600) over the 240: from {math.exp(amp[0]):.5f} to {math.exp(amp[-1]):.5f}; distinct to 9 digits: {len(set(round(a, 9) for a in amp))}")
    PLOT[f"playC_E{n}"] = dict(t=list(range(121)), ln_size=[None if z is None else round(z, 5) for z in lnsize[:121]], ln_rho=math.log(rho_f))
    RES[f"playC_E{n}"] = dict(order=order, charpoly=str(cp), rho=str(sp.N(rho, 20)), ln_rho=math.log(rho_f), speed_inf=speed_inf,
                              t61=t61, within_1pc_from=within, space_like_pairs=anyspace)
    if n == 12:
        P12, RHO12, LN12 = paths, rho_f, math.log(rho_f)
        # page data: positions as fractions of the cloud's size, plus log10 size
        cloud, logsize = [], []
        for t in range(121):
            cs = [paths[r][t] for r in ROOTS_ORDERED]
            m2 = max(spc2(c) for c in cs)
            if m2 == 0:
                cloud.append([[0, 0, 0, 0]] * 240); logsize.append(None); continue
            M = math.isqrt(m2) or 1
            Smax = max(abs(sum(c)) for c in cs) or 1
            fac = math.sqrt(m2 / 4) / M
            row = []
            for c in cs:
                xx = space_xyz(c, M)
                row.append([round(xx[0] / fac, 4), round(xx[1] / fac, 4), round(xx[2] / fac, 4), round(float(Fr(sum(c), Smax)), 4)])
            cloud.append(row)
            logsize.append(round(0.5 * (math.log10(m2) - math.log10(4)), 3))
        PAGE["cloud"], PAGE["logsize"] = cloud, logsize

# =====================================================================================================
say("\n" + "=" * 100)
say("PLAY C': both together: Play C's E12 paths re-timed by the counted side (the root's own dots under the E8 tick).")
say("=" * 100)
say("What is done and why: under W_12 the E8 part stops being a root after the first ticks (table above), and what s_9 adds on a")
say("tick, -<x, a_9>, is no longer a bit (it grows as rho^t). So the events are taken from the counted side strictly: the root's own")
say("thirty bits under the E8 tick (Play A): events n(t) = Q(t), own time tau(t) = E(t) (alpha per tick). Both are linear on whole days.")
C12 = spacetime.cartan(12)
xv = list(A1) + [0] * 4
inc = []
for t in range(61):
    y = list(xv)
    for kk in order_n(12):
        row = C12[kk - 1]
        d = sum(row[j] * y[j] for j in range(12) if row[j])
        if kk == 9:
            inc.append(-d)
        y[kk - 1] -= d
    xv = y
say("what s_9 adds on each continued tick for a_1's lift, t = 0..30:", inc[:31])
say("   E8 bits of a_1, t = 0..29:                                   ", list(BITS[A1]))
say("   minus the E8 bit one tick later, -g_(t+1) (the stack's own rule, tick.stack_level_after):", [-BITS[A1][(t + 1) % 30] for t in range(30)])
say("   the two agree for ticks 0 ..", next(t for t in range(30) if inc[t] != -BITS[A1][(t + 1) % 30]) - 1,
    "(up to the first dot; from then on the link part feeds back into what s_9 reads); zero increments in ticks 0..60:", sum(1 for z in inc if z == 0))
agree = {}
for r in ROOTS_ORDERED:
    xv, tt = list(r) + [0] * 4, 0
    while True:
        y = list(xv)
        for kk in order_n(12):
            row = C12[kk - 1]
            d = sum(row[j] * y[j] for j in range(12) if row[j])
            if kk == 9:
                i9 = -d
            y[kk - 1] -= d
        xv = y
        if i9 != -BITS[r][(tt + 1) % 30]:
            break
        tt += 1
    agree[tt] = agree.get(tt, 0) + 1
say("   over the 240: number of first ticks on which the continued tick still writes the E8 bit, histogram:", sorted(agree.items()))
say("\nrate of ln(size) per event and per unit of own time, by class of counts (ln rho_12 = %.6f per tick):" % LN12)
for (E_, Q_), rs in sorted(classes.items()):
    om, al = Fr(Q_, 30), Fr(E_, 30)
    say(f"   class ({E_:2d}, {Q_:2d}) x {len(rs):2d}: per event ln rho/omega = {LN12 / float(om):.5f}; per own time ln rho/alpha = "
        + (f"{LN12 / float(al):.5f}" if al else "infinite (no own time: alpha = 0)")
        + f"; per event-time unit (d tau = N dt) = " + (f"{LN12 / float(al / om):.5f}" if al else "infinite"))
say(f"   the world (21/40, 19/40): per event {LN12 * 40 / 19:.5f}; per own time {LN12 * 40 / 21:.5f}; per event-time unit {LN12 * 19 / 21:.5f}")
say("   ticks -> events -> own time for 10^61: 605 ticks = %.0f world events = %.0f ticks of world own time" % (605 * 19 / 40, 605 * 21 / 40))
# inside a day the re-timing is not linear: the growth per event for a_1 over the first two days
r = A1
ev_t = [t for t in range(60) if BITS[r][t % 30] != 0]
say("   a_1: ticks with a dot in the first two days:", ev_t)
gl = []
for i in range(len(ev_t) - 1):
    c0, c1 = P12[r][ev_t[i]], P12[r][ev_t[i + 1]]
    s0 = 4 * sum(z * z for z in c0) - sum(c0) ** 2
    s1 = 4 * sum(z * z for z in c1) - sum(c1) ** 2
    gl.append(None if s0 <= 0 or s1 <= 0 else round(0.5 * (math.log(s1) - math.log(s0)), 3))
say("   a_1: growth of ln|x| from one event to the next:", gl)
say("   so in event time the law is still exponential on whole days (D = 0), with a ripple inside the day set by the gaps between dots;")
say("   but the rate differs from chi to chi (omega from 1/5 to 1), so in own time the 240 no longer scale together: the two chi with a dot")
say("   on every tick have no own time at all.")

# ---- page data and files
PAGE["bits"] = ["".join(str(abs(b)) for b in BITS[r]) for r in ROOTS_ORDERED]
PAGE["ring_len"] = [len(ring) for ring in RINGS]
PAGE["lit"] = PLOT["playB"]["lit"]
PAGE["mean_ruler"] = PLOT["playB"]["mean_ruler"]
PAGE["ln_rho"] = LN12
json.dump(PAGE, open(os.path.join(HERE, "page_data.json"), "w"), separators=(",", ":"))
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
json.dump(PLOT, open(os.path.join(HERE, "plot_data.json"), "w"), separators=(",", ":"))
say("\nwritten: out.txt, results.json, plot_data.json, page_data.json")
OUT.close()
