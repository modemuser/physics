"""Run 1946, PLAY D: a tower at every pixel.  E12's lattice as pairs (a, x): a in E8, x in the complement M (3 + 1).
Exact integers.  The tick is carried to E12 by node 9's reflection (the hop at the wall) and the turn of the links: a play-through."""
import sys
sys.dont_write_bytecode = True
import os, json, math, itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick, spacetime

OUT = open(os.path.join(HERE, "out_play_d.txt"), "w")


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n")


N = 12
C = spacetime.cartan(N)
THETA = e8.THETA
ORDER = (4, 2, 3, 5, 1, 6, 7, 8, 9, 10, 11, 12)
CE8 = [[int(v) for v in row] for row in e8.CARTAN]


def ip8(a, b):
    return sum(a[i] * CE8[i][j] * b[j] for i in range(8) for j in range(8) if CE8[i][j])


def ipM(c, d):                      # in the links: <n_i, n_j> = -1 (i != j), 0 (i = j)
    return sum(ci * di for ci, di in zip(c, d)) - sum(c) * sum(d)


def to_e12(a, c):
    """(a, x = sum c_j n_j) -> E12 simple-root coordinates.  n_1 = -delta, n_j = n_(j-1) - a_(8+j)."""
    # x = v9 delta + v10 a_10 + v11 a_11 + v12 a_12 with c1 = -v9 + v10, c2 = v11 - v10, c3 = v12 - v11, c4 = -v12
    v12 = -c[3]; v11 = v12 - c[2]; v10 = v11 - c[1]; v9 = v10 - c[0]
    return [a[i] + v9 * THETA[i] for i in range(8)] + [v9, v10, v11, v12]


def from_e12(x):
    v9 = x[8]
    a = tuple(x[i] - v9 * THETA[i] for i in range(8))
    return a, (-x[8] + x[9], x[10] - x[9], x[11] - x[10], -x[11])


def step(x):
    x = list(x)
    for k in ORDER:
        row = C[k - 1]
        x[k - 1] -= sum(row[j] * x[j] for j in range(N) if row[j])
    return x


def W(a, c, t=1):
    x = to_e12(a, c)
    for _ in range(t):
        x = step(x)
    return from_e12(x)


say("=" * 100)
say("PLAY D: a tower at every pixel: z = (a, x), a in E8's lattice, x in M = the lattice of the four null links (3 + 1).")
say("Sides: a is the counted side's object (a state of E8); x is a point of the complement (the screen's side). Node 9's reflection is the hop at the wall; a play-through.")
say("=" * 100)

# (1) E12 = E8 + M
B = [[int(i == j) for j in range(N)] for i in range(N)]
B[8] = list(THETA) + [1, 0, 0, 0]                       # row 9: delta = theta + a_9
G = [[sum(B[i][k] * C[k][l] * B[j][l] for k in range(N) for l in range(N)) for j in range(N)] for i in range(N)]
assert all(G[i][j] == CE8[i][j] for i in range(8) for j in range(8))
assert all(G[i][j] == 0 and G[j][i] == 0 for i in range(8) for j in range(8, N))
GM = [row[8:] for row in G[8:]]
assert GM == spacetime.complement_gram(12)
say("(1) change of basis a_9 -> delta = a_9 + theta (determinant 1): Gram = Cartan(E8) (+) Gram(M), off-diagonal block zero: True")
say(f"    Gram(M) in (delta, a_10, a_11, a_12) = {GM}; det M = {spacetime.det(GM)}; det E8 = {spacetime.det(CE8)}; det E12 = {spacetime.det(C)}")
L = spacetime.null_links(12)
assert all(from_e12(list(L[j]))[0] == (0,) * 8 and from_e12(list(L[j]))[1] == tuple(int(i == j) for i in range(4)) for j in range(4))
say("    the four null links are a basis of M over the integers (n_1 = -delta, a_10 = n_1 - n_2, a_11 = n_2 - n_3, a_12 = n_3 - n_4): True")
say("    round trip (a, c) -> E12 coordinates -> (a, c) on all 240 roots x 3 pixels: ",
    all(from_e12(to_e12(r, c)) == (r, c) for r in e8.ROOTS for c in ((0, 0, 0, 0), (1, 0, 0, 0), (2, -1, 3, 5))))

# (2) root states over a pixel
def e8_shell_counts(mmax):
    """Number of E8 vectors of norm 2m, m = 0..mmax, counted in the model D8+ (doubled coordinates y = 2x:
    all even or all odd, sum y = 0 mod 4, sum y^2 = 8m): exact dynamic count."""
    out = [0] * (mmax + 1)
    for par in (0, 1):
        vals = [y for y in range(-3 * mmax - 3, 3 * mmax + 4) if y % 2 == par and y * y <= 8 * mmax]
        dp = {(0, 0): 1}
        for _ in range(8):
            nd = {}
            for (sq, sm), cnt in dp.items():
                for y in vals:
                    s2 = sq + y * y
                    if s2 <= 8 * mmax:
                        key = (s2, (sm + y) % 4)
                        nd[key] = nd.get(key, 0) + cnt
            dp = nd
        for m in range(mmax + 1):
            out[m] += dp.get((8 * m, 0), 0)
    return out


shell = e8_shell_counts(8)
sig3 = lambda m: sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
assert shell[0] == 1 and all(shell[m] == 240 * sig3(m) for m in range(1, 9))
assert shell[1] == len(e8.ROOTS)
say(f"\n(2) E8 vectors of norm 0, 2, 4, .., 16 (counted exactly, model D8+): {shell} = 1, then 240 sigma_3(m): True")
say("    a pair (a, x) is a root of E12 when <a, a> + <x, x> = 2. Pixels x = sum c_j n_j with every |c_j| <= 2 (625 pixels):")
tab = {}
for c in itertools.product(range(-2, 3), repeat=4):
    q = ipM(c, c)
    assert q % 2 == 0
    tab.setdefault(q, [0])[0] += 1
rows = []
say("    interval q = <x, x> | kind       | pixels in the box | root states above each | E8 part's norm")
for q in sorted(tab, reverse=True):
    m = (2 - q) // 2
    above = 0 if m < 0 else (shell[m] if m <= 8 else 240 * sig3(m))
    kind = "space-like" if q > 0 else "null" if q == 0 else "time-like"
    if q >= -16 or q in (min(tab),):
        say(f"      {q:5d}             | {kind:10s} | {tab[q][0]:5d}             | {above:8d}               | {2 - q if m >= 0 else '-'}")
    rows.append((q, kind, tab[q][0], above))
tot = sum(n * ab for (_, _, n, ab) in rows)
say(f"    (the pixel at the origin, c = 0, counts among the null ones: 240 states, the E8 roots themselves); root states over the whole box: {tot}")
say("    so: a space-like pixel carries no root state unless its interval is exactly 2 (then one: the tower is empty, the 12 roots of the")
say("    links' own A3 among them); a null pixel carries the 240 E8 roots; a time-like pixel at interval -2k carries E8's shell of norm 2 + 2k.")

# (3) the hop
say("\n(3) node 9's reflection on a pair: s_9 (a, x) = (a + p theta, x - p delta) = (a + p theta, x + p n_1), p = <x, delta> - <a, theta>")
ok0 = okm = True
for r in e8.ROOTS:
    g = ip8(r, THETA)
    for c in ((0, 0, 0, 0), (5, 0, 0, 0), (0, 1, 0, 0), (0, 0, -2, 1), (3, 1, 1, -4), (1, 2, 3, 4)):
        x = to_e12(r, c)
        row = C[8]
        x[8] -= sum(row[j] * x[j] for j in range(N) if row[j])
        a2, c2 = from_e12(x)
        m = c[1] + c[2] + c[3]                      # <x, delta> = -<x, n_1>
        assert ipM(c, (-1, 0, 0, 0)) == m
        p = m - g
        pred = (tuple(r[i] + p * THETA[i] for i in range(8)), (c[0] + p, c[1], c[2], c[3]))
        if (a2, c2) != pred:
            okm = False
        if m == 0:
            sth = e8.act(e8.S[0], r)
            if a2 != sth or c2 != (c[0] - g, c[1], c[2], c[3]):
                ok0 = False
say(f"    on all 240 roots x 6 pixels: the formula holds: {okm}; where <x, delta> = 0 (c_2 + c_3 + c_4 = 0): a -> s_theta a and the hop is -g steps along n_1: {ok0}")
say("    where m = <x, delta> = c_2 + c_3 + c_4 is not zero: the hop is (m - g) steps along n_1 and the tower's state becomes s_theta a + m theta:")
r = e8.ROOTS[100]; g = ip8(r, THETA)
for m in (0, 1, 2, 3):
    a2 = tuple(r[i] + (m - g) * THETA[i] for i in range(8))
    say(f"      example a = {r}, g = {g}, m = {m}: tower part's norm after s_9 = {ip8(a2, a2)}, hop {m - g}")
say("    so the hop depends on the pixel through one number, m = <x, delta>: m extra steps along n_1, and m theta added to the tower's state")
chk = all(ip8(a2 := tuple(rr[i] + (m - ip8(rr, THETA)) * THETA[i] for i in range(8)), a2) == 2 + 2 * m * m - 2 * m * ip8(rr, THETA) for rr in e8.ROOTS for m in range(-3, 4))
say(f"    exact on 240 roots x m = -3..3: <tower part>^2 = 2 + 2 m^2 - 2 m g: {chk}")

# (4) the link turn and the factorisation of the continued tick
say("\n(4) the continued tick as loop, hop, turn. Order used: (4, 2, 3, 5, 1, 6, 7, 8 | 9 | 10, 11, 12), first listed first.")
for k, (i, j) in ((10, (0, 1)), (11, (1, 2)), (12, (2, 3))):
    for c in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (3, -1, 4, 7)):
        x = to_e12((0,) * 8, c)
        row = C[k - 1]
        x[k - 1] -= sum(row[jj] * x[jj] for jj in range(N) if row[jj])
        cc = list(c); cc[i], cc[j] = cc[j], cc[i]
        assert from_e12(x) == ((0,) * 8, tuple(cc))
say("    s_10, s_11, s_12 swap the links (n_1 n_2), (n_2 n_3), (n_3 n_4) and do nothing to the tower: True")
Lmat = e8.word((4, 2, 3, 5, 1, 6, 7, 8))                # the tower's loop without s_0


def LHT(a, c):
    a1 = e8.act(Lmat, a)                                 # L: the loop up through the eight nodes
    g = ip8(a1, THETA); m = c[1] + c[2] + c[3]
    p = m - g
    a2 = tuple(a1[i] + p * THETA[i] for i in range(8))   # H: the hop
    c2 = (c[0] + p, c[1], c[2], c[3])
    c3 = (c2[1], c2[2], c2[3], c2[0])                    # T: content of link 1 -> 4, 4 -> 3, 3 -> 2, 2 -> 1
    return a2, c3, g, m, p


okf = True
for r in e8.ROOTS:
    a, c = r, (0, 0, 0, 0)
    for t in range(40):
        a2, c2, g, m, p = LHT(a, c)
        if (a2, c2) != W(a, c):
            okf = False
        a, c = a2, c2
say(f"    W_12 = T H L (loop, hop along n_1 by p = m - g with g = <L a, theta>, then the turn of the links), on all 240 roots x 40 ticks: {okf}")
say("    the hop is along n_1 on EVERY tick; the turn then carries what was hopped to link 4, next tick to 3, then 2, then back to 1.")
say("    eight ticks for five starting chi (g = the tower's dot read by s_0's root; m = c_2 + c_3 + c_4 before the hop; p = hop; c after the turn):")
for r, nm in (((1, 0, 0, 0, 0, 0, 0, 0), "a_1"), (THETA, "theta"), ((1, 2, 2, 3, 2, 2, 1, 1), "u2"), ((0, 0, 0, 0, 0, 0, 0, 1), "a_8"), (e8.ROOTS[100], "root 100")):
    a, c = r, (0, 0, 0, 0)
    line = []
    for t in range(8):
        a, c, g, m, p = LHT(a, c)
        line.append(f"t{t}: g={g:+d} m={m:+d} p={p:+d} c={c}")
    say(f"      {nm:8s}: " + " | ".join(line))
say("    while m = 0 (nothing yet on links 2, 3, 4) the hop is minus the tower's dot; once earlier hops sit on links 2, 3, 4 they add m.")

# (5) two pixels
say("\n(5) two pixels with the same chi: z_1 = (a, 0), z_2 = (a, n_i). Both are roots (n_i null).")
rho = 1.2612309611371388
A1 = (1, 0, 0, 0, 0, 0, 0, 0)
for a, nm in ((A1, "a_1"), (THETA, "theta")):
    for i in range(4):
        ci = tuple(int(j == i) for j in range(4))
        z1, z2 = (a, (0, 0, 0, 0)), (a, ci)
        prods, seps = [], []
        x1, x2 = to_e12(*z1), to_e12(*z2)
        for t in range(31):
            p1, p2 = from_e12(x1), from_e12(x2)
            tw, st = ip8(p1[0], p2[0]), ipM(p1[1], p2[1])
            prods.append((tw, st, tw + st))
            sep = tuple(u - v for u, v in zip(p2[1], p1[1]))
            dtw = tuple(u - v for u, v in zip(p2[0], p1[0]))
            seps.append((sep, ip8(dtw, dtw)))
            x1, x2 = step(x1), step(x2)
        assert all(s[2] == prods[0][2] for s in prods)
        if nm == "a_1" or i == 0:
            say(f"    chi = {nm}, neighbour along n_{i + 1}: mutual product = tower part + space-time part, constant = {prods[0][2]} on all 31 ticks: True")
            say("       (tower, space-time) at t = 0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30: " + ", ".join(str(prods[t][:2]) for t in (0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30)))
            say("       separation of the two pixels (links) and the norm of the difference of their tower parts, t = 0..8, 12, 20, 30: "
                + ", ".join(f"{seps[t][0]}|{seps[t][1]}" for t in list(range(9)) + [12, 20, 30]))
# the separation does not depend on the chi
sepA = [from_e12(x) for x in [to_e12((0,) * 8, (1, 0, 0, 0))]]
ok_ind = True
for a in e8.ROOTS[::7]:
    for i in range(4):
        ci = tuple(int(j == i) for j in range(4))
        x1, x2, x0 = to_e12(a, (0, 0, 0, 0)), to_e12(a, ci), to_e12((0,) * 8, ci)
        for t in range(30):
            x1, x2, x0 = step(x1), step(x2), step(x0)
            if [u - v for u, v in zip(x2, x1)] != x0:
                ok_ind = False
say(f"    the separation after t ticks is W^t (0, n_i) whatever the chi (linearity; checked on 35 roots x 4 links x 30 ticks): {ok_ind}")
say("    growth of each link's own image W^t (0, n_i): its link part c, time-like or not, at t = 30, 60, 120, and ln|largest c| per tick at the end:")
for i in range(4):
    ci = tuple(int(j == i) for j in range(4))
    x = to_e12((0,) * 8, ci)
    hist = {}
    for t in range(241):
        if t in (4, 8, 30, 60, 120, 239, 240):
            hist[t] = from_e12(x)
        x = step(x)
    gr = math.log(max(abs(v) for v in hist[240][1])) - math.log(max(abs(v) for v in hist[239][1]))
    amp = max(abs(v) for v in hist[240][1]) / rho ** 240
    say(f"      n_{i + 1}: t=4: {hist[4][1]}, t=8: {hist[8][1]}, t=30: {hist[30][1]} (q = {ipM(hist[30][1], hist[30][1])}), t=60: ({', '.join('%.3e' % float(v) for v in hist[60][1])}); "
        f"growth per tick at t = 240: {gr:.6f} (ln rho = {math.log(rho):.6f}); amplitude {amp:.4f}")

# the block
say("\n    a block of pixels, each with the same starting chi (a_1): pixels x = i n_1 + j n_2 + k n_3, i, j, k = -2..2 (125 pixels; only the null")
say("    ones among them make (a, x) a root; the others are lattice vectors of E12 of other norms: stated, and stepped all the same).")
nn = sum(1 for c in itertools.product(range(-2, 3), repeat=3) if ipM(c + (0,), c + (0,)) == 0)
say(f"    null pixels in the block: {nn}")
cols = []
for i in range(4):
    ci = tuple(int(j == i) for j in range(4))
    x = to_e12((0,) * 8, ci)
    traj = []
    for t in range(61):
        traj.append(from_e12(x))
        x = step(x)
    cols.append(traj)
say("    the map pixel -> pixel after t ticks is linear: P_t = (link part of W^t (0, n_i))_i, a 4 x 4 whole-number table; the tower part of pixel x")
say("    after t ticks is the chi's own plus (tower part of W^t (0, x)): different from pixel to pixel.")
for t in (1, 2, 3, 4, 8, 12, 30, 60):
    P = [[cols[i][t][1][rw] for i in range(4)] for rw in range(4)]
    d = spacetime.det(P)
    scale = max(abs(v) for row in P for v in row) or 1
    Pf = np.array([[float(Fr(v, scale)) for v in row] for row in P])
    sv = np.linalg.svd(Pf, compute_uv=False)
    sv3 = np.linalg.svd(Pf[:, :3], compute_uv=False)
    tw = [ip8(cols[i][t][0], cols[i][t][0]) for i in range(4)]
    say(f"      t = {t:2d}: det P_t = {d}; singular values over the largest: {[float('%.3g' % (s / sv[0])) for s in sv]}; for the block's three links: {[float('%.3g' % (s / sv3[0])) for s in sv3]}; "
        f"norm of the tower part picked up by one step along n_1..n_4: {tw}" + (f"; P_t = {P}" if t <= 4 else ""))
# is the image block still a block: by linearity yes; check directly at t = 30 on the 125 pixels
base = W(A1, (0, 0, 0, 0), 30)
okb = True
for c3 in itertools.product(range(-2, 3), repeat=3):
    c = c3 + (0,)
    a30, c30 = W(A1, c, 30)
    pred = tuple(base[1][rw] + sum(c[i] * cols[i][30][1][rw] for i in range(4)) for rw in range(4))
    if c30 != pred:
        okb = False
blk = [W(A1, c3 + (0,), 30)[1] for c3 in itertools.product(range(-2, 3), repeat=3)]
kinds = {}
for c in blk:
    d = tuple(u - v for u, v in zip(c, base[1]))
    q = ipM(d, d)
    kk = "zero" if not any(d) else "time-like" if q < 0 else "null" if q == 0 else "space-like"
    kinds[kk] = kinds.get(kk, 0) + 1
say(f"    after 30 ticks the 125 pixels are the affine image (centre's path + P_30 x offsets): {okb}; all 125 images distinct: {len(set(blk)) == 125}")
say(f"    intervals of the 124 displaced pixels from the centre after 30 ticks: {kinds}; before: "
    + str({k: sum(1 for c3 in itertools.product(range(-2, 3), repeat=3) if any(c3) and ((ipM(c3 + (0,), c3 + (0,)) < 0) and k == 'time-like' or (ipM(c3 + (0,), c3 + (0,)) == 0) and k == 'null' or (ipM(c3 + (0,), c3 + (0,)) > 0) and k == 'space-like')) for k in ('time-like', 'null', 'space-like')}))
json.dump(dict(shell=shell, table=rows), open(os.path.join(HERE, "play_d.json"), "w"))
say("\nwritten: out_play_d.txt, play_d.json")
OUT.close()
