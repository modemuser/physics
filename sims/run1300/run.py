"""Run 1300: the box, the flush and the seam of the tower, redone (WAL-153 to WAL-157).
numpy and Fractions only. Old code (notes/tower-code/runs/run833..842, 894, 895, 913, 746) was READ, then rewritten here.
Fixed seeds are none: the one random choice of the old run 895 is replaced by exact transition chances.
"""
import numpy as np, itertools, json, math, sys
from collections import Counter
from fractions import Fraction as F

R = {}
def say(*a):
    print(*a); sys.stdout.flush()

HS1 = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
Xg = np.array([[0, 1], [1, 0]]);

def popc(n):
    idx = np.arange(2 ** n)
    return ((idx[:, None] >> np.arange(n)) & 1)

def one(g, k, n):
    M = np.array([[1]])
    for j in reversed(range(n)):
        M = np.kron(M, g if j == k else np.eye(2))
    return M

def hall(n):
    M = np.array([[1]])
    for _ in range(n): M = np.kron(M, HS1)
    return M

def ring_cz(n, bits):
    D = 2 ** n
    return np.array([(-1) ** sum(bits[i, k] * bits[i, (k + 1) % n] for k in range(n)) for i in range(D)])

def box(n, turn):          # turn = phase per slot per excitation, in radians (pi/2 quarter, pi/4 eighth)
    bits = popc(n)
    ph = np.exp(1j * turn * bits.sum(1))
    return (hall(n) @ np.diag(ring_cz(n, bits) * ph)).astype(complex), bits

def order_up_to_phase(U, kmax=400, tol=1e-8):
    P = np.eye(len(U), dtype=complex); out = None; exact = None
    for k in range(1, kmax + 1):
        P = U @ P
        d = P[0, 0]
        if out is None and np.abs(P - d * np.eye(len(U))).max() < tol: out = k
        if exact is None and np.abs(P - np.eye(len(U))).max() < tol: exact = k
        if out and exact: break
    return out, exact

# ---------------------------------------------------------------- A (WAL-153)
say("== A: the box W")
A = {}
# A1: order of W up to phase and exactly, ring sizes 3..10, quarter turn and eighth turn on every slot
for turn_name, turn in (("quarter", np.pi / 2), ("eighth", np.pi / 4)):
    for n in range(3, 11):
        W, _ = box(n, turn)
        o, e = order_up_to_phase(W, 400)
        A[f"W_{turn_name}_n{n}_order_up_to_phase,exact"] = [o, e]
        say(turn_name, n, "order up to phase", o, "exact", e)
# A1b: spectrum of W at n=8 quarter turn
W8, bits8 = box(8, np.pi / 2)
ev = np.linalg.eigvals(W8)
spec = Counter(np.round(np.mod(np.angle(ev) / (2 * np.pi), 1), 4) % 1)
A["W8_quarter_spectrum_turns:multiplicity"] = {str(k): v for k, v in sorted(spec.items())}
say("W8 quarter spectrum", sorted(spec.items()))
# eighth turn on every slot, n=8 (run 833 had a 16-tick binary counter feeding slots 0,2,4,6)
We, _ = box(8, np.pi / 4)
ev = np.linalg.eigvals(We)
A["W8_eighth_distinct_phases_of_256"] = len(Counter(np.round(np.mod(np.angle(ev) / (2 * np.pi), 1), 4) % 1))
say("W8 eighth: distinct phases", A["W8_eighth_distinct_phases_of_256"])

# run 833 / 834 day: 16 ticks, counter bits flip slots 0,2,4,6; quarter box vs eighth box
def day833(W, n, slots=(0, 2, 4, 6)):
    D = 2 ** n; U = np.eye(D, dtype=complex)
    X = {s: one(Xg, s, n) for s in slots}
    for t in range(16):
        U = W @ U
        for b in range(4):
            if (t >> b) & 1: U = X[slots[b]] @ U
    return U
for nm, turn in (("quarter", np.pi / 2), ("eighth", np.pi / 4)):
    W, _ = box(8, turn); U = day833(W, 8)
    ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
    key = Counter(np.round(ph, 4) % 1)
    o, e = order_up_to_phase(U, 60)
    A[f"day833_{nm}_distinct_beats"] = len(key)
    A[f"day833_{nm}_days_to_repeat_up_to_phase,exact"] = [o, e]
    A[f"day833_{nm}_group_sizes"] = sorted(Counter(key.values()).items())
    say("day833", nm, "beats", len(key), "repeat (phase, exact)", o, e, "multiplets", sorted(Counter(key.values()).items()))
# 834: cycle cubed = minus identity? (quarter): check U^3 vs -I and group sizes
W, _ = box(8, np.pi / 2); U = day833(W, 8)
U3 = np.linalg.matrix_power(U, 3)
A["day834_U3_is_minus_identity"] = bool(np.abs(U3 + np.eye(256)).max() < 1e-8)
A["day834_U3_is_phase_times_identity"] = bool(np.abs(U3 - U3[0, 0] * np.eye(256)).max() < 1e-8)
say("834: U^3 = -I", A["day834_U3_is_minus_identity"], " U^3 = phase I", A["day834_U3_is_phase_times_identity"])
# cube roots of the identity-phase: eigenphase groups of U
ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
A["day834_eigphase_groups"] = sorted(Counter(np.round(ph, 4) % 1).items())

# A2: colour triangle + latch (run 836) and the back-and-forth box (838/839)
n = 8; D = 256
Tg = np.diag([1, np.exp(1j * np.pi / 4)])
W4, bits = box(8, np.pi / 2)
col = []; s = (1, 0, 0)
for t in range(6):
    col.append(s); s = (1 - s[2], 1 - s[0], 1 - s[1])
slots = (0, 2, 4, 6)
def day836(L, latchT, colT=False):
    U = np.eye(D, dtype=complex)
    for t in range(6):
        U = W4 @ U
        for c in range(3):
            if col[t][c]: U = one(Tg @ Xg if colT else Xg, slots[c], n) @ U
        if L: U = one(Tg @ Xg if latchT else Xg, slots[3], n) @ U
    return U
for lab, args in (("latch0_bare", (0, False)), ("latch1_bare", (1, False)), ("latch1_eighth_on_latch", (1, True)),
                  ("latch1_eighth_on_colour", (1, False, True))):
    U = day836(*args)
    ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
    key = Counter(np.round(ph, 4) % 1)
    o, e = order_up_to_phase(U, 120)
    A[f"run836_{lab}"] = {"beats": len(key), "days_to_repeat_up_to_phase": o, "exact": e}
    say("836", lab, len(key), "beats; repeat after", o, e)

def pair_box(colour, latch_slot=6, Wb=W4, nn=8, latch_turn=np.pi / 4, colslots=(0, 2, 4)):
    XC = [one(Xg, s, nn) for s in colslots]
    Tl = np.diag([1, np.exp(1j * latch_turn)])
    XL = one(Tl @ Xg, latch_slot, nn)
    Am = Wb.copy()
    for c in range(3):
        if colour[c]: Am = XC[c] @ Am
    return XL @ Wb @ Am

# 839: spectrum for colour 000
U0 = pair_box((0, 0, 0))
ph = np.mod(np.angle(np.linalg.eigvals(U0)) / (2 * np.pi), 1)
s0 = Counter(np.round(ph, 4) % 1)
A["run839_colour000_beats"] = len(s0)
A["run839_colour000_multiplicities"] = sorted(Counter(s0.values()).items())
big = sorted(k for k, v in s0.items() if v == 16)
A["run839_big_beats"] = big
say("839 colour 000: beats", len(s0), "multiplicity histogram", sorted(Counter(s0.values()).items()), "big", big)
# shift by a sixth: is the SET of beats invariant? are the multiplicities?
def shift_inv(cnt, m, tol=1.5e-4, mult=False):
    keys = np.array(sorted(cnt))
    ok = True
    for k in keys:
        t = (k + 1.0 / m) % 1
        j = np.argmin(np.abs(((keys - t + 0.5) % 1) - 0.5))
        dist = abs(((keys[j] - t + 0.5) % 1) - 0.5)
        if dist > tol: ok = False
        elif mult and cnt[keys[j]] != cnt[k]: ok = False
    return ok
for m in (2, 3, 4, 6, 12):
    A[f"run839_colour000_shift_1/{m}_set,with_multiplicity"] = [shift_inv(s0, m), shift_inv(s0, m, mult=True)]
    say("   shift 1/%d: set %s, with multiplicities %s" % (m, shift_inv(s0, m), shift_inv(s0, m, mult=True)))
o, e = order_up_to_phase(U0, 120)
A["run839_colour000_pair_repeat_up_to_phase,exact"] = [o, e]
say("   pair box repeats after", o, "pairs up to phase, exactly", e)
allb = set(); each = {}
for colour in itertools.product((0, 1), repeat=3):
    U = pair_box(colour)
    ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
    c = Counter(np.round(ph, 4) % 1); allb |= set(c)
    o, e = order_up_to_phase(U, 120)
    each[str(colour)] = [len(c), o, e]
A["run839_all_colours_[beats,repeat_phase,exact]"] = each
A["run839_distinct_beats_over_all_colours"] = len(allb)
say("   per colour [beats, repeat up to phase, exact]:", each, " distinct overall", len(allb))

# VARIATION (the one thing varied in A): the latch slot (6 -> 7, 1) and the ring size (8 -> 10, latch slot 6, colours 0,2,4)
var = {}
for ls in (6, 7, 3):
    U = pair_box((0, 0, 0), latch_slot=ls)
    ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
    c = Counter(np.round(ph, 4) % 1)
    var[f"n8_latch_slot{ls}"] = {"beats": len(c), "multiplicity_hist": sorted(Counter(c.values()).items()),
                                 "set_shift_1/6": shift_inv(c, 6), "period": order_up_to_phase(U, 120)}
for nn in (6, 10):
    Wn, _ = box(nn, np.pi / 2)
    ls = 5 if nn == 6 else 6
    cs = (0, 2, 4) if nn == 6 else (0, 2, 4)
    if nn == 6: ls = 5       # slot 5 free of the colours at 0,2,4
    U = pair_box((0, 0, 0), latch_slot=ls, Wb=Wn, nn=nn, colslots=cs)
    ph = np.mod(np.angle(np.linalg.eigvals(U)) / (2 * np.pi), 1)
    c = Counter(np.round(ph, 4) % 1)
    var[f"n{nn}_latch_slot{ls}"] = {"beats": len(c), "multiplicity_hist": sorted(Counter(c.values()).items()),
                                    "set_shift_1/6": shift_inv(c, 6), "period": order_up_to_phase(U, 200)}
# the bare latch (quarter-turn Clifford box with a plain flip): finite order?
bare = {}
for nn, ls in ((6, 5), (8, 6), (10, 6)):
    Wn, _ = box(nn, np.pi / 2)
    res = {}
    for colour in itertools.product((0, 1), repeat=3):
        U = pair_box(colour, latch_slot=ls, Wb=Wn, nn=nn, latch_turn=0.0, colslots=(0, 2, 4))
        res[str(colour)] = order_up_to_phase(U, 200)
    bare[f"n{nn}"] = res
    say("   bare latch, pair box order up to phase / exact by colour", nn, res)
A["bare_latch_pair_box_order_[phase,exact]"] = bare
A["varied"] = var
for k, v in var.items(): say("   varied", k, v)
R["A"] = A

# ---------------------------------------------------------------- B (WAL-154)
say("== B: where the odds come from")
B = {}
Tx = Tg @ Xg
XC = [one(Xg, s, 8) for s in (0, 2, 4)]
XL = one(Tx, 6, 8)
U = XL @ W4 @ (XC[0] @ W4)                      # colour (1,0,0), as run 841
psi = np.zeros(256, complex); psi[0] = 1
focus = {}
for k in range(1, 13):
    psi = U @ psi
    if k % 3 == 0:
        p = np.abs(psi) ** 2; o = np.where(p > 1e-9)[0]
        focus[k] = {int(i): float(p[i]) for i in o}
        say("round", k, "outputs", len(o), sorted(np.round(p[o], 4)))
B["colour100_focus_rounds_outputs"] = {k: sorted(round(v, 6) for v in d.values()) for k, d in focus.items()}
pp = (2 + math.sqrt(2)) / 4
exact4 = sorted([pp * pp, pp * (1 - pp), pp * (1 - pp), (1 - pp) ** 2])
B["p_cos2_pi_8"] = pp
B["exact_four_odds"] = exact4
B["max_error_vs_exact_at_rounds_3_6_9_12"] = {k: float(max(abs(a - b) for a, b in zip(sorted(d.values()), exact4)))
                                              if len(d) == 4 else None for k, d in focus.items()}
say("max error to p^2 etc", B["max_error_vs_exact_at_rounds_3_6_9_12"])
# exact form: 16*odd = a + b sqrt2 with integers?
def fit_ab(x, den=16):
    for b in range(-12, 13):
        a = x * den - b * math.sqrt(2)
        if abs(a - round(a)) < 1e-9: return (int(round(a)), b)
    return None
B["16*odds_as_(a,b)_with_a+b*sqrt2"] = [fit_ab(x) for x in exact4]
say("16*odds as a+b sqrt2:", B["16*odds_as_(a,b)_with_a+b*sqrt2"])
# the amplitudes themselves at round 3: moduli and phases (in eighths of a turn)
d3 = focus[3]
amp = {i: complex(0) for i in d3}
psi = np.zeros(256, complex); psi[0] = 1
for k in range(1, 4): psi = U @ psi
B["round3_amplitudes_modulus_and_phase_in_1/24_turns"] = {int(i): [round(abs(psi[i]), 6), round((np.angle(psi[i]) / (2 * np.pi) * 24) % 24, 3)] for i in d3}
say("amps round 3", B["round3_amplitudes_modulus_and_phase_in_1/24_turns"])
# Born put in by squaring: show the amplitude of the choice with two paths 1 and e^{i theta}, count them
for th_name, th in (("eighth", np.pi / 4), ("sixth", np.pi / 3), ("quarter", np.pi / 2), ("twelfth", np.pi / 6)):
    a = abs(1 + np.exp(1j * th)) ** 2 / 4
    B[f"two_paths_phase_{th_name}_odds"] = a
# whole box with a different latch angle: p = cos^2(theta/2)?  theta = 1/8, 1/6, 1/4, 1/12 turn
lat = {}
for nm, th in (("eighth", np.pi / 4), ("sixth", np.pi / 3), ("quarter", np.pi / 2), ("twelfth", np.pi / 6), ("twentyfourth", np.pi / 12)):
    Tl = np.diag([1, np.exp(1j * th)]); XLt = one(Tl @ Xg, 6, 8)
    Ut = XLt @ W4 @ (XC[0] @ W4)
    ps = np.zeros(256, complex); ps[0] = 1
    for k in range(3): ps = Ut @ (ps) if False else Ut @ ps
    pr = np.abs(ps) ** 2
    odds = sorted(round(float(x), 6) for x in pr[pr > 1e-9])
    pth = math.cos(th / 2) ** 2
    lat[nm] = {"odds": odds, "cos2_half_angle": pth, "p2,p(1-p),(1-p)^2": [round(pth ** 2, 6), round(pth * (1 - pth), 6), round((1 - pth) ** 2, 6)]}
    say("latch", nm, odds, "cos^2(theta/2) =", round(pth, 6))
B["latch_angle_variation_round3_odds"] = lat
# which latch turns m/N (N<=96) give a RATIONAL p = (1+cos theta)/2?  (Niven: only 0, 1/6, 1/4, 1/3, 1/2 turn and their negatives)
rat = []
for N in range(2, 97):
    for m in range(1, N):
        if math.gcd(m, N) != 1: continue
        c = math.cos(2 * math.pi * m / N); p = (1 + c) / 2
        fr = F(p).limit_denominator(10 ** 6)
        if abs(float(fr) - p) < 1e-12 and fr.denominator <= 10 ** 4: rat.append((m, N, str(fr)))
B["latch_turn_m/N_with_rational_p_N<=96"] = sorted(set(rat))
say("rational p for latch turns", sorted(set(rat)))
dy = [r for r in rat if (lambda d: d & (d - 1) == 0)(int(r[2].split('/')[1]) if '/' in r[2] else 1)]
B["latch_turn_with_dyadic_p"] = sorted(set(dy))
say("dyadic p", sorted(set(dy)))
# best dyadic fits
fits = []
for m in range(1, 13):
    t = round(pp * 2 ** m); q = t / 2 ** m
    fits.append((m, f"{t}/{2 ** m}", abs(q - pp)))
B["best_dyadic_fit_of_p_[m,fraction,error]"] = [(m, f, e) for m, f, e in fits]
say("dyadic fits of p", fits)
# quarter turns only: the box from vacuum round by round: is each readout flat on 2^d outputs? (counts over starts)
XLq = one(Xg, 6, 8)
Uq = XLq @ W4 @ (XC[0] @ W4)
psi = np.zeros(256, complex); psi[0] = 1; flat = []
for k in range(1, 13):
    psi = Uq @ psi; p = np.abs(psi) ** 2; nz = p[p > 1e-9]
    flat.append((k, len(nz), bool(np.allclose(nz, nz[0])), float(nz[0])))
B["quarter_turns_only_round_[k,outputs,flat,odds]"] = flat
say("quarter only: round, outputs, flat?", flat)
R["B"] = B

# ---------------------------------------------------------------- C (WAL-155)
say("== C: the 424-gate block, the NAND, a count net for the odds")
C = {}
def crit(bits):
    a, b, c, d = bits; s = sum(bits)
    if s == 2: return bits
    a, b, c, d = [1 - v for v in bits]
    if s == 3: a, b, c, d = d, c, b, a
    return (a, b, c, d)
T = {x: crit(x) for x in itertools.product((0, 1), repeat=4)}
C["critters_bijective_on_16"] = len(set(T.values())) == 16
class Counter_:
    g = 0
def circuit_original(inp, T):
    gates = [0]
    def NOR(x, y): gates[0] += 1; return 1 - (x | y)
    def NOT(x): return NOR(x, x)
    def OR(x, y): return NOT(NOR(x, y))
    def AND(x, y): return NOR(NOT(x), NOT(y))
    out = []
    for k in range(len(next(iter(T)))):
        terms = [m for m in T if T[m][k] == 1]; acc = None
        for m in terms:
            lits = [inp[i] if m[i] else NOT(inp[i]) for i in range(len(m))]
            p = AND(AND(lits[0], lits[1]), AND(lits[2], lits[3]))
            acc = p if acc is None else OR(acc, p)
        out.append(acc if acc is not None else 0)
    return tuple(out), gates[0]
ok = all(circuit_original(x, T)[0] == T[x] for x in T)
C["original_matches_rule_on_all_16"] = ok
C["original_gates_per_block_step"] = circuit_original((0, 0, 0, 0), T)[1]
say("913 recount: matches", ok, "gates", C["original_gates_per_block_step"])
# shared literals: NOT of each input once; AND(a,b) = NOR(~a, ~b) with the complemented literal free
def circuit_shared(inp, T):
    gates = [0]
    def NOR(x, y): gates[0] += 1; return 1 - (x | y)
    nots = [NOR(x, x) for x in inp]            # four NOTs, once
    out = []
    for k in range(4):
        terms = [m for m in T if T[m][k] == 1]; acc = None
        for m in terms:
            pos = [inp[i] if m[i] else nots[i] for i in range(4)]
            neg = [nots[i] if m[i] else inp[i] for i in range(4)]
            u = NOR(neg[0], neg[1]); v = NOR(neg[2], neg[3])      # u = AND(l0,l1), v = AND(l2,l3)
            nu = NOR(u, u); nv = NOR(v, v)
            p = NOR(nu, nv)                                       # AND(u, v)
            acc = p if acc is None else NOT_OR(acc, p, NOR)
        out.append(acc)
    return tuple(out), gates[0]
def NOT_OR(x, y, NOR):
    z = NOR(x, y); return NOR(z, z)
ok2 = all(circuit_shared(x, T)[0] == T[x] for x in T)
C["shared_literals_matches_rule"] = ok2
C["shared_literals_gates"] = circuit_shared((0, 0, 0, 0), T)[1]
say("shared literals: matches", ok2, "gates", C["shared_literals_gates"])
# Critters 'plain' count of minterms
C["minterms_total_over_4_outputs"] = sum(1 for x in T for k in range(4) if T[x][k])
# NAND from four NORs, exhaustive
def nand4(a, b):
    n1 = 1 - (a | a); n2 = 1 - (b | b); an = 1 - (n1 | n2); return 1 - (an | an)
C["NAND_from_4_NORs_exhaustive_ok"] = all(nand4(a, b) == 1 - (a & b) for a in (0, 1) for b in (0, 1))
say("NAND from 4 NOR ok:", C["NAND_from_4_NORs_exhaustive_ok"])
# a NOR net whose counts over its starts give the box's odds: comparator s < t on m start bits, naive SOP in NOR
def comparator_gates(m, t):
    T2 = {x: (int(sum(b << i for i, b in enumerate(x)) < t),) for x in itertools.product((0, 1), repeat=m)}
    gates = [0]
    def NOR(x, y): gates[0] += 1; return 1 - (x | y)
    def NOT(x): return NOR(x, x)
    def OR(x, y): return NOT(NOR(x, y))
    def AND(x, y): return NOR(NOT(x), NOT(y))
    def circ(inp):
        terms = [mm for mm in T2 if T2[mm][0]]; acc = None
        for mm in terms:
            lits = [inp[i] if mm[i] else NOT(inp[i]) for i in range(m)]
            p = lits[0]
            for l in lits[1:]: p = AND(p, l)
            acc = p if acc is None else OR(acc, p)
        return acc if acc is not None else 0
    ones = 0; g0 = None
    for x in T2:
        gates[0] = 0; y = circ(x); g0 = gates[0] if g0 is None else g0
        assert y == T2[x][0]
        ones += y
    return ones, g0
cmp = []
for m in range(2, 8):
    t = round(pp * 2 ** m)
    ones, g = comparator_gates(m, t)
    q = F(ones, 2 ** m)
    # two independent choices on disjoint start bits: joint counts are products (disjoint bits)
    joint = [q * q, q * (1 - q), q * (1 - q), (1 - q) * (1 - q)]
    err = max(abs(float(j) - e) for j, e in zip(sorted(joint), exact4))
    cmp.append({"m": m, "threshold": t, "starts_giving_1": ones, "p_fit": f"{ones}/{2 ** m}", "NOR_gates_naive_SOP_per_choice": g,
                "max_error_joint_odds": err})
    say("comparator", cmp[-1])
C["count_net_for_the_odds"] = cmp
R["C"] = C

# ---------------------------------------------------------------- D (WAL-156)
say("== D: the nine-slot one-way box, the three-beat day, the loop without a random generator")
Dd = {}
n9 = 9; D9 = 2 ** n9
b9 = popc(n9)
q = np.array([2 / 3, 2 / 3, 0, 2 / 3, -1 / 3, -1 / 3, -1, -1 / 3, 1]); Q = b9 @ q
Sph = np.exp(1j * np.pi / 2 * b9[:, :8].sum(1))
tet = [(a, b) for a, b in itertools.combinations(range(4), 2)] + [(a + 4, b + 4) for a, b in itertools.combinations(range(4), 2)]
cz = np.prod([(-1) ** (b9[:, a] * b9[:, b]) for a, b in tet], axis=0)
HS = HS1 @ np.diag([1, 1j])
P = np.eye(D9, dtype=complex)
for k in range(4):
    M = np.eye(D9, dtype=complex); done = set()
    for i in range(D9):
        if i in done: continue
        if b9[i, k] == 1 and b9[i, k + 4] == 0 and b9[i, 8] == 0:
            j = i ^ (1 << k) ^ (1 << (k + 4)) ^ (1 << 8); M[np.ix_([i, j], [i, j])] = HS; done |= {i, j}
    P = M @ P
Uf = P @ np.diag(cz * Sph)
names = ['u_r', 'u_g', 'nu', 'u_b', 'd_r', 'd_g', 'e', 'd_b', 'W+']
def lab(i): return '+'.join(names[k] for k in range(n9) if b9[i, k]) or 'vac'
single = {'u': [0], 'd': [7], 'e': [6], 'nu': [2], 'proton': [0, 1, 7], 'neutron': [0, 5, 7]}
cidx = {nm: sum(1 << s for s in sl) for nm, sl in single.items()}
Dd["Uf_unitary"] = bool(np.allclose(Uf.conj().T @ Uf, np.eye(D9)))
Dd["Uf_commutes_with_charge"] = bool(np.allclose(Uf @ np.diag(Q), np.diag(Q) @ Uf))
o, e = order_up_to_phase(Uf, 60)
Dd["Uf_order_up_to_phase,exact"] = [o, e]
say("Uf order up to phase on all 512", o, e, "charge kept", Dd["Uf_commutes_with_charge"])
# latch off: refocus after b beats?
refoc = {}
for bt in range(1, 9):
    Pb = np.linalg.matrix_power(Uf, bt)
    row = {}
    for nm, c in cidx.items():
        p = np.abs(Pb[:, c]) ** 2
        row[nm] = [int((p > 1e-9).sum()), round(float(p[c]), 4)]
    refoc[bt] = row
Dd["latch_off_beats_[particle]:[outputs,chance_to_return_to_itself]"] = refoc
for bt, row in refoc.items(): say("latch off, beats", bt, row)
# the latch (quarter/eighth turn on back-face colour corners 4,5,7)
def latch(turn): return np.diag(np.exp(1j * turn * b9[:, [4, 5, 7]].sum(1)))
def reach(Day, c0):
    Tm = np.abs(Day) ** 2 > 1e-9
    seen = {c0}; stack = [c0]
    while stack:
        c = stack.pop()
        for c2 in np.where(Tm[:, c])[0]:
            if int(c2) not in seen: seen.add(int(c2)); stack.append(int(c2))
    return seen
days = {}
for lname, turn in (("off", 0), ("quarter", np.pi / 2), ("eighth", np.pi / 4)):
    L = latch(turn)
    for dname, Day in (("895 latch after beat 1 of 3", Uf @ Uf @ L @ Uf),
                       ("894 latch last before readout", L @ Uf @ Uf @ Uf),
                       ("894 latch first of the day", Uf @ Uf @ Uf @ L)):
        res = {"charge_kept": bool(np.allclose(Day @ np.diag(Q), np.diag(Q) @ Day))}
        for nm, c in cidx.items():
            p = np.abs(Day[:, c]) ** 2; top = np.argsort(-p)[:4]
            rs = reach(Day, c)
            res[nm] = {"outputs": int((p > 1e-9).sum()),
                       "top": [(lab(i), round(float(p[i]), 4)) for i in top if p[i] > 1e-9],
                       "reachable_states_over_days": len(rs), "charge_always_kept": bool(all(abs(Q[i] - Q[c]) < 1e-9 for i in rs))}
        days[f"{lname} | {dname}"] = res
        say(lname, "|", dname, {k: (v["outputs"], v["reachable_states_over_days"]) for k, v in res.items() if k != "charge_kept"}, "charge", res["charge_kept"])
Dd["latch_variants"] = days
# long-run (Cesaro) occupation from the particle, exact transition chances, no random generator
loop = {}
for lname, turn in (("quarter", np.pi / 2), ("eighth", np.pi / 4)):
    L = latch(turn); Day = Uf @ Uf @ L @ Uf; Tm = np.abs(Day) ** 2
    for nm in ('u', 'proton'):
        v = np.zeros(D9); v[cidx[nm]] = 1; acc = np.zeros(D9)
        for d in range(1, 2001):
            v = Tm @ v; acc += v
        acc /= 2000
        top = np.argsort(-acc)[:4]
        loop[f"{lname}_{nm}"] = [(lab(i), round(float(acc[i]), 4)) for i in top if acc[i] > 1e-4]
        say("loop", lname, nm, loop[f"{lname}_{nm}"])
Dd["long_run_occupation_of_the_loop_(895's_day)"] = loop
# variation: the day's length with the latch after beat 1 (3 beats in the tower): 1..6 beats; reachable set and outputs for u and proton
vl = {}
Lq = latch(np.pi / 2)
for bt in range(1, 7):
    Day = np.linalg.matrix_power(Uf, bt - 1) @ Lq @ Uf
    vl[bt] = {nm: [int((np.abs(Day[:, cidx[nm]]) ** 2 > 1e-9).sum()), len(reach(Day, cidx[nm]))] for nm in ('u', 'd', 'e', 'nu', 'proton', 'neutron')}
    say("day of", bt, "beats, latch quarter after beat 1: [outputs, reachable]", vl[bt])
Dd["varied_day_length_quarter_latch_after_beat_1_[outputs,reachable]"] = vl
R["D"] = Dd

# ---------------------------------------------------------------- E (WAL-157)
say("== E: lagged overlaps of the three-cycle")
E = {}
def lagcov(x, y, k):
    P = len(x); px = F(sum(x), P); py = F(sum(y), P)
    return F(sum(x[t] * y[(t + k) % P] for t in range(P)), P) - px * py
x = [1, 0, 0]; y = [1 - v for v in x]
E["NOR_NOR_ninths"] = [int(lagcov(x, x, k) * 9) for k in range(3)]
E["NOR_NAND_ninths"] = [int(lagcov(x, y, k) * 9) for k in range(3)]
E["(2/9)cos(2pi k/3)_in_ninths_exact"] = [int(F(2, 9) * c * 9) if c == int(c) else str(F(2, 9) * c * 9) for c in (F(1), F(-1, 2), F(-1, 2))]
say("746:", E["NOR_NOR_ninths"], E["NOR_NAND_ninths"])
allok = True
for pat in itertools.product((0, 1), repeat=3):
    yy = [1 - v for v in pat]
    for k in range(3):
        allok &= lagcov(pat, yy, k) == -lagcov(pat, pat, k)
E["cov(x, 1-x_shift)=-cov(x, x_shift)_all_8_patterns_of_3"] = bool(allok)
# correlation: cov / spread for every nonconstant 3-pattern
cors = {}
for pat in itertools.product((0, 1), repeat=3):
    if sum(pat) in (0, 3): continue
    c0 = lagcov(pat, pat, 0)
    cors[''.join(map(str, pat))] = [str(lagcov(pat, pat, k) / c0) for k in range(3)]
E["correlation_cov/spread_by_lag_for_each_nonconstant_3_pattern"] = cors
E["spread_of_3_patterns_(alpha*omega)"] = str(lagcov([1, 0, 0], [1, 0, 0], 0))
say("correlations", cors)
# single frequency test, periods 2..8, all patterns
single_f = {}
for P_ in range(2, 9):
    tot = 0; one_f = 0
    for pat in itertools.product((0, 1), repeat=P_):
        if sum(pat) in (0, P_): continue
        tot += 1
        X = np.fft.fft(np.array(pat) - sum(pat) / P_)
        pw = np.abs(X[1:P_ // 2 + 1]) ** 2     # one entry per +-f pair (f = P/2 alone)
        if (pw > 1e-9).sum() == 1: one_f += 1
    single_f[P_] = [one_f, tot]
E["patterns_whose_lag_covariance_is_ONE_cosine_[count,nonconstant_patterns]_by_period"] = single_f
say("single-cosine patterns by period [count, total]", single_f)
# the angle between stream and its shift as vectors of counts: arccos of the correlation
E["angle_between_stream_and_shift_by_1_tick_degrees_for_100"] = math.degrees(math.acos(-0.5))
E["2/9_as_radians_inside_cos_is_NOT_given_by_counts"] = "cos(2 pi k/3 + 2/9) is not a ratio of counts; not tested further"
R["E"] = E

json.dump(R, open("<local-path>", "w"), indent=1, default=str)
say("done")
