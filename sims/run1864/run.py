"""Run 1864: shares of empty / bit-carrying ticks per ring of the turn W (exact). See lab_notes.md."""
import sys, json, re, math, collections, itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
RES = {}
R = np.array(ln9.ROOTS, dtype=np.int64); C8 = ln9.C8
W = ln9.W_MAT; H0 = ln9.H0_MAT
def ipv(u, v): return int(u @ C8 @ v)
THETA = ln9.THETA8
GAMMA1 = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)
E2 = np.zeros(8, dtype=np.int64); E2[1] = 1

def perm(M):
    return [ln9.ROOT_INDEX[tuple(int(x) for x in (M @ r))] for r in R]
def rings_of(p):
    seen = set(); out = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while p[o[-1]] != i: o.append(p[o[-1]])
        seen |= set(o); out.append(o)
    return out
Wp = perm(W); Hp = perm(H0)
rings = rings_of(Wp); ringsH = rings_of(Hp)
say("W rings:", len(rings), sorted(len(r) for r in rings), "| H0 rings:", len(ringsH), sorted(len(r) for r in ringsH))

gth = [ipv(W @ r, THETA) for r in R]                      # theta gain (E8's bit; also each of the four E12 ticks, CRY-1057)
ggam = [ipv(W @ r, GAMMA1) for r in R]                    # E16 closing root gamma'
gH = [ipv(H0 @ r, E2) for r in R]                         # hub-less turn, closing root alpha_2 (CRY-1092 frame B)
for nm, g in (("theta", gth), ("gamma'", ggam), ("H0/alpha_2", gH)):
    say("gain", nm, "multiplicities", dict(sorted(collections.Counter(g).items())))
# does g8 carry the gamma' gain to the H0 gain?
g8 = np.rint(ln9.RB['g8']).astype(np.int64)
ok = all(gH[ln9.ROOT_INDEX[tuple(int(x) for x in (g8 @ R[i]))]] == ggam[i] for i in range(240))
say("gH(g8 a) == g_gamma'(a) on all 240:", ok)

Fv = [ipv(r, ln9.B_A) for r in R]
RA, RB = ln9.RA, ln9.RB
kA = lambda i: RA['labels'][i]['kind']
def kB(i):
    c = RB['labels'][i]['cls']; return 'matter' if c.startswith('matter') else c
def shares(g, ring):
    L = len(ring); gs = [g[i] for i in ring]; c = collections.Counter(gs)
    n0 = c[0]; nb = L - n0
    S = sum(gs)
    return dict(L=L, n=dict(sorted(c.items())), a=F(n0, L), w=F(nb, L), wp=F(c[1] + c[2], L), wm=F(c[-1] + c[-2], L),
                wpw=F(c[1] + 2 * c[2], L), wmw=F(c[-1] + 2 * c[-2], L), net=F(S, L), absg=F(sum(abs(x) for x in gs), L),
                g2=F(sum(x * x for x in gs), L), gs=gs)
def lnr(a, w):
    return None if (a == 0 or w == 0) else math.log(a / w)

# ---------------- 1. per ring, theta bit ----------------
say("\n=== 1. per ring, the E8 bit g = <W a, theta> ===")
rows = []
for ri, o in enumerate(rings):
    s = shares(gth, o); L = s['L']
    g30 = [s['gs'][t % L] for t in range(30)]
    A = sum(g30[1::2]); B = sum(g30[0::2]); f = Fv[o[0]]
    assert len({Fv[i] for i in o}) == 1 and A + B == -f and sum(g30) == -f
    row = dict(ring=ri, L=L, f=f, A=A, B=B, n=s['n'], alpha=s['a'], omega=s['w'], wp=s['wp'], wm=s['wm'],
               net=s['net'], speed=F(abs(f), 30), a_over_w=(s['a'] / s['w'] if s['w'] else None),
               ruler=(2 * s['w']) ** 2, lnaw=lnr(s['a'], s['w']), aw=s['a'] * s['w'], u=2 * s['w'] - 1,
               per_day_empty=30 * s['a'], per_day_bit=30 * s['w'],
               kindsA=dict(collections.Counter(kA(i) for i in o)), kindsB=dict(collections.Counter(kB(i) for i in o)),
               Y=F(f, 6), g2=s['g2'], absg=s['absg'])
    rows.append(row)
rows.sort(key=lambda r: (r['L'], r['f'], str(r['omega'])))
say(f"{'ring':>4} {'L':>2} {'f':>4} {'(A,B)':>9} {'n(-2..2)':>18} {'alpha':>6} {'omega':>6} {'w+':>5} {'w-':>5} {'net':>6} {'|f|/30':>6} {'a/w':>6} {'(2w)^2':>7} {'ln a/w':>7} {'a*w':>7} {'u':>6}")
for r in rows:
    n = [r['n'].get(k, 0) for k in (-2, -1, 0, 1, 2)]
    say(f"{r['ring']:>4} {r['L']:>2} {r['f']:>4} {str((r['A'], r['B'])):>9} {str(n):>18} {str(r['alpha']):>6} {str(r['omega']):>6} {str(r['wp']):>5} {str(r['wm']):>5} {str(r['net']):>6} {str(r['speed']):>6} {str(r['a_over_w']):>6} {str(r['ruler']):>7} {('%.4f' % r['lnaw']) if r['lnaw'] is not None else 'inf':>7} {str(r['aw']):>7} {str(r['u']):>6}")
say("kinds (A reading | B reading) per ring:")
for r in rows:
    say(f"  ring {r['ring']:>2} L={r['L']:>2} f={r['f']:>3}: A {r['kindsA']} | B {r['kindsB']}")
RES['rings'] = [{k: (str(v) if isinstance(v, F) else v) for k, v in r.items() if k != 'lnaw'} | {'lnaw': r['lnaw']} for r in rows]

# overall
say("\noverall over 240 roots, E8 bit: empty", gth.count(0), "carrying", 240 - gth.count(0),
    " sum|g| =", sum(abs(x) for x in gth), " sum g^2 =", sum(x * x for x in gth), " sum g =", sum(gth))
RES['overall'] = dict(empty=gth.count(0), carrying=240 - gth.count(0), sumabs=sum(abs(x) for x in gth), sumsq=sum(x * x for x in gth))
# E7 check: g = 0 <=> W a in theta-perp = E7 roots (nodes 1..7)
e7 = sum(1 for r in R if ipv(r, THETA) == 0)
say("roots orthogonal to theta (E7):", e7, "; roots of E8 with node-8 coefficient 0:", sum(1 for r in R if r[7] == 0))
# natural weightings
say("\nweightings: bit side vs empty side (even iff equal)")
W_OPTS = {}
for wn, w in (("plain", lambda g: 1), ("|g|", abs), ("g^2", lambda g: g * g)):
    for cart in ("none", "8 bit", "8 empty", "4+4"):
        bit = sum(w(x) for x in gth if x != 0); emp = sum(1 for x in gth if x == 0)
        if cart == "8 bit": bit += 8
        elif cart == "8 empty": emp += 8
        elif cart == "4+4": bit += 4; emp += 4
        W_OPTS[f"{wn}, Cartan {cart}"] = (bit, emp)
        say(f"  {wn:>6}, Cartan {cart:>8}: bit {bit:>4}  empty {emp:>4}  {'EVEN' if bit == emp else ('diff %d' % (emp - bit))}")
# mean of g^2 per root and a Born-like reading: share = mean g^2 / max g^2?  report mean g^2 only
say("mean g^2 per root:", F(sum(x * x for x in gth), 240), "  mean |g|:", F(sum(abs(x) for x in gth), 240),
    "  mean of ring shares (unweighted over 23 rings): omega =", sum(r['omega'] for r in rows) / 23, " by ring length:",
    sum(r['omega'] * r['L'] for r in rows) / 240)
RES['weightings'] = {k: list(v) for k, v in W_OPTS.items()}
# identity check sum_a <a,v>^2 = 60 <v,v>
say("identity sum_a <a,v>^2 = 60<v,v> for v = theta:", sum(ipv(r, THETA) ** 2 for r in R), "=", 60 * ipv(THETA, THETA),
    "; for v = b_A:", sum(f * f for f in Fv), "=", 60 * 30, "; marks of affine E8 squared:", sum(m * m for m in (1, 2, 3, 4, 5, 6, 4, 2, 3)))

# ---------------- 2. relations ----------------
say("\n=== 2. relations ===")
ok_net = all(r['net'] == -F(r['f'], 30) * 1 or r['net'] == F(r['f'], 30) * -1 for r in rows)
say("net signed bit per tick (sum g / L) = -f/30 on every ring:", ok_net)
wm_plain = [r['ring'] for r in rows if r['wp'] - r['wm'] != r['net']]
say("rings where plain omega_+ - omega_- != net (a +-2 root is there):", wm_plain, " their L:", [rows[[x['ring'] for x in rows].index(i)]['L'] for i in wm_plain])
say("A - B vs f:", [(r['ring'], r['A'] - r['B'], r['f']) for r in rows if r['A'] != r['B']][:8], "... rings with A != B:", sum(1 for r in rows if r['A'] != r['B']))
# is speed a function of the shares? group by (alpha, omega)
byshare = collections.defaultdict(set)
for r in rows: byshare[(r['alpha'], r['omega'])].add(abs(r['f']))
say("speed |f| as a function of (alpha, omega): classes with more than one |f|:", {str(k): sorted(v) for k, v in byshare.items() if len(v) > 1})
byf = collections.defaultdict(set)
for r in rows: byf[abs(r['f'])].add(r['omega'])
say("omega as a function of |f|: |f| with several omega:", {k: sorted(map(str, v)) for k, v in byf.items() if len(v) > 1})
byw = collections.defaultdict(set)
for r in rows: byw[(r['wp'], r['wm'])].add(abs(r['f']))
say("speed as a function of (omega_+, omega_-): classes with several |f|:", {str(k): sorted(v) for k, v in byw.items() if len(v) > 1})
KNOWN = {"2/9": F(2, 9), "1/3": F(1, 3), "2/3": F(2, 3), "3/8": F(3, 8), "7/30": F(7, 30), "1/2": F(1, 2)}
say("exact coincidences with known numbers (leads: matches of numbers, no mechanism unless stated):")
for r in rows:
    for qn in ("alpha", "omega", "wp", "wm", "net", "aw", "u", "speed", "a_over_w", "ruler"):
        v = r[qn]
        if v is None: continue
        for kn, kv in KNOWN.items():
            if abs(v) == kv: say(f"  ring {r['ring']} (L={r['L']}, f={r['f']}): |{qn}| = {kn}")
say("rings with omega = 1/3:", [r['ring'] for r in rows if r['omega'] == F(1, 3)], " omega = 2/3:", [r['ring'] for r in rows if r['omega'] == F(2, 3)],
    " omega = 1/2:", [r['ring'] for r in rows if r['omega'] == F(1, 2)], " alpha*omega = 2/9:", [r['ring'] for r in rows if r['aw'] == F(2, 9)])
say("omega > 1/2 (excess):", [(r['ring'], str(r['omega'])) for r in rows if r['omega'] > F(1, 2)])
say("omega < 1/2 (deficit):", [(r['ring'], str(r['omega'])) for r in rows if r['omega'] < F(1, 2)])
say("omega = 0 (all empty):", [r['ring'] for r in rows if r['omega'] == 0])

# ---------------- 3. other bits ----------------
say("\n=== 3. other bits ===")
say("E12's four ticks: gain is the same g for every j (CRY-1057), so each link's share is the table above; each tick carries its bit to its own link:",
    "per day a link receives |sum| = |f|, the other three links get 0 from that tick.")
RES['other'] = {}
for nm, g, rg in (("gamma' (E16 closing root, turn W)", ggam, rings), ("H0 with alpha_2 (hub-less turn)", gH, ringsH)):
    tot0 = g.count(0)
    say(f"\n-- {nm}: overall empty {tot0}, carrying {240 - tot0}, sum|g| {sum(abs(x) for x in g)}, sum g^2 {sum(x * x for x in g)}")
    rr = []
    for ri, o in enumerate(rg):
        s = shares(g, o)
        rr.append((s['L'], str(s['a']), str(s['w']), str(s['net']), dict(s['n'])))
    rr.sort()
    for x in rr: say("   L=%2d alpha=%-5s omega=%-5s net/tick=%-6s n=%s" % x)
    cw = collections.Counter((x[0], x[2]) for x in rr)
    RES['other'][nm] = dict(empty=tot0, rings=[list(map(str, x[:4])) for x in rr])
    say("   rings with omega 1/3:", sum(1 for x in rr if x[2] == '1/3'), " omega 2/3:", sum(1 for x in rr if x[2] == '2/3'),
        " omega 1/2:", sum(1 for x in rr if x[2] == '1/2'))
    if g is ggam:
        # gain = -2 T3 inside the still A4: check on Reading A labels
        say("   <W a,gamma'> == -2 T3 (RA labels) on", sum(1 for i in range(240) if g[i] == -2 * RA['labels'][i]['T3']), "of 240 roots")
# compare the theta-ring shares and the gamma' ring shares as multisets
mt = sorted((len(o), str(shares(gth, o)['w'])) for o in rings); mg = sorted((len(o), str(shares(ggam, o)['w'])) for o in rings)
mh = sorted((len(o), str(shares(gH, o)['w'])) for o in ringsH)
say("\nmultiset of (L, omega) the same for theta/W and gamma'/W:", mt == mg, "; theta/W and H0/alpha_2:", mt == mh, "; gamma'/W and H0/alpha_2:", mg == mh)
RES['multiset_equal'] = dict(theta_gamma=mt == mg, theta_H=mt == mh, gamma_H=mg == mh)

# ---------------- 4. excess and matter ----------------
say("\n=== 4. excess u = 2 omega - 1 on matter ===")
ringof = {}; 
for ri, o in enumerate(rings):
    for i in o: ringof[i] = ri
rowof = {r['ring']: r for r in rows}
uring = lambda i: rowof[ringof[i]]['u']
uinst = lambda i: (1 if gth[i] != 0 else -1)
RES['matter'] = {}
sx = []
for key, lst in sorted(RA['sixteens'].items()):
    sx.append((sum(uring(i) for i in lst), sum(uinst(i) for i in lst), sum(abs(gth[i]) for i in lst), sum(gth[i] for i in lst)))
say("Reading A: 20 sixteens (k, j): sum of ring excess:", sorted(set(map(str, (x[0] for x in sx)))), "; sum of own-tick excess (+1 carrying, -1 empty):",
    sorted(set(x[1] for x in sx)), "; sum |g|:", sorted(set(x[2] for x in sx)), "; sum g:", sorted(set(x[3] for x in sx)))
allA = sorted(set(i for l in RA['sixteens'].values() for i in l))
say("Reading A: all matter (", len(allA), "roots ) ring-excess", sum(uring(i) for i in allA), " own-tick excess", sum(uinst(i) for i in allA), " sum g", sum(gth[i] for i in allA))
# Reading B: matter copies
cp = collections.defaultdict(list)
for i in range(240):
    c = RB['labels'][i]['cls']
    m = re.search(r"\[(-?\d+)\]", c)
    if c.startswith('matter') and m: cp[int(m.group(1))].append(i)
for c in sorted(cp):
    l = cp[c]
    say(f"Reading B copy {c:>2}: n={len(l)} ring-excess {sum(uring(i) for i in l)} own-tick excess {sum(uinst(i) for i in l)} sum g {sum(gth[i] for i in l)} sum|g| {sum(abs(gth[i]) for i in l)}")
allB = [i for c in cp for i in cp[c]]
say("Reading B: all matter (", len(allB), ") ring-excess", sum(uring(i) for i in allB), " own-tick excess", sum(uinst(i) for i in allB))
say("whole E8: ring-excess", sum(uring(i) for i in range(240)), " own-tick excess", sum(uinst(i) for i in range(240)))
# excess by label kind in Reading A and its relation with Y^2 / |f|
say("Reading A, by kind: roots, mean own-tick bit share, mean ring omega, mean Y^2")
kk = collections.defaultdict(list)
for i in range(240): kk[kA(i)].append(i)
for k, l in sorted(kk.items()):
    say(f"   {k:>13}: n={len(l):>2} bit share {F(sum(1 for i in l if gth[i] != 0), len(l))}  ring omega {sum(rowof[ringof[i]]['omega'] for i in l) / len(l)}  mean Y^2 {sum(RA['labels'][i]['Y'] ** 2 for i in l) / len(l)}")
    RES['matter'][k] = dict(n=len(l), bitshare=str(F(sum(1 for i in l if gth[i] != 0), len(l))))
# correlation test: ring excess vs f^2 (exact: is u linear in f^2? least squares residual)
xs = [float(r['f']) ** 2 for r in rows]; ys = [float(r['u']) for r in rows]
cc = np.corrcoef(xs, ys)[0, 1]
say("correlation of ring excess u with f^2 over 23 rings:", round(float(cc), 4), "; with |f|:", round(float(np.corrcoef([abs(r['f']) for r in rows], ys)[0, 1]), 4), "; with L:", round(float(np.corrcoef([r['L'] for r in rows], ys)[0, 1]), 4))
# ---------------- 5. temperature ----------------
say("\n=== 5. temperature 1/T = ln(alpha/omega) ===")
say("rings at omega=1/3 (e^{-1/T}=1/2):", [r['ring'] for r in rows if r['omega'] == F(1, 3)])
pos = [r['ring'] for r in rows if r['lnaw'] is not None and r['lnaw'] > 0]; neg = [r['ring'] for r in rows if r['lnaw'] is not None and r['lnaw'] < 0]
zer = [r['ring'] for r in rows if r['lnaw'] == 0]; inf = [r['ring'] for r in rows if r['lnaw'] is None]
say("1/T > 0 (omega<alpha):", len(pos), " 1/T < 0 (omega>alpha):", len(neg), " 1/T = 0:", len(zer), " undefined (alpha or omega = 0):", len(inf))
say("whole E8: alpha/omega =", F(126, 114), " ln =", round(math.log(126 / 114), 5), " omega =", F(114, 240), " 1/T = ln(21/19); omega at 1/3 would be 80 of 240")
json.dump(RES, open("<local-path>", "w"), indent=1, default=str)
open("<local-path>", "w").write("\n".join(OUT) + "\n")
