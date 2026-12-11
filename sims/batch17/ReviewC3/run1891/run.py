import sys; sys.dont_write_bytecode = True
"""Run 1891: three statements on the thermodynamics chapter, made exact.
S1 the three 'one assumption' places; S2 no erasure and the arrow; S3 the two entropies and heat death.
Standalone (sympy, stdlib). Writes results.json next to itself. Code for E8/Mt/M9 copied from Physics/Stack/Turn.lean."""
import json, math, os, random, itertools
from collections import Counter, defaultdict
from math import comb, log
import sympy as sp

OUT = {}
def P(*a): print(*a)

# ============================ S1 ==============================
P("=== S1 ===")
u, M, rho, x, w = sp.symbols('u M rho x omega', positive=True)
al, om = (1-u)/2, (1+u)/2              # shares, alpha+omega=1, u=M/(2 rho)
N = sp.simplify(al/om); psi2 = sp.simplify((2*om)**2)
P("N =", N, " psi^2 =", psi2)
uu = M/(2*rho)
Nr = N.subs(u, uu); psir = psi2.subs(u, uu)
R = rho*sp.sqrt(psir)                    # areal radius rho*psi^2 (psi^2 = (1+u)^2 -> R = rho (1+u)^2)
R = sp.simplify(rho*psir)
a = sp.simplify(sp.diff(Nr, rho)/(Nr*psir))          # proper acceleration of a body at rest (g = diag(-N^2, psi^4))
Na = sp.simplify(Nr*a)
P("a =", sp.factor(a), "; N a =", sp.factor(Na), "; M/R^2 =", sp.simplify(M/R**2), " equal:", sp.simplify(Na-M/R**2)==0)
kappa = sp.limit(Na, rho, M/2, '+'); P("kappa = lim N a =", kappa)
OUT['S1_kappa'] = str(kappa)
# regularity of Euclidean section at the limit: N ~ kappa s, s proper distance from the limit sphere
s = sp.integrate(psir, (rho, M/2, rho)); s = sp.simplify(s)
P("N/s limit at sphere:", sp.limit(Nr/s, rho, M/2, '+'))
# A1: Tolman. T_loc = Tinf/N  <=>  d ln T/ds = -a (no flow). exact check
Tinf = sp.symbols('T_inf', positive=True)
Tloc = Tinf/Nr
P("d ln T_loc/ds + a =", sp.simplify(sp.diff(sp.log(Tloc), rho)/psir + a), "(0 means T N = const is 'grad ln T = -a')")
# conversely grad ln T = -a  => T N = const  (integrate): d ln(T N)/ds = 0
# A3: T_inf = kappa/(2 pi)  <=> lim T_loc/a = 1/(2 pi); and T_loc/a at finite R:
T_H = kappa/(2*sp.pi)
ratio = sp.simplify((T_H/Nr)/a)
P("T_loc/a with T_inf = kappa/2pi:", sp.factor(ratio), " = (1/2pi) (R/2M)^2:", sp.simplify(ratio - (R/(2*M))**2/(2*sp.pi))==0,
  " limit at sphere:", sp.limit(ratio, rho, M/2, '+'))
OUT['S1_Unruh_everywhere_fails'] = "T_loc/a = (1/2pi)(R/2M)^2, equals 1/2pi only at R=2M"
# Tolman vs 'T=a/2pi everywhere': T N = N a/2pi non-constant
P("N a/(2pi) varies, 1/(4M)-N a =", sp.simplify(1/(4*M)-Na))
# two weights (WAL-015): exp(-f N) [walker crowd, Tinf=1, f local energy] vs N^q (tick crowd), per bit f=1
Nv = sp.symbols('N', positive=True)
sol = sp.nsolve(sp.exp(-Nv) - Nv, Nv, 0.5)
P("exp(-N)=N at N =", sol, " = Lambert W(1) =", sp.N(sp.LambertW(1)))
OUT['S1_two_weights_meet_at_N'] = float(sol)
# first order near flat space: ln(1/N) vs 1/N-1 vs 1-N
ser1 = sp.series(sp.log(1/N), u, 0, 4); ser2 = sp.series(1/N-1, u, 0, 4)
P("ln(1/N) =", ser1, "; 1/N - 1 =", ser2)
# T_c sign
P("1/T_c = ln N = -2 artanh u:", abs(float((sp.log(N)+2*sp.atanh(u)).subs(u,sp.Rational(3,10))))<1e-12)
# tick crowd identity: B H(omega) = Q ln N - B ln alpha  (S = E/T + ln Z), exact
wv = sp.symbols('w', positive=True)
Hb = -wv*sp.log(wv)-(1-wv)*sp.log(1-wv)
P("H(w) - [w ln((1-w)/w) - ln(1-w)] =", sp.simplify(sp.expand_log(Hb-(wv*sp.log((1-wv)/wv)-sp.log(1-wv)), force=True)))
# crowd's one-bit factor equals Tolman's ratio: Theta/Theta_inf = exp(-1/T_c)
P("exp(-1/T_c) - Theta/Theta_inf =", sp.simplify(sp.exp(-sp.log(N)) - 1/N))

# ============================ E8 machinery ==============================
C8 = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]]
def refl(i, v):
    c = sum(C8[i][j]*v[j] for j in range(8)); v = list(v); v[i] -= c; return tuple(v)
def turn(v):
    for i in range(8): v = refl(i, v)
    return v
roots = set(); fr = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
roots |= set(fr)
while fr:
    nf = []
    for v in fr:
        for i in range(8):
            r = refl(i, v)
            if r not in roots: roots.add(r); nf.append(r)
    fr = nf
roots = sorted(roots); assert len(roots) == 240
Mt = [[-1,0,1,0,0,0,0,0],[0,-1,0,1,0,0,0,0],[-1,0,0,1,0,0,0,0],[-1,-1,0,1,1,0,0,0],[-1,-1,0,1,0,1,0,0],[-1,-1,0,1,0,0,1,0],[-1,-1,0,1,0,0,0,1],[-1,-1,0,1,0,0,0,0]]
mv = lambda v: tuple(sum(Mt[i][j]*v[j] for j in range(8)) for i in range(8))
assert all(mv(r) == turn(r) for r in roots), "Mt != product of mirrors"
M9 = [[-1,0,1,0,0,0,0,0,0],[0,-1,0,1,0,0,0,0,0],[-1,0,0,1,0,0,0,0,0],[-1,-1,0,1,1,0,0,0,0],[-1,-1,0,1,0,1,0,0,0],[-1,-1,0,1,0,0,1,0,0],[-1,-1,0,1,0,0,0,1,0],[-1,-1,0,1,0,0,0,0,1],[-1,-1,0,1,0,0,0,0,0]]
marks = (2,3,4,6,5,4,3,2)
def ofPair(w, n): return tuple(w[i]+marks[i]*n for i in range(8)) + (n,)
def wOf(v): return tuple(v[i]-marks[i]*v[8] for i in range(8))
mv9 = lambda v: tuple(sum(M9[i][j]*v[j] for j in range(9)) for i in range(9))
cbeta = (-2,-3,-2,1,1,1,1,1)
f = {r: sum(r[i]*cbeta[i] for i in range(8)) for r in roots}     # day's reading <alpha,beta>
g = {r: r[3]-r[0]-r[1] for r in roots}                           # level change per tick (derived below, checked)
# The E9 step acts on the E8 part by T = wOf o step9 o ofPair (the affine mirror changes it relative to the E8 turn Mt)
mvE8 = mv
T9 = {}
for r in roots:
    ws = set()
    for n in (-2, 0, 3):
        v = mv9(ofPair(r, n)); ws.add(wOf(v)); assert v[8] - n == g[r]
    assert len(ws) == 1; T9[r] = ws.pop()
assert set(T9.values()) == set(roots)
mv = lambda r: T9[r]       # from here the tick is the stack's step on the E8 part
print("E9 step on E8 part differs from E8 turn Mt on", sum(1 for r in roots if T9[r] != mvE8(r)), "of 240 roots")
P("=== S2 ===")
# orbits of the tick
seen = {}; rings = []
for r in roots:
    if r in seen: continue
    o = [r]; y = mv(r)
    while y != r: o.append(y); y = mv(y)
    for z in o: seen[z] = len(rings)
    rings.append(o)
P("tick orbits (lengths):", sorted(len(o) for o in rings), " bijection of 240:", len({mv(r) for r in roots}) == 240,
  " order 30:", all(len(o) in (1,2,3,5,6,10,15,30) for o in rings) and math.lcm(*[len(o) for o in rings]) == 30)
# day reading f conserved along rings; sum of g over 30 steps = f
def day_sum(r):
    s = 0; y = r
    for _ in range(30): s += g[y]; y = mv(y)
    return s
assert all(day_sum(r) == f[r] for r in roots)
assert all(f[mv(r)] == f[r] for r in roots)
cnt = Counter(f.values()); P("f distribution:", sorted(cnt.items()), "  f=0:", cnt[0], " f!=0:", 240-cnt[0])
OUT['f_distribution'] = {str(k): v for k, v in sorted(cnt.items())}
# level sequence per root, monotonicity per tick
def gseq(r, T):
    out = []; y = r
    for _ in range(T): out.append(g[y]); y = mv(y)
    return out
mono_up = [r for r in roots if all(v >= 0 for v in gseq(r, 30))]
mono_dn = [r for r in roots if all(v <= 0 for v in gseq(r, 30))]
P("roots whose level never decreases within the day:", len(mono_up), " never increases:", len(mono_dn), " both (g==0 all day):", len(set(mono_up)&set(mono_dn)))
# of f!=0 roots: how many have level non-monotone within the day?
nonmono = [r for r in roots if f[r] != 0 and not (r in mono_up or r in mono_dn)]
P("f!=0 roots with a level that goes both up and down inside a day:", len(nonmono))
OUT['level_monotone_per_tick'] = dict(up=len(mono_up), down=len(mono_dn), nonmonotone_with_f_nonzero=len(nonmono))
# bit-carrying ticks: g != 0; Q after t ticks, per ring, and over all roots
def Qt(r, t): return sum(1 for v in gseq(r, t) if v != 0)
tot = {t: sum(Qt(r, t) for r in roots) for t in (1, 2, 5, 10, 30, 60)}
P("sum over roots of bit-carrying ticks after t ticks (t: total, share of 240 t):", {t: (tot[t], round(tot[t]/(240*t), 6)) for t in tot})
omega_all = sum(1 for r in roots if g[r] != 0)
P("omega = share of roots with g!=0:", omega_all, "/240 =", omega_all/240, " alpha =", (240-omega_all)/240)
OUT['omega_roots'] = f"{omega_all}/240"
Qmono = all(Qt(r, t+1) >= Qt(r, t) for r in roots for t in range(60))
Qexact = all(Qt(r, 30*k) == k*Qt(r, 30) for r in roots for k in (1, 2))
P("Q_t nondecreasing for all roots, t<=60:", Qmono, "; Q_{30k} = k Q_30 (exact omega x time per day):", Qexact)
# fraction check: ring mean omega (per ring) vs share
ringom = Counter(); 
for o in rings: ringom[sum(1 for z in o if g[z] != 0)/len(o)] += len(o)
P("ring omega values (value: roots):", dict(ringom))
# gross vs net: |f|/30 <= mean |g|
gross = {r: sum(abs(v) for v in gseq(r, 30))/30 for r in roots}
P("net |f|/30 <= gross mean|g|; equality roots:", sum(1 for r in roots if abs(f[r])/30 == gross[r]), "of 240; (f=0 roots gross>0 on", sum(1 for r in roots if f[r]==0 and gross[r]>0), "of 28)")
# state function: Phi = level + psi(r) rising by f/30 each tick; sgn(f)*Phi nondecreasing
from fractions import Fraction
Phi_ok = True
for o in rings:
    p = len(o); S = sum(g[z] for z in o); assert Fraction(S, p) == Fraction(f[o[0]], 30)
    psi = [Fraction(0)]
    for j in range(p-1): psi.append(psi[-1] + Fraction(f[o[0]], 30) - g[o[j]])
    # check closes
    assert psi[-1] + Fraction(f[o[0]], 30) - g[o[p-1]] == 0
P("exists Phi(r, level) = level + psi(r) with exactly +f/30 per tick on every ring (closing checked):", Phi_ok)
P("no state function can rise on the 28 f=0 roots: their (r, level) orbit is periodic (returns within the ring length):",
  all(sum(g[z] for z in o) == 0 for o in rings if f[o[0]] == 0))
# ---- (b) two-sided model: system = walker on E8 tick, wall = append-only record of bit-carrying ticks
def ent(classes):
    n = sum(classes); return -sum(c/n*math.log(c/n) for c in classes)
def tape_stats(S, T, recfun):
    tapes = {r: () for r in S}; y = {r: r for r in S}; res = []; prev_part = None; refines = True
    for t in range(0, T+1):
        parts = defaultdict(list)
        for r in S: parts[tapes[r]].append(r)
        sizes = [len(v) for v in parts.values()]
        key = frozenset(frozenset(v) for v in parts.values())
        if prev_part is not None:
            # refinement: each new class inside an old class
            old = {r: i for i, c in enumerate(prev_part) for r in c}
            refines &= all(len({old[r] for r in c}) == 1 for c in key)
        prev_part = list(key)
        Sw = ent(sizes)
        # system marginal at time t: uniform on image of S under Mt^t (bijection) -> ln|S| for closed S
        img = {y[r] for r in S}
        Ssys = math.log(len(img)); Sjoint = math.log(len(S))      # joint (r_t, tape_t) injective in r_0
        # joint distinct count
        joint = len({(y[r], tapes[r]) for r in S})
        res.append(dict(t=t, classes=len(sizes), S_wall=Sw, S_sys=Ssys, S_joint=Sjoint, joint_states=joint,
                        S_sys_given_wall=Sjoint-Sw, I=Ssys+Sw-Sjoint))
        for r in S:
            tapes[r] = tapes[r] + (recfun(y[r]),); y[r] = mv(y[r])
    return res, refines
bitrec = lambda r: 1 if g[r] != 0 else 0
valrec = lambda r: g[r]
for name, S in (("all240", roots), ("one ring of 30 with f!=0", next(o for o in rings if len(o) == 30 and f[o[0]] != 0)), ("the 28 f=0 roots", [r for r in roots if f[r] == 0])):
    for rn, rf in (("record=bit carried", bitrec), ("record=signed level step", valrec)):
        res, refines = tape_stats(S, 60, rf)
        mono = all(res[i+1]['S_wall'] >= res[i]['S_wall']-1e-12 for i in range(60))
        sat = next((r['t'] for r in res if abs(r['S_wall'] - math.log(len(S))) < 1e-12), None)
        P(f"[{name}; {rn}] |S|={len(S)} refinement each tick={refines} S_wall nondecreasing={mono}; S_wall at t=0,1,2,5,10,30,60:",
          [round(res[t]['S_wall'], 4) for t in (0,1,2,5,10,30,60)], " ln|S|=", round(math.log(len(S)),4),
          " first t with S_wall=ln|S| (record fully separates):", sat,
          " S_joint const:", len({round(r['S_joint'],12) for r in res}) == 1, " joint states = |S| always:", all(r['joint_states'] == len(S) for r in res))
        OUT[f"S2b {name} {rn}"] = dict(refines=refines, S_wall_nondecreasing=mono, saturates_at_t=sat, S_wall={t: res[t]['S_wall'] for t in (0,1,2,3,4,5,6,8,10,15,20,30,45,60)}, ln_S=math.log(len(S)))
# random check of the general theorem (append-only record, injective joint step): H(record) never decreases
random.seed(1); bad = 0
for trial in range(300):
    n = random.randint(2, 9); sig = list(range(n)); random.shuffle(sig); e = [random.randint(0, 2) for _ in range(n)]
    pr = [random.random() for _ in range(n)]; z = sum(pr); pr = [p/z for p in pr]
    prev = 0.0; st = list(range(n)); tp = [() for _ in range(n)]
    for t in range(12):
        d = defaultdict(float)
        for i in range(n): d[tp[i]] += pr[i]
        H = -sum(v*log(v) for v in d.values() if v > 0)
        if H < prev-1e-12: bad += 1
        prev = H
        tp = [tp[i] + (e[st[i]],) for i in range(n)]; st = [sig[s_] for s_ in st]
P("random append-only models (300): decreases of record entropy:", bad)
OUT['S2_random_check_violations'] = bad
# trivial entries: constant entry gives H=0 forever (no strict increase without dependence on the system)
P("constant record entry: H(record)=0 at all t (no increase): by definition one class.")

# ============================ S3 ==============================
P("=== S3 ===")
def lnC(B, Q): return math.log(comb(B, Q))
rows = []
for B in (30, 120):
    print(f"B={B}: Q, omega, s1=lnC(B,Q), s2=Q (marks, nats = Q ln2 -> {math.log(2):.3f} per mark), 1/T_c=ln((B-Q)/Q), B H(omega), s1 - Q/T_c, -B ln alpha (=lnZ), surprisal -ln P(Q)=B ln2 - s1")
    for Q in sorted(set([B//2, B//2+1, int(0.6*B), int(2*B/3), int(0.75*B), int(0.9*B), B-2, B-1, B])):
        s1 = lnC(B, Q); wq = Q/B; 
        if Q < B:
            invT = math.log((B-Q)/Q); BH = -(Q*math.log(wq)+(B-Q)*math.log(1-wq)); lnZ = -B*math.log(1-wq)
            print(f"  Q={Q:4d} w={wq:.3f} s1={s1:9.4f} s2={Q:4d} 1/Tc={invT:8.4f} BH={BH:9.4f} s1-Q/Tc={s1-Q*invT:9.4f}  BH-Q/Tc={BH-Q*invT:9.4f} lnZ={lnZ:9.4f} surprisal={B*math.log(2)-s1:8.4f}")
        else:
            print(f"  Q={Q:4d} w=1.000 s1={s1:9.4f} s2={Q:4d} 1/Tc=-inf  BH=0 surprisal={B*math.log(2)-s1:8.4f}")
# exact identities (sympy): chain rule and Legendre
Bs, Qs = sp.symbols('B Q', positive=True)
P("Legendre: B H(Q/B) = Q ln((B-Q)/Q) - B ln((B-Q)/B): diff =", sp.simplify(sp.expand_log(Bs*Hb.subs(wv, Qs/Bs) - (Qs*sp.log((Bs-Qs)/Qs) - Bs*sp.log((Bs-Qs)/Bs)), force=True)))
P("d s1/dQ = ln((B-Q)/(Q+1)) (exact for whole counts: C(B,Q+1)/C(B,Q) = (B-Q)/(Q+1)); i.e. 1/T_c up to the +1")
# sum rules: is s1 + k*Q constant? no; show s1+Q ln? range for B=30
tab = [lnC(30, Q) + Q*math.log(2) for Q in range(15, 31)]
P("s1+Q ln2 for B=30, Q=15..30:", [round(t, 3) for t in tab], "(not constant)")
# bounds (checked numerically): B H - 1/2 ln(2 pi B w a) <= lnC <= B H, B<=300
viol = 0
for B in range(2, 301):
    for Q in range(1, B):
        wq = Q/B; BH = -(Q*math.log(wq)+(B-Q)*math.log(1-wq)); s1 = lnC(B, Q)
        if not (BH - 0.5*math.log(8*B*wq*(1-wq)) - 1e-9 <= s1 <= BH + 1e-12): viol += 1
P("Stirling bracket B H - 1/2 ln(8 B w alpha) <= lnC <= B H violations (B<=300):", viol)
OUT['S3_bracket_violations'] = viol
# the shell (calc 5): place with m empty ticks of B: x - M/2 = M m/(B-2m); areal radius R=x(1+M/2x)^2; entropy ln C(B,m)
Msym = sp.symbols('M', positive=True); msym, Bsym = sp.symbols('m B', positive=True)
xm = Msym/2*Bsym/(Bsym-2*msym)*0 + Msym/2 + Msym*msym/(Bsym-2*msym)
Rm = sp.simplify(xm*(1+Msym/(2*xm))**2)
P("x_m =", sp.simplify(xm), " R_m/(2M) =", sp.simplify(Rm/(2*Msym)), "; A_m = 4 pi R_m^2 / 16 pi M^2 =", sp.simplify((Rm/(2*Msym))**2))
P("R_m/M is independent of M:", sp.simplify(sp.diff(Rm/Msym, Msym)) == 0, " -> S_shell/A at fixed B is independent of M iff places per area is; coefficient needs places per area (not given by the counts)")
for B in (30, 120, 1000):
    # entropy per place in layer m and the layer's relative area excess over 16 pi M^2
    lay = [(m, round(lnC(B, m), 3), float((Rm/(2*Msym)).subs({msym: m, Bsym: B}) ** 2 - 1)) for m in (1, 2, 3, 5)]
    P(f"B={B}: (m, ln C(B,m), A_m/A_sphere - 1):", lay)
# the 23 rings of the stack's tick over one day (B=30 ticks): the two counts per ring
P("ring table over a day (length p, f, Q/30, N=(30-Q)/Q, s1=lnC(30,Q), s2=Q, 1/Tc):")
ringrows = []
for o in sorted(rings, key=lambda o: (Qt(o[0], 30), len(o))):
    Q30 = Qt(o[0], 30); s1v = lnC(30, Q30); invT = math.log((30-Q30)/Q30) if Q30 < 30 else float('-inf')
    ringrows.append((len(o), f[o[0]], Q30, s1v, invT)); P("  ", (len(o), f[o[0]], Q30, round(s1v, 3), round(invT, 4) if Q30 < 30 else '-inf'), "roots", len(o))
P("ring with every tick carrying a bit (alpha=0 over the day):", [(len(o), [g[z] for z in o], f[o[0]]) for o in rings if all(g[z] != 0 for z in o)])
OUT['S3_rings'] = ringrows
# the heat death clash in one line
B = 30
P("Q=B: s1 = ln C(B,B) =", lnC(B, B), " (one arrangement); s2 = B max; Q=B/2: s1 =", round(lnC(B, 15), 4), " B ln2 =", round(B*math.log(2), 4))

# ============================ ADDITION (a)-(d) ==============================
P("=== ADDITION (a): the two weights ===")
Nn = sp.symbols('Nn', positive=True); fq = sp.symbols('fq', positive=True)
# (i) exp(-f/T), T = omega/alpha = 1/N : weight exp(-f N)  [WAL-013/015]; relative to flat space (N=1): exp(-f (N-1))
# (ii) ratio of ways, q bits added: N^q = exp(q ln N) [WAL-015; exact C(B,Q+q)/C(B,Q) -> N^q for large counts, CRY-870 bounds]
P("(ii) N^q - exp(q ln N) =", sp.simplify(Nn**fq - sp.exp(fq*sp.log(Nn))), " (one weight, two notations)")
P("(i) relative to flat space exp(-f(N-1)) vs (ii) exp(-q ln N) [removing q bits, CRY-858 sign]; with f = q the exponents are (N-1) and ln N:")
P("   series of ln N - (N-1) at N=1:", sp.series(sp.log(Nn) - (Nn-1), Nn, 1, 4))
P("   exact: (i) = (ii) only if -N f = q ln N (as written in WAL-015); f=q gives N = W(1) =", float(sp.LambertW(1)))
# exact whole-count ratio C(B,Q+1)/C(B,Q) = (B-Q)/(Q+1) = N q/(q+1) (WAL-212): ln of it is additive per bit
P("   WAL-212 exact: C(B,Q+1)/C(B,Q) = (B-Q)/(Q+1) = N * Q/(Q+1) with N=(B-Q)/Q: yes (sympy):", sp.simplify((Bs-Qs)/(Qs+1) - ((Bs-Qs)/Qs)*Qs/(Qs+1)) == 0)
# storey statistics: frame crowd Z(beta) = sum_r exp(-beta f(r)) : weight is exp of the ADDITIVE level f (CRY-922)
def Zf(b): return sum(math.exp(-b*f[r]) for r in roots)
bb = sp.symbols('beta')
Zs = 28 + 60*sp.cosh(bb) + 60*sp.cosh(2*bb) + 40*sp.cosh(3*bb) + 30*sp.cosh(4*bb) + 12*sp.cosh(5*bb) + 10*sp.cosh(6*bb)
P("frame crowd Z(beta) matches CRY-922's cosh form at beta=0.37:", abs(Zf(0.37) - float(Zs.subs(bb, 0.37))) < 1e-9)
b_c = math.log(21/19)
P("at the tick crowd's own beta = ln N_bg = ln(21/19) =", b_c, ": <f> = 0 by the +-f symmetry; <f^2> =", sum(f[r]**2*math.exp(-b_c*f[r]) for r in roots)/Zf(b_c))
OUT['add_a'] = dict(weights_meet_at=float(sol), omega_constant=float(sp.LambertW(1)))
P("=== ADDITION (b): the stack's direction ===")
# (b1) candidates
net_up = [r for r in roots if f[r] > 0]; net_dn = [r for r in roots if f[r] < 0]
P("labels by direction: f>0 (level climbs):", len(net_up), " f<0 (falls):", len(net_dn), " f=0 (returns):", 240-len(net_up)-len(net_dn))
P("antipode r -> -r: T9 linear so T9(-r) = -T9(r) and g(-r) = -g(r), f(-r) = -f(r):",
  all(T9[tuple(-z for z in r)] == tuple(-z for z in T9[r]) for r in roots), all(g[tuple(-z for z in r)] == -g[r] for r in roots), all(f[tuple(-z for z in r)] == -f[r] for r in roots))
# (b2) reversing isometries c with c T c^-1 = T^-1; which negate f?
import sympy as sp2
Tm = sp.Matrix(8, 8, lambda i, j: 0)
# matrix of T9 on root coordinates: columns = images of the simple roots
simple = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
Tm = sp.Matrix([[T9[simple[j]][i] for j in range(8)] for i in range(8)])
assert all(tuple(Tm*sp.Matrix(r)) == T9[r] for r in roots)
Tinv = Tm.inv()
rootset = set(roots); found = []
# cyclic vector
v0 = None
for r in roots:
    Bm = sp.Matrix.hstack(*[ (Tm**k)*sp.Matrix(r) for k in range(8)])
    if Bm.det() != 0: v0 = r; break
Bm = sp.Matrix.hstack(*[(Tm**k)*sp.Matrix(v0) for k in range(8)]); Bi = Bm.inv()
for uimg in roots:
    Ub = sp.Matrix.hstack(*[(Tinv**k)*sp.Matrix(uimg) for k in range(8)])
    c = Ub*Bi
    if any(e.q != 1 for e in c): continue
    if all(tuple(c*sp.Matrix(r)) in rootset for r in roots) and (c*Tm*c.inv() == Tinv):
        found.append(c)
P("isometries c of the 240 roots with c T c^-1 = T^-1 (cyclic-vector search over 240 images):", len(found))
neg = []; same = []
for c in found:
    fm = all(f[tuple(c*sp.Matrix(r))] == -f[r] for r in roots)
    gm = all(g[tuple(c*sp.Matrix(r))] == -g[r] for r in roots)
    (neg if fm else same).append((c, gm))
P("  of these: with f(c r) = -f(r):", len(neg), "; with f(c r) = +f(r):", len(same), "; among the f-negating ones, g(c s) = -g(s) for all s:", sum(1 for c, gm in neg if gm))
OUT['add_b'] = dict(reversing_isometries=len(found), f_negating=len(neg), g_negating=sum(1 for c, gm in neg if gm), f_positive=len(same))
# if c exists: image level run forward equals original level run backward
if neg:
    c = neg[0][0]
    ok = True
    for r in roots:
        cr = tuple(c*sp.Matrix(r)); lev_c = 0; y = cr; lev_o = 0; z = r
        for k in range(1, 61):
            lev_c += g[y]; y = mv(y)                    # image forward k ticks
            z_back = r
            # original run backward k ticks: level change = - sum_{j=1..k} g(T^-j r)
        # compute original backward sums
        inv = {v: k_ for k_, v in T9.items()}
        z = r; lev_o = 0; y = cr; lev_c = 0
        for k in range(1, 61):
            z = inv[z]; lev_o -= g[z]
            lev_c += g[y]; y = mv(y)
            if lev_c != lev_o: ok = False
    P("image of c: level after k forward ticks == original's level after k backward ticks (k<=60, all 240):", ok)
    OUT['add_b']['image_equals_original_backward'] = ok
# (b3) what goes up for all labels: tallies on one day
Qday = {r: Qt(r, 30) for r in roots}; grossd = {r: sum(abs(v) for v in gseq(r, 30)) for r in roots}
P("per day: frames written = 1 for every root; ticks carrying a bit Q_30 range:", min(Qday.values()), "..", max(Qday.values()), " (>=1 for every root:", min(Qday.values()) >= 1, ")",
  " gross level moved sum|g| range:", min(grossd.values()), "..", max(grossd.values()))
# |level| non-monotone example
ex = next(r for r in roots if f[r] != 0 and len(set(1 if v > 0 else -1 for v in gseq(r, 30) if v != 0)) == 2)
lv = [0]
for v in gseq(ex, 30): lv.append(lv[-1] + v)
P("example root with f != 0:", ex, " f =", f[ex], " level over first 12 ticks:", lv[:13], " (|level| goes up and down)")
# monotone state function for all: Phi_signed = sgn(f)(level+psi) rises |f|/30 per tick, constant for 28 roots; Q_k (count) is not a function of (r, level)
fstates = {}
for r in roots:
    fstates.setdefault(day_sum(r) == 0, []).append(r)
P("state function sgn(f)*Phi: strictly up |f|/30 per tick for 212 roots, flat for 28: sums |f|/30 over roots =", sum(abs(f[r]) for r in roots)/30)
# Q is not a function of (r, level): two histories reaching the same (r, level) with different Q
hist = defaultdict(set)
for r0 in roots:
    for n0 in (0,):
        y = r0; lev = n0; q = 0
        for k in range(0, 61):
            hist[(y, lev)].add((q)); 
            q += 1 if g[y] != 0 else 0; lev += g[y]; y = mv(y)
amb = sum(1 for k_, v in hist.items() if len(v) > 1)
P("(root, level) states reached with two different bit-counts Q (so Q is not a state function; it needs the record):", amb, "of", len(hist))
OUT['add_b']['Q_ambiguous_states'] = amb

P("=== ADDITION (c): storey by storey ===")
def cartan_E(n):
    Cn = [[0]*n for _ in range(n)]
    for i in range(n): Cn[i][i] = 2
    edges = [(0, 2), (1, 3), (2, 3)] + [(i, i+1) for i in range(3, n-1)]
    for i, j in edges: Cn[i][j] = Cn[j][i] = -1
    return Cn
def coxeter(n):
    Cn = cartan_E(n); Mx = sp.eye(n)
    for i in range(n):
        S = sp.eye(n)
        for j in range(n): S[i, j] -= Cn[i][j]
        Mx = S*Mx
    return Mx
import numpy as np
tab_c = {}
for n in (8, 9, 10, 11, 12, 13, 14):
    Cx = coxeter(n); ev = np.linalg.eigvals(np.array(Cx.tolist(), dtype=float)); mx = max(abs(ev))
    dev = max(abs(abs(ev)-1))
    row = dict(n=n, max_abs_eig=float(mx), ln=float(np.log(mx)))
    if n == 9:
        Nl = Cx - sp.eye(9); row['jordan'] = f"rank(M-1)={Nl.rank()}, rank((M-1)^2)={(Nl**2).rank()}, eig(1) alg mult={sum(1 for e in ev if abs(e-1)<1e-6)}"
    if n == 8:
        row['orders'] = [int(Cx.pow(k) == sp.eye(8)) for k in (30,)]
    tab_c[n] = row
    P(row)
# the stack's turn: M9^30 = identity + delta cc (translation by f)
M9s = sp.Matrix(M9); P("M9^30 - I has rank", (M9s**30 - sp.eye(9)).rank(), " ((M9^30-I)^2 = 0:", (M9s**30 - sp.eye(9))**2 == sp.zeros(9, 9), ") : a translation, additive")
OUT['add_c'] = tab_c
# logarithm relation: rho^t -> additive rapidity t ln rho ; clock N -> ln N additive in the crowd: formal identity
P("ln of the multiplicative per-turn factor: E10 ln rho =", tab_c[10]['ln'], " E12:", tab_c[12]['ln'], "(additive per turn: rapidity of the boost, CRY-781)")

json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1, default=str)
