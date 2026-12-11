"""run 1922: the observer's side of E12 against the three copies (family plane). Exact (Fractions / sympy), mpmath 40 digits for angles."""
import os, sys, itertools
sys.dont_write_bytecode = True
from fractions import Fraction as F
import sympy as sp, mpmath as mp
mp.mp.dps = 40
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
THETA8 = [2,3,4,6,5,4,3,2]
B = [3,6,8,15,10,6,3,1]
def cart(N):
    G = [[0]*N for _ in range(N)]
    for i in range(N): G[i][i] = 2
    ed = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)] + [(k,k+1) for k in range(8,N)]
    for a,b in ed: G[a-1][b-1] = G[b-1][a-1] = -1
    return G
class Lat:
    def __init__(s, N):
        s.N = N; s.G = cart(N); s.M = sp.Matrix(s.G)
        s.Ginv = [[F(int(x.p), int(x.q)) for x in row] for row in s.M.inv().tolist()] if s.M.det() != 0 else None
    def ip(s, u, v): return sum(u[i]*s.G[i][j]*v[j] for i in range(s.N) for j in range(s.N) if s.G[i][j] and u[i] and v[j])
    def z(s): return [F(0)]*s.N
    def unit(s, k): v = s.z(); v[k-1] = F(1); return v
    def refl(s, k, v):
        c = sum(s.G[k-1][j]*v[j] for j in range(s.N)); w = list(v); w[k-1] -= c; return w
def add(u,v): return [a+b for a,b in zip(u,v)]
def sub(u,v): return [a-b for a,b in zip(u,v)]
def sc(c,u): return [F(c)*a for a in u]
def fr(x):
    return str(x)
L = Lat(12); ip = L.ip; N = 12
def U(k): return L.unit(k)
theta = [F(x) for x in THETA8] + [F(0)]*4
delta = add(U(9), theta)
# ---- links, A6 weights (run 1921)
nl = {1: sc(-1, delta)}
for j in range(2,5): nl[j] = sub(nl[j-1], U(8+j))
w = [sum(nl[j][i] for j in range(1,5)) for i in range(N)]
e = {1: [F(x,7) for x in (0,0,0,0,0,0,6,5,4,3,2,1)]}
for a in range(1,7): e[a+1] = sub(e[a], U(6+a))
kappa = sub(nl[1], e[4])
P("run 1922. E12 lattice.")
P("check Gram e_a:", all(ip(e[a],e[b]) == (1 if a==b else 0) - F(1,7) for a in e for b in e), "; <w,w> =", ip(w,w), "; n_j = e_(3+j)+kappa:", all(nl[j] == add(e[3+j], kappa) for j in range(1,5)), "; <kappa,kappa> =", ip(kappa,kappa))
# ---- eps (batch 16): eps5 explicit
def eps_set(n):
    Ln = Lat(n); m = n-3
    e5 = [F(0)]*n
    for k in range(5, n+1):
        e5[k-1] = F(k-4, m) if k <= 8 else F(k-4-m, m)
    E = {5: e5}
    for a in range(4, 0, -1): E[a] = [E[a+1][i] - (1 if i == 4+a-1 else 0) for i in range(n)]
    for a in range(5, m): E[a+1] = [E[a][i] + (1 if i == 4+a-1 else 0) for i in range(n)]
    return Ln, E, m
def nl_n(n):
    Ln = Lat(n); th = [F(x) for x in THETA8] + [F(0)]*(n-8)
    d = [th[i] + (1 if i == 8 else 0) for i in range(n)]
    ln = {1: [-x for x in d]}
    for j in range(2, n-7):
        ln[j] = [ln[j-1][i] - (1 if i == 8+j-1 else 0) for i in range(n)]
    return ln
Ln, EPS, m = eps_set(12)
P("eps at E12: Gram delta - 1/9:", all(Ln.ip(EPS[a],EPS[b]) == (1 if a==b else 0) - F(1,9) for a in EPS for b in EPS), "; sum = 0:", all(sum(EPS[a][i] for a in EPS)==0 for i in range(12)))
# ---- the family plane
P("\n1. THE FAMILY PLANE")
c = {k: sub(e[k], sc(F(1,3), add(add(e[1],e[2]),e[3]))) for k in (1,2,3)}
P("copy directions c_k = e_k - mean(e1,e2,e3): norm^2", ip(c[1],c[1]), "; Gram <c_j,c_k> = delta - 1/3:", all(ip(c[j],c[k]) == (1 if j==k else 0) - F(1,3) for j in c for k in c))
def Pmap(v): return L.refl(8, L.refl(7, v))   # s7 first, then s8
P("P = s7 s8 (s7 first): e1->e2, e2->e3, e3->e1 up to the plane:", [ [k2 for k2 in (1,2,3) if sub(Pmap(c[k1]), c[k2]) == [F(0)]*N] for k1 in (1,2,3)], "; fixes e_4..e_7 and links:", all(Pmap(e[a]) == e[a] for a in range(4,8)) and all(Pmap(nl[j]) == nl[j] for j in nl))
P("Plane: x = c1/|c1|, y with c2 = |c|(cos 120, sin 120): in terms of the plane, a vector v gives q_k = <v,c_k>, sum q = 0, |p|^2 = sum q^2, tan(phi) = (q2 - q3)/(sqrt3 q1), copies at phi = 2 pi (k-1)/3. Orthonormal basis: x = sqrt(3/2) c_1, y = (c_2 - c_3)/sqrt2 (check |y|^2 = 1, <x,y> = 0):", ip(sub(c[2],c[3]), sub(c[2],c[3]))/2, ip(c[1], sub(c[2],c[3])))
P("copies in that basis at angles 0, 120, 240 degrees: <c_k, x>/|c| = ", [fr(ip(c[k],c[1])/F(2,3)) for k in (1,2,3)], "(= 1, -1/2, -1/2), <c_k,y>/|c| sign pattern (0, +, -): <c_2 - c_3 , c_k>:", [fr(ip(sub(c[2],c[3]), c[k])) for k in (1,2,3)])
# ---- the natural list
Ginv = L.Ginv
def col(k): return [Ginv[i][k-1] for i in range(N)]
rho12 = [sum(Ginv[i][j] for j in range(N)) for i in range(N)]
G8 = Lat(8)
def emb8(v8): return list(v8) + [F(0)]*4
om4 = emb8([G8.Ginv[i][3] for i in range(8)])
rho8 = emb8([sum(G8.Ginv[i][j] for j in range(8)) for i in range(8)])
bvec = emb8([F(x) for x in B])
def projE8(v):
    c8 = [ip(v, U(k)) for k in range(1,9)]
    return emb8([sum(G8.Ginv[i][j]*c8[j] for j in range(8)) for i in range(8)])
rhoC = sub(rho12, projE8(rho12))
P("omega_4 (E8 hub weight) norm^2:", ip(om4,om4), "; rho12 norm^2:", ip(rho12,rho12), "; rho_C = rho12 - proj_E8 rho12: norm^2", ip(rhoC,rhoC), "; b norm^2", ip(bvec,bvec))
V = {}
V["w"] = w
for j in range(1,5): V[f"n{j}"] = nl[j]
V["delta"] = delta; V["kappa"] = kappa; V["theta"] = theta
for a in range(1,8): V[f"e{a}"] = e[a]
for a in EPS: V[f"eps{a}"] = EPS[a]
V["rho12"] = rho12; V["rhoC"] = rhoC; V["rho8"] = rho8; V["omega4"] = om4; V["b"] = bvec
V["rho12-rho8"] = sub(rho12, rho8)
for k in range(1,13): V[f"alpha{k}"] = U(k)
for k in range(1,13): V[f"omega{k}"] = col(k)
V["eps5-theta"] = sub(EPS[5], theta)
v5 = V["eps5-theta"]
P("\n3a. THE STRUCTURE OF eps_5 - theta at E12: norm^2", ip(v5,v5))
for s in (1,-1):
    cand = sc(F(1,9), add(sc(-1,om4), sc(s,w)))
    P("  (-omega_4 + (%d) w)/9 == eps_5 - theta:" % s, cand == v5)
# ---- analysis
two9 = F(2,9)
mp_pi = mp.pi
def mf(x):
    x = F(x); return mp.mpf(x.numerator)/x.denominator
def analyse(v):
    q = [ip(v, c[k]) for k in (1,2,3)]
    nv = ip(v,v)
    pn = sum(x*x for x in q)
    Mv = ip(v, sc(F(1,3), add(add(e[1],e[2]),e[3])))
    d = dict(nv=nv, pn=pn, M=Mv, q=q)
    if pn != 0:
        d["tan2"] = (q[1]-q[2])**2 / (3*q[0]**2) if q[0] != 0 else None
        phi = mp.atan2(mf(q[1]-q[2]), mp.sqrt(3)*mf(q[0]))
        d["phi"] = phi
        # fold to [0, pi/3]; sign flip of v adds pi
        ph = phi if Mv >= 0 else phi + mp_pi
        x = ph % (2*mp_pi/3)
        if x > mp_pi/3: x = 2*mp_pi/3 - x
        d["delta"] = x
    if Mv != 0:
        d["r2"] = F(2,3)*pn/(Mv*Mv)
    if nv != 0:
        d["cosplane"] = pn/nv
        d["coscopy"] = [F(3,2)*x*x/nv for x in q]
    return d
def is29(x): return isinstance(x, (F,int)) and F(x) == two9
def ratpi(x):
    t = x/mp_pi
    fq = F(str(mp.nstr(t, 30))).limit_denominator(720)
    return fq if abs(t - mp.mpf(fq.numerator)/fq.denominator) < mp.mpf(10)**-25 else None
P("\n2. EVERY VECTOR OF THE LIST (%d vectors): plane projection" % len(V))
P("%-12s %9s %9s %8s %-24s %-22s" % ("vector","<v,v>","|p|^2","M","q=(<v,c_k>)","delta folded / r^2"))
exact_hits = []; angle_hits = []; rows = {}
def process(name, v, verbose=True):
    d = analyse(v); rows[name] = d
    hit = []
    for key in ("nv","pn","M"):
        if is29(d[key]): hit.append(key)
    if "r2" in d and is29(d["r2"]): hit.append("r2")
    if "cosplane" in d and is29(d["cosplane"]): hit.append("cos2plane")
    if "coscopy" in d:
        for k,x in enumerate(d["coscopy"]):
            if is29(x): hit.append(f"cos2copy{k+1}")
    for k,x in enumerate(d["q"]):
        if is29(x) or is29(-x): hit.append(f"q{k+1}")
    if d.get("pn") and "tan2" in d and d["tan2"] is not None and is29(d["tan2"]): hit.append("tan2phi")
    if hit: exact_hits.append((name, hit))
    ang = []
    if "delta" in d:
        ang.append(("delta", d["delta"]))
    if "cosplane" in d and 0 <= d["cosplane"] <= 1: ang.append(("angle to plane", mp.acos(mp.sqrt(mp.mpf(d["cosplane"].numerator)/d["cosplane"].denominator))))
    if "coscopy" in d:
        for k,x in enumerate(d["coscopy"]):
            if 0 <= x <= 1: ang.append((f"angle to copy{k+1}", mp.acos(mp.sqrt(mp.mpf(x.numerator)/x.denominator))))
    for lab, a in ang:
        if abs(a - mp.mpf(2)/9) < 1e-6: angle_hits.append((name, lab, mp.nstr(a, 12), "= 2/9 rad to 1e-6"))
        rp = ratpi(a)
        if rp is not None and a != 0: angle_hits.append((name, lab, str(rp) + " pi", ""))
    return d
for name, v in V.items():
    d = process(name, v)
    ds = ("%s / r2=%s" % (mp.nstr(d["delta"],10), d.get("r2"))) if "delta" in d else "(no plane part)"
    P("%-12s %9s %9s %8s %-24s %s" % (name, fr(d["nv"]), fr(d["pn"]), fr(d["M"]), "(" + ",".join(fr(x) for x in d["q"]) + ")", ds))
# differences and sums
base = list(V.items())
combos = {}
for (n1,v1),(n2,v2) in itertools.combinations(base, 2):
    combos[f"{n1}-{n2}"] = sub(v1,v2); combos[f"{n1}+{n2}"] = add(v1,v2)
seen = set(); cnt = 0
for name, v in combos.items():
    key = tuple(v)
    if key in seen or all(x == 0 for x in v): continue
    seen.add(key); process(name, v); cnt += 1
P("\n  (also processed %d distinct pair sums/differences)" % cnt)
P("\nEXACT 2/9 among scalars (nv = <v,v>, pn = |p|^2, M, q_k, r2, cos^2 to plane/copy, tan^2 phi):")
base_names = set(V)
for name, hit in exact_hits:
    if name in base_names or name.startswith("eps5-theta") or len(exact_hits) < 80:
        P("  ", name, hit)
P("  total vectors with a 2/9 scalar:", len(exact_hits), "(", sum(1 for n,h in exact_hits if n in base_names), "in the base list )")
P("\nANGLES equal to 2/9 rad (1e-6) or rational multiple of pi (denominator <= 720), base list and combos:")
seenA = set()
for t in angle_hits:
    if t[2].startswith("0 ") : continue
    P("  ", *t)
# ---- Koide triples
P("\n4. KOIDE TRIPLES: a_k = <v,e_k> = M(1 + r cos(phi - 2 pi (k-1)/3)), Koide wants r = sqrt2 (r^2 = 2), delta = 2/9")
def masses(r, dl):
    ms = sorted([(1 + r*mp.cos(dl + 2*mp.pi*k/3))**2 for k in range(3)])
    return ms
ms0 = masses(mp.sqrt(2), mp.mpf(2)/9)
P("  reference r = sqrt2, delta = 2/9: m_mu/m_e = %s, m_tau/m_mu = %s (GUIDE: measured 206.768, 16.8177)" % (mp.nstr(ms0[1]/ms0[0],8), mp.nstr(ms0[2]/ms0[1],8)))
tab = []
for name, d in rows.items():
    if "r2" in d and "delta" in d:
        tab.append((name, d))
P("  vectors with a plane part and M != 0: %d" % len(tab))
P("  those with r^2 = 2 exactly:", [(n, mp.nstr(d["delta"],8)) for n,d in tab if d["r2"] == 2][:40])
P("  base-list vectors, all of them:")
for name in V:
    d = rows[name]
    if "r2" in d and "delta" in d:
        r = mp.sqrt(mp.mpf(d["r2"].numerator)/d["r2"].denominator)
        ms = masses(r, d["delta"])
        rat = (ms[1]/ms[0], ms[2]/ms[1]) if ms[0] > 1e-30 else (None, None)
        P("   %-10s r^2=%-8s delta=%s   m2/m1=%s m3/m2=%s" % (name, d["r2"], mp.nstr(d["delta"],8), mp.nstr(rat[0],6) if rat[0] else "inf", mp.nstr(rat[1],6) if rat[1] else "-"))
P("  closest to (r^2=2, delta=2/9) over all %d: score = |r2-2|/2 + |delta - 2/9|/ (2/9) smallest first (a guide)" % len(tab))
sc_ = sorted(tab, key=lambda t: abs(float(t[1]["r2"])-2)/2 + abs(float(t[1]["delta"])-2/9)/(2/9))
for n,d in sc_[:8]:
    P("   %-28s r2=%s (%.5f) delta=%s" % (n, d["r2"], float(d["r2"]), mp.nstr(d["delta"],8)))
P("  smallest |delta - 2/9| alone (any r), first 6:")
for n,d in sorted(tab, key=lambda t: abs(float(t[1]["delta"])-2/9))[:6]:
    P("   %-28s r2=%s delta=%s" % (n, d["r2"], mp.nstr(d["delta"],10)))
P("  P5 check: tan^2 phi of every vector with a plane part is rational and tan phi = sqrt(tan2) (so tan phi in sqrt3*Q or Q*sqrt3 up to sign): all rational:", all((d.get("tan2") is None) or isinstance(d["tan2"], F) for d in rows.values()), "; tan^2(2/9) =", mp.nstr(mp.tan(mp.mpf(2)/9)**2, 12), "(transcendental by Lindemann, so never equal)")
# ---- 3. general n
P("\n3. (14 - n)/(n - 3) FOR n = 9..16")
nsym = sp.symbols("n")
P("  symbolic: 30 - (n-8)(n-9) =", sp.factor(30 - (nsym-8)*(nsym-9)), "(so ||v||^2 = (-omega4 +- w)/(n-3) gives (14-n)/(n-3))")
for n in range(9, 17):
    Ln, EP, m = eps_set(n); th = [F(x) for x in THETA8] + [F(0)]*(n-8)
    v = sub(EP[5], th); ln = nl_n(n); wn = [sum(ln[j][i] for j in ln) for i in range(n)]
    G8n = Lat(8)
    om = [F(G8n.Ginv[i][3]) for i in range(8)] + [F(0)]*(n-8)
    ok = {s: v == [F(1,m)*(-om[i] + s*wn[i]) for i in range(n)] for s in (1,-1)}
    pe = [Ln.ip(v, [F(int(i==k)) for i in range(n)]) for k in range(n)]
    P("  n=%2d m=%2d links k=%d: ||eps5-theta||^2 = %-6s ; <eps5,theta> = %s (=(2m-6)/m: %s); <w,w> = %s; |omega4|^2 = 30; v = (-omega4 + s w)/m for s=+1:%s s=-1:%s; E8 part norm^2 30/m^2 = %s; link part %s; pairings of v with alpha_k: %s" % (n, m, n-8, Ln.ip(v,v), Ln.ip(EP[5],th), (2*m-6)/F(m) == Ln.ip(EP[5],th), Ln.ip(wn,wn), ok[1], ok[-1], F(30, m*m), F(-(n-8)*(n-9), m*m), [fr(x) for x in pe]))
P("  n=14: ||v||^2 = 0: v is a null vector; at 14 the hub weight's norm 30 = k(k-1), k = 6, the links' Gram. n=15,16 negative.")
P("  E8 part of v is the hub weight -omega_4/(n-3): sin^2 theta_W = 3/8 at E4 is CRY-010: 'hypercharge direction squared length det E4/det E3 = 5/6' with the weak angle read as ratio of lengths: a different object; the E11 3/8 is the norm of one arm object minus theta in E11's form.")
# ---- four copies
P("\n5. FOUR COPIES: C4 = s9 s8 s7 (s7 first); a_j = <v,e_j>, j = 1..4")
def C4(v): return L.refl(9, L.refl(8, L.refl(7, v)))
img = [ [k2 for k2 in range(1,8) if C4(e[k1]) == e[k2]] for k1 in range(1,8)]
P("  C4 on e_1..e_7:", img)
E4m = sc(F(1,4), add(add(add(e[1],e[2]),e[3]),e[4]))
def four(v):
    a = [ip(v, e[j]) for j in range(1,5)]
    Mv = sum(a)/4; q = [x - Mv for x in a]
    z1re = (q[0]-q[2])/4; z1im = -(q[1]-q[3])/4
    A1sq = 4*(z1re**2 + z1im**2); Z2 = (q[0]-q[1]+q[2]-q[3])/4
    return a, Mv, q, A1sq, Z2, z1re, z1im
rows4 = {}
P("  %-10s %-6s  %s" % ("vector","M4","rho1^2 = |k=1 amplitude|^2/M^2 ; rho2^2 = (k=2)^2/M^2 ; tan(phase1) ; Q4 = sum a^2/(sum a)^2"))
for name, v in V.items():
    a, Mv, q, A1sq, Z2, zr, zi = four(v)
    if all(x == 0 for x in q): continue
    rows4[name] = (a, Mv, q, A1sq, Z2, zr, zi)
    if Mv != 0:
        Q4 = sum(x*x for x in a)/ (sum(a)**2)
        tp = (zi/zr) if zr != 0 else None
        P("   %-10s %-6s rho1^2=%-9s rho2^2=%-9s tan=%-8s Q4=%s" % (name, fr(Mv), fr(A1sq/Mv**2), fr(Z2**2/Mv**2), fr(tp) if tp is not None else "inf", fr(Q4)))
h4 = [(n, x) for n, (a, Mv, q, A1sq, Z2, zr, zi) in rows4.items() for x in (A1sq, Z2**2, (A1sq/Mv**2 if Mv else None), (Z2**2/Mv**2 if Mv else None)) if x is not None and F(x) == two9]
P("  2/9 among the four-copy scalars (|k=1|^2, k2^2, and their ratios to M^2):", h4)
# ---- the vector eps5-theta against C4 plane / e1..4
a, Mv, q, A1sq, Z2, zr, zi = four(v5)
P("  eps5 - theta: a_j = ", [fr(x) for x in a], " (equal on e_1..e_3 = orthogonal to the family plane; the shared e_4 differs: same four pairings as kappa)")
P("\nDONE")
