"""Run 2212: Born's rule from the event of two by the swap-symmetry route (envariance).

Exact sympy throughout (plus an exact integer class for Z[zeta8, 1/2] and Q(sqrt5) in part F).
Writes out.txt beside this file. No files elsewhere.
"""
import os, itertools
from fractions import Fraction as Fr
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.append(s)

def kron(*ms):
    r = ms[0]
    for m in ms[1:]:
        r = sp.kronecker_product(r, m)
    return r

I2 = sp.eye(2)
k0 = sp.Matrix([1, 0]); k1 = sp.Matrix([0, 1])
SWAP = sp.Matrix([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]])
s2 = sp.sqrt(2)

# ---------------------------------------------------------------- A
say("== A. The singlet from P3's difference channel, and its envariance under every turn")
a_ = kron(k0, k1); b_ = SWAP * a_
Ssum = (a_ + b_) / s2; S = (a_ - b_) / s2
say("event of two on a = |0>|1>, b = SWAP a: sum =", list(Ssum), " difference S =", list(S))
w, x, y, z = sp.symbols('w x y z', real=True)
z1 = w + sp.I*x; z2 = y + sp.I*z
U = sp.Matrix([[z1, -sp.conjugate(z2)], [z2, sp.conjugate(z1)]])   # unit quaternion w + x i + y j + z k
detU = sp.expand(U.det())
lhs = sp.simplify(kron(U, U) * S - detU * S)
say("det U =", detU, " ;  (U x U) S - det(U) S =", list(lhs), "  -> (U x U) S = S on |q| = 1, for ALL U in SU(2)")
Ud = U.H
lhs2 = sp.simplify((kron(U, I2) - kron(I2, Ud.subs({}))*1) * S)
# (U x 1) S = (1 x U^dagger) S needs det U = 1: substitute w^2 = 1 - x^2 - y^2 - z^2
lhs2 = sp.simplify(lhs2.subs(w**2, 1 - x**2 - y**2 - z**2))
say("(U x 1) S - (1 x U^dagger) S on |q| = 1:", list(sp.simplify(sp.expand(lhs2))))
m = sp.Matrix([[0, -1], [1, 0]])
say("half turn m (CRY-2007): m|0> = |1>, m|1> = -|0>:", list(m*k0), list(m*k1), " m^2 =", list(m*m))
say("(m x m) S - S =", list(kron(m, m)*S - S), "  (no phase left)")
say("(m x 1) S =", list(kron(m, I2)*S), " = (1 x m^-1) S =", list(kron(I2, m.inv())*S))
say("CHAIN (Z0, Z1, Z2): p_S(0) =[Z2, far turn m^-1]= p_{(1 x m^-1)S}(0) = p_{(m x 1)S}(0) =[Z1, m sends label 1 to 0]= p_S(1);")
say("                    with p_S(0) + p_S(1) = 1:  p_S(0) = p_S(1) = 1/2.   [the swap is m, a turn of one chronon]")

# ---------------------------------------------------------------- B
say("\n== B. Phases: the chronon (sqrt(alpha) e^{ia}, sqrt(omega) e^{ib}) entangled with a partner")
al, om = sp.symbols('alpha omega', positive=True)   # alpha + omega = 1 imposed where used
pa, pb = sp.symbols('a b', real=True)
Psi = sp.sqrt(al)*sp.exp(sp.I*pa)*kron(k0, k0) + sp.sqrt(om)*sp.exp(sp.I*pb)*kron(k1, k1)
Psi0 = sp.sqrt(al)*kron(k0, k0) + sp.sqrt(om)*kron(k1, k1)
DA = sp.diag(sp.exp(-sp.I*pa), sp.exp(-sp.I*pb))
say("diag(e^-ia, e^-ib) on A gives the phase-free state:", sp.simplify(kron(DA, I2)*Psi - Psi0) == sp.zeros(4, 1))
DB = sp.diag(sp.exp(sp.I*pa), sp.exp(sp.I*pb))
say("and diag(e^ia, e^ib) on the partner undoes it:", sp.simplify(kron(I2, DB)*kron(DA, I2)*Psi - Psi) == sp.zeros(4, 1))
say("=> by Z1-type covariance (a diagonal turn keeps every label) and Z2: p depends on (alpha, omega) only.")
say("   (Z1 for a diagonal turn: the outcome labels are fixed; Z2 then says the A-side phase turn is invisible.)")
say("   Strictly: D_A Psi = (1 x D_B^-1) Psi, so p_{D_A Psi} = p_Psi by Z2 alone (no covariance needed for phases).")

say("\n== C. Unequal weights: is the swap still undone by a far turn?")
def reducedA(v, dA, dB):
    M = sp.Matrix(dA, dB, list(v))
    return sp.simplify(M * M.H)
X = sp.Matrix([[0, 1], [1, 0]])
rA = reducedA(Psi0, 2, 2); rAs = reducedA(kron(X, I2)*Psi0, 2, 2)
say("rho_A(Psi) =", rA.tolist(), " rho_A((X x 1)Psi) =", rAs.tolist())
say("a far turn V leaves rho_A fixed, so (X x 1)Psi = (1 x V)Psi forces", sp.solve([sp.Eq(rA[0, 0], rAs[0, 0]), sp.Eq(al + om, 1)], [al, om]), "-> alpha = 1/2 only")

# ---------------------------------------------------------------- D
say("\n== D. Fine-graining (Zurek's step) for alpha = m/M")
def basis(n, i):
    v = sp.zeros(n, 1); v[i] = 1; return v
def fine_state(m_, M_):
    # A (dim 2) x C (dim M) x E (dim M); f(j) = 0 for j < m
    v = sp.zeros(2*M_*M_, 1)
    for j in range(M_):
        fj = 0 if j < m_ else 1
        v += kron(basis(2, fj), basis(M_, j), basis(M_, j))
    return v / sp.sqrt(M_)
allok = True
for M_ in range(2, 7):
    for m_ in range(1, M_):
        v = fine_state(m_, M_)
        rho = reducedA(v, 2, M_*M_)
        okrho = (rho == sp.diag(sp.Rational(m_, M_), sp.Rational(M_ - m_, M_)))
        okswap = True
        for j, jp in itertools.combinations(range(M_), 2):
            # permutation on A x C exchanging |f(j), j> and |f(j'), j'>
            nAC = 2*M_
            P = sp.eye(nAC)
            ij = (0 if j < m_ else 1)*M_ + j; ijp = (0 if jp < m_ else 1)*M_ + jp
            P[ij, ij] = 0; P[ijp, ijp] = 0; P[ij, ijp] = 1; P[ijp, ij] = 1
            Q = sp.eye(M_); Q[j, j] = 0; Q[jp, jp] = 0; Q[j, jp] = 1; Q[jp, j] = 1
            v1 = kron(P, sp.eye(M_)) * v
            okswap &= (v1 != v) or (j == jp)
            okswap &= (kron(sp.eye(nAC), Q) * v1 == v)
        allok &= okrho and okswap
        say(f"m/M = {m_}/{M_}: rho_A = diag(m/M, 1 - m/M): {okrho};  every AC swap of pointer states undone by an E swap: {okswap}")
say("all (m, M), M <= 6:", allok, " => each of the M fine outcomes has 1/M (Z0-Z2), p(A=0) = m/M by Z3")

# explicit far-side unitary for m/M = 1/3 and 3/4 (from the plain Schmidt state to the fine-grained one)
def far_unitary(m_, M_):
    n = M_*M_
    e0 = basis(n, 0); e1 = basis(n, 1)           # the plain partner states |0,0>, |0,1> of C x E
    t0 = sum((kron(basis(M_, j), basis(M_, j)) for j in range(m_)), sp.zeros(n, 1)) / sp.sqrt(m_)
    t1 = sum((kron(basis(M_, j), basis(M_, j)) for j in range(m_, M_)), sp.zeros(n, 1)) / sp.sqrt(M_ - m_)
    # Gram-Schmidt complete [t0, t1] and [e0, e1] to bases; W maps the e-basis to the t-basis
    def complete(vs):
        out = list(vs)
        for i in range(n):
            u = basis(n, i)
            for q in out:
                u = u - (q.H*u)[0]*q
            u = sp.simplify(u)
            nn = sp.sqrt(sp.simplify((u.H*u)[0]))
            if nn != 0:
                out.append(sp.simplify(u/nn))
            if len(out) == n: break
        return sp.Matrix.hstack(*out)
    T = complete([t0, t1]); E_ = complete([e0, e1])
    W = sp.simplify(T * E_.H)
    plain = sp.sqrt(sp.Rational(m_, M_))*kron(basis(2, 0), e0) + sp.sqrt(sp.Rational(M_-m_, M_))*kron(basis(2, 1), e1)
    ok_u = sp.simplify(W.H*W - sp.eye(n)) == sp.zeros(n, n)
    ok_map = sp.simplify(kron(I2, W)*plain - fine_state(m_, M_)) == sp.zeros(2*n, 1)
    ents = sorted(set(sp.nsimplify(sp.Abs(e)) for e in W if e != 0), key=lambda q: float(q))
    return ok_u, ok_map, ents
for (m_, M_) in [(1, 3), (3, 4)]:
    ok_u, ok_map, ents = far_unitary(m_, M_)
    say(f"far-side unitary for {m_}/{M_}: unitary {ok_u}, carries the plain Schmidt state to the fine-grained one {ok_map};"
        f" |entries| used: {ents}")
say("note: for 3/4 the far-side map needs 1/sqrt3 (one branch split three ways); the fine-grained state itself has entries 1/2 only")

# ---------------------------------------------------------------- E
say("\n== E. What P3 alone reaches: exact arithmetic in Z[zeta8, 1/2]")
class Z8:
    """(c0 + c1 z + c2 z^2 + c3 z^3) / 2^k, z = e^{i pi/4}, z^4 = -1; integers c."""
    __slots__ = ("c", "k")
    def __init__(s, c, k=0):
        c = list(c)
        while k > 0 and all(t % 2 == 0 for t in c):
            c = [t//2 for t in c]; k -= 1
        s.c = tuple(c); s.k = k
    def __add__(s, o):
        k = max(s.k, o.k)
        return Z8([a*2**(k - s.k) + b*2**(k - o.k) for a, b in zip(s.c, o.c)], k)
    def __neg__(s): return Z8([-t for t in s.c], s.k)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        r = [0]*4
        for i, a in enumerate(s.c):
            for j, b in enumerate(o.c):
                if a and b:
                    e = i + j
                    sg = -1 if e >= 4 else 1
                    r[e % 4] += sg*a*b
        return Z8(r, s.k + o.k)
    def conj(s):  # z -> z^-1 = -z^3, z^2 -> -z^2, z^3 -> -z
        c0, c1, c2, c3 = s.c
        return Z8([c0, -c3, -c2, -c1], s.k)
    def __eq__(s, o): return s.c == o.c and s.k == o.k
    def __hash__(s): return hash((s.c, s.k))
    def iszero(s): return all(t == 0 for t in s.c)
ZERO = Z8([0, 0, 0, 0]); ONE = Z8([1, 0, 0, 0]); ZZ = Z8([0, 1, 0, 0]); II = Z8([0, 0, 1, 0])
SQRT2 = Z8([0, 1, 0, -1])                     # z - z^3 = sqrt2
INVS2 = Z8([0, 1, 0, -1], 1)                  # sqrt2 / 2
def weight(a):
    """|a|^2 as (p, q) with value p + q sqrt2, p, q Fractions."""
    n = a * a.conj()
    c0, c1, c2, c3 = n.c   # real: c2 = 0 and c1 = -c3
    assert c2 == 0 and c1 == -c3, n.c
    return (Fr(c0, 2**n.k), Fr(c1, 2**n.k))
def gens(N, eighth=True):
    G = []
    for i, j in itertools.permutations(range(N), 2):
        if i < j:
            G.append(("H", i, j)); G.append(("SW", i, j))
    for i in range(N):
        G.append(("PI", i))
        if eighth: G.append(("P8", i))
    return G
def act(g, v):
    v = list(v)
    if g[0] == "H":
        i, j = g[1], g[2]; a, b = v[i], v[j]
        v[i] = (a + b)*INVS2; v[j] = (a - b)*INVS2
    elif g[0] == "SW":
        i, j = g[1], g[2]; v[i], v[j] = v[j], v[i]
    elif g[0] == "PI":
        v[g[1]] = v[g[1]]*II
    elif g[0] == "P8":
        v[g[1]] = v[g[1]]*ZZ
    return tuple(v)
for N, depth, eighth in [(2, 12, True), (3, 7, True), (4, 6, False)]:
    start = tuple([ONE] + [ZERO]*(N - 1))
    seen = {start}; front = [start]
    G = gens(N, eighth)
    for d in range(depth):
        nf = []
        for v in front:
            for g in G:
                u = act(g, v)
                if u not in seen:
                    seen.add(u); nf.append(u)
        front = nf
        if len(seen) > 60000: break
    line_w = set(); bundle_w = set()
    for v in seen:
        ws = [weight(a) for a in v]
        for wv in ws: line_w.add(wv)
        for r in range(1, N):
            for sub in itertools.combinations(range(N), r):
                bundle_w.add((sum(ws[i][0] for i in sub), sum(ws[i][1] for i in sub)))
    rat = sorted(p for (p, q) in bundle_w if q == 0)
    nondy = [p for p in rat if (p.denominator & (p.denominator - 1)) != 0]
    irr = sorted([(p, q) for (p, q) in bundle_w if q != 0], key=lambda t: float(t[0]) + float(t[1])*2**0.5)
    say(f"N = {N} lines, depth {depth}, eighth turns {eighth}: {len(seen)} states; distinct line weights {len(line_w)},"
        f" bundle weights {len(bundle_w)}; rational bundle weights {len(rat)}, non-dyadic among them: {len(nondy)};"
        f" 1/3 reached: {Fr(1,3) in rat}; irrational ones {len(irr)}, e.g. {[f'{p} + {q} sqrt2' for p, q in irr[:3]]}")
    dy = sorted(set(rat))
    say(f"   dyadic rational bundle weights reached (first 20): {[str(p) for p in dy[:20]]}")
# 3/8 + sqrt2/4 by hand: (1,0,0) -> H01 -> H12 -> H01
v = (ONE, ZERO, ZERO)
for g in [("H", 0, 1), ("H", 1, 2), ("H", 0, 1)]:
    v = act(g, v)
say("overlapping halves (1,0,0) -H01-> -H12-> -H01->: weights", [f"{weight(a)[0]} + {weight(a)[1]} sqrt2" for a in v])
say("BY HAND: every reached amplitude is (algebraic integer)/2^k, so every rational weight n/2^k has n in Z: dyadic.")

say("\n== F. E8's own turns: the 120 icosians acting on one chronon")
# Q(sqrt5) numbers as (a, b) = a + b sqrt5 with Fractions
def qa(a, b): return (Fr(a), Fr(b))
def qmul(u, v): return (u[0]*v[0] + 5*u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def qadd(u, v): return (u[0] + v[0], u[1] + v[1])
def qneg(u): return (-u[0], -u[1])
phi = (Fr(1, 2), Fr(1, 2)); iphi = (Fr(-1, 2), Fr(1, 2))     # phi, 1/phi
h = (Fr(1, 2), Fr(0)); zero = (Fr(0), Fr(0)); one = (Fr(1), Fr(0))
def hmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    m_ = qmul
    return (qadd(qadd(m_(a1, a2), qneg(m_(b1, b2))), qadd(qneg(m_(c1, c2)), qneg(m_(d1, d2)))),
            qadd(qadd(m_(a1, b2), m_(b1, a2)), qadd(m_(c1, d2), qneg(m_(d1, c2)))),
            qadd(qadd(m_(a1, c2), qneg(m_(b1, d2))), qadd(m_(c1, a2), m_(d1, b2))),
            qadd(qadd(m_(a1, d2), m_(b1, c2)), qadd(qneg(m_(c1, b2)), m_(d1, a2))))
gI = [(h, h, h, h), (zero, h, (Fr(1, 4), Fr(1, 4)), (Fr(-1, 4), Fr(1, 4)))]   # (1+i+j+k)/2, (i + phi j + phi^-1 k)/2
grp = {(one, zero, zero, zero)}; fr = list(grp)
while fr:
    nf = []
    for p in fr:
        for g in gI:
            q = hmul(p, g)
            if q not in grp:
                grp.add(q); nf.append(q)
    fr = nf
say("group generated:", len(grp), "unit quaternions (binary icosahedral 2I expected 120)")
ws = set()
for (a, b, c, d) in grp:
    wq = qadd(qmul(a, a), qmul(b, b))   # |z1|^2 = w^2 + x^2 for U|0>
    ws.add(wq)
def show(u):
    return f"{u[0]}" + (f" + {u[1]} sqrt5" if u[1] else "")
say("weights |z1|^2 of icosian turns of |0>:", sorted(show(u) for u in ws))
say("rational ones:", sorted(str(u[0]) for u in ws if u[1] == 0), " -> dyadic; the rest in Q(sqrt5), reached only by continuity")

# ---------------------------------------------------------------- G
say("\n== G. The race of forgetting clocks (QUA-023) under fine-graining, exact series in the step s")
s = sp.symbols('s', positive=True)
def race(qs, group, ties):
    n = len(qs)
    num = 0; den = 0
    for fired in itertools.product([0, 1], repeat=n):
        if sum(fired) == 0: continue
        pr = 1
        for qi, f in zip(qs, fired):
            pr *= qi if f else (1 - qi)
        if ties == "drop":
            if sum(fired) > 1: continue
            den += pr; num += pr * sum(fired[i] for i in group)
        else:  # split evenly among the fired clocks
            den += pr; num += pr * sp.Rational(sum(fired[i] for i in group), sum(fired))
    return num / den
for (m_, M_) in [(1, 3), (1, 4), (2, 5)]:
    wv = [sp.Rational(m_, M_), sp.Rational(M_ - m_, M_)]
    for clock in ["lin", "exp"]:
        for ties in ["drop", "split"]:
            q = (lambda r: s*r) if clock == "lin" else (lambda r: 1 - sp.exp(-s*r))
            coarse = race([q(wv[0]), q(wv[1])], [0], ties)
            fine = race([q(sp.Rational(1, M_))]*M_, list(range(m_)), ties)
            cs = sp.series(coarse, s, 0, 3).removeO()
            fs = sp.simplify(fine)
            say(f"m/M = {m_}/{M_}, clock {clock}, ties {ties}: fine-grained = {fs};  coarse = {sp.expand(cs)} + O(s^3)")
say("BY HAND: the fine race of M equal clocks gives m/M exactly at every step (symmetry); the coarse race gives m/M only as s -> 0.")

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(OUT) + "\n")
