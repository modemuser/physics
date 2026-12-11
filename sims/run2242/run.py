"""Run 2242: is the machine's amplitude layer a local hidden-variable model? (C-02, H-136)

Exact (sympy) unless said. Sections T1..T6 as in lab_notes.md, plus T7 (measurement independence of
the difference output). Conventions as run 2220: S = (|01> - |10>)/sqrt2, a reading along a unit vector
n is the pair of projectors (1 +- n.sigma)/2 = chi chi^dagger for chi the Hopf preimage (CRY-1317).
"""
import itertools, random
import sympy as sp
from sympy import Matrix, sqrt, I, eye, zeros, Rational as R, simplify, expand, symbols, conjugate
from sympy.physics.quantum import TensorProduct as TP

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

sx = Matrix([[0, 1], [1, 0]]); sy = Matrix([[0, -I], [I, 0]]); sz = Matrix([[1, 0], [0, -1]])
k0 = Matrix([1, 0]); k1 = Matrix([0, 1])
S = (TP(k0, k1) - TP(k1, k0)) / sqrt(2)

def ndot(n): return n[0]*sx + n[1]*sy + n[2]*sz
def proj(n, x): return (eye(2) + x*ndot(n)) / 2

a = symbols('a1:4', real=True); b = symbols('b1:4', real=True)
unit_a = {a[2]**2: 1 - a[0]**2 - a[1]**2}
def on_sphere(e):
    e = expand(e)
    return simplify(e.subs(a[2]**2, 1 - a[0]**2 - a[1]**2).subs(b[2]**2, 1 - b[0]**2 - b[1]**2))

# ---------------------------------------------------------------- T1
say("== T1: P3's difference output leaves the product set")
z = symbols('z1:5')  # chi1 = (z1, z2), chi2 = (z3, z4), complex
c1 = Matrix([z[0], z[1]]); c2 = Matrix([z[2], z[3]])
d = (TP(c1, c2) - TP(c2, c1)) / sqrt(2)
det = z[0]*z[3] - z[1]*z[2]
say("d - det*S == 0:", simplify(d - det*S) == zeros(4, 1))
Cd = Matrix(2, 2, list(d))
say("coefficient matrix of d:", Cd, " its det:", simplify(Cd.det()), "(= det^2/2; rank 2 iff det != 0)")
# over R: chronons as real 4-vectors (quaternions), no one i
p = symbols('p0:4', real=True); q = symbols('q0:4', real=True)
Dr = Matrix(4, 4, lambda i, j: p[i]*q[j] - q[i]*p[j])
say("over R: coefficient matrix p^q - q^p is antisymmetric, rank:", Dr.subs({p[0]: 1, p[1]: 2, p[2]: 0, p[3]: -1, q[0]: 3, q[1]: 0, q[2]: 1, q[3]: 1}).rank(),
    "(a simple bivector: rank 2 whenever p, q independent; never a product)")

# ---------------------------------------------------------------- T7 (measurement independence)
say("== T7: the difference output does not depend on the inputs (over C)")
say("d/det = S for every chi1, chi2 (T1); rate |d|^2 = |det|^2:")
# rate as Hopf: |det|^2 = (|c1|^2|c2|^2 - h1.h2)/2 ... check
def hopf(c):
    return [expand((c.H * m * c)[0]) for m in (sx, sy, sz)]
zr = symbols('x1:9', real=True)
C1 = Matrix([zr[0] + I*zr[1], zr[2] + I*zr[3]]); C2 = Matrix([zr[4] + I*zr[5], zr[6] + I*zr[7]])
detC = C1[0]*C2[1] - C1[1]*C2[0]
h1 = hopf(C1); h2 = hopf(C2)
n1 = expand((C1.H*C1)[0]); n2 = expand((C2.H*C2)[0])
lhs = expand(detC*conjugate(detC)); rhs = expand((n1*n2 - sum(h1[i]*h2[i] for i in range(3)))/2)
say("|det|^2 == (|chi1|^2|chi2|^2 - h1.h2)/2 :", simplify(lhs - rhs) == 0)
say("so the inputs enter only the RATE of the difference channel (a gate), never the normalised state.")
# over R the normalised state depends on the inputs: correlation matrix for two input pairs
def qmat_L(x):  # left multiplication by quaternion x = (w, i, j, k) on R^4
    w, i_, j_, k_ = x
    return Matrix([[w, -i_, -j_, -k_], [i_, w, -k_, j_], [j_, k_, w, -i_], [k_, -j_, i_, w]])
def qmat_R(x):
    w, i_, j_, k_ = x
    return Matrix([[w, -i_, -j_, -k_], [i_, w, k_, -j_], [j_, -k_, w, i_], [k_, j_, -i_, w]])
Li = qmat_L((0, 1, 0, 0))
def A_n(n):  # run 2220 H: A_n = -L_i R_n, n pure imaginary unit
    return -Li * qmat_R((0, n[0], n[1], n[2]))
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
def Tmat_real(vec):
    nn = (vec.T*vec)[0]
    return Matrix(3, 3, lambda i, j: simplify((vec.T * TP(A_n(E3[i]), A_n(E3[j])) * vec)[0] / nn))
def realdiff(pv, qv):
    pv = Matrix(pv); qv = Matrix(qv)
    return TP(pv, qv) - TP(qv, pv)
LiLi = TP(Li, Li)
P1 = (eye(16) - LiLi) / 2; Pc = (eye(16) + LiLi) / 2
for (pv, qv) in [((1, 0, 0, 0), (0, 0, 1, 0)), ((1, 0, 0, 0), (0, 0, 0, 1)), ((1, 2, 0, -1), (3, 0, 1, 1)), ((2, 1, 1, 0), (0, 1, -1, 3))]:
    D = realdiff(pv, qv)
    T = Tmat_real(D)
    w1 = simplify((D.T*P1*D)[0]); wc = simplify((D.T*Pc*D)[0])
    T1 = Tmat_real(P1*D) if w1 != 0 else None
    say(" R inputs", pv, qv, ": T =", T.tolist(), " one-i weight", w1, "conj weight", wc, " one-i part T =", T1.tolist() if T1 is not None else None)

# ---------------------------------------------------------------- T2
say("== T2: Jarrett's split with lambda = the pair's vector")
def law(state, n, m):
    return {(x, y): on_sphere((state.H * TP(proj(n, x), proj(m, y)) * state)[0]) for x in (1, -1) for y in (1, -1)}
L = law(S, a, b)
for k, v in L.items():
    say(" P", k, "=", sp.factor(v))
adotb = sum(a[i]*b[i] for i in range(3))
say(" all equal (1 - xy a.b)/4:", all(simplify(L[(x, y)] - (1 - x*y*adotb)/4) == 0 for x, y in L))
PA = {x: simplify(L[(x, 1)] + L[(x, -1)]) for x in (1, -1)}; PB = {y: simplify(L[(1, y)] + L[(-1, y)]) for y in (1, -1)}
say(" parameter independence: P(x|a,b) =", PA, " P(y|a,b) =", PB, "(no b in A's, no a in B's)")
OI = {k: on_sphere(L[k] - PA[k[0]]*PB[k[1]]) for k in L}
say(" outcome independence defect P(x,y) - P(x)P(y) =", OI)
say(" at a = b: P(+,+) =", (1 - 1)/4, " vs P(+)P(+) = 1/4  -> outcome independence FAILS")
# product vectors: factorise identically
u = Matrix(symbols('u1:3')); v = Matrix(symbols('v1:3'))
uv = TP(u, v)
ok = True
for x in (1, -1):
    for y in (1, -1):
        joint = (uv.H * TP(proj(a, x), proj(b, y)) * uv)[0]
        fa = (u.H*proj(a, x)*u)[0]; fb = (v.H*proj(b, y)*v)[0]
        ok &= simplify(expand(joint - fa*fb)) == 0
say(" product vector u (x) v: P(x,y|a,b) = P(x|a)P(y|b) identically:", ok, "-> CHSH <= 2 (QUA-122 / CRY-100's local bound)")

# ---------------------------------------------------------------- T3
say("== T3: local detector meetings with arbitrary orthogonal records")
def turn(th, ph):  # an SU(2) turn, exact for rational cos/sin given as pairs
    return Matrix([[th[0], -conjugate(ph[0])], [ph[0], conjugate(th[0])]])
# settings as far turns followed by the fixed z1|z2 reading (CRY-2037 D); exact unit quaternions
def uq(w, x, y, zz):
    n = sqrt(w*w + x*x + y*y + zz*zz)
    return Matrix([[(w + I*zz)/n, (y + I*x)/n], [(-y + I*x)/n, (w - I*zz)/n]])
CNOT = Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])  # control system, target record
Hd = Matrix([[1, 1], [1, -1]]) / sqrt(2)
REC2 = TP(eye(2), Hd) * CNOT  # another pre-measurement: records H|x>, still orthogonal
def pre(Uturn, rec):  # on (system, record) with record starting in |0>
    return rec * TP(Uturn, eye(2))
def full_state(UA, UB, recA, recB):
    # order: sysA, sysB, recA, recB ; start S (x) |0>|0>
    psi = TP(S, TP(k0, k0))
    # build operator on sysA, recA and sysB, recB: reorder via permutation
    opA = pre(UA, recA); opB = pre(UB, recB)  # each on (sys, rec)
    # permutation matrix from (sA, sB, rA, rB) to (sA, rA, sB, rB)
    Pm = zeros(16, 16)
    for sA, sB, rA, rB in itertools.product((0, 1), repeat=4):
        Pm[sA*8 + rA*4 + sB*2 + rB, sA*8 + sB*4 + rA*2 + rB] = 1
    return Pm.T * TP(opA, opB) * Pm * psi
def record_law(psi, recbasisA, recbasisB):
    res = {}
    for x, y in itertools.product((0, 1), repeat=2):
        Pr = TP(eye(4), TP(recbasisA[x]*recbasisA[x].H, recbasisB[y]*recbasisB[y].H))
        res[(x, y)] = sp.nsimplify(simplify((psi.H * Pr * psi)[0]))
    return res
UAs = [uq(1, 0, 0, 0), uq(1, 1, 0, 0), uq(2, 1, 0, 1), uq(1, 2, 2, 0)]
UBs = [uq(1, 0, 1, 0), uq(3, 0, 0, 4), uq(1, 1, 1, 1)]
recbasis_cnot = [k0, k1]; recbasis_h = [Hd*k0, Hd*k1]
def sphere_dir(U):  # the lab direction read by 'turn U then z': R(U)^T z
    rho = U.H * sz * U
    return [simplify((rho*m).trace()/2) for m in (sx, sy, sz)]
allok = True
for UA in UAs:
    for UB in UBs:
        aa = sphere_dir(UA); bb = sphere_dir(UB)
        ab = simplify(sum(aa[i]*bb[i] for i in range(3)))
        for recA, rbA in ((CNOT, recbasis_cnot), (REC2, recbasis_h)):
            psi = full_state(UA, UB, recA, CNOT)
            lawr = record_law(psi, rbA, recbasis_cnot)
            for (x, y), pv in lawr.items():
                sx_, sy_ = (1 if x == 0 else -1), (1 if y == 0 else -1)
                allok &= simplify(pv - (1 - sx_*sy_*ab)/4) == 0
say(" joint record law (1 - xy a.b)/4 for 12 setting pairs x 2 record unitaries at A:", allok)
# B's reduced state (system B + record B) independent of what A does
def rhoB(psi):
    M = psi * psi.H
    r = zeros(4, 4)  # (sB, rB)
    for sA, rA in itertools.product((0, 1), repeat=2):
        for i, j in itertools.product(range(4), repeat=2):
            sB_i, rB_i = divmod(i, 2); sB_j, rB_j = divmod(j, 2)
            r[i, j] += M[sA*8 + sB_i*4 + rA*2 + rB_i, sA*8 + sB_j*4 + rA*2 + rB_j]
    return r.applyfunc(simplify)
UB = UBs[1]
ref = rhoB(full_state(eye(2), UB, TP(eye(2), eye(2)), CNOT))  # A does nothing
same = all(rhoB(full_state(UA, UB, recA, CNOT)) == ref for UA in UAs for recA in (CNOT, REC2))
say(" B's (system, record) state the same whatever A turns or records:", same, " rho_B diag =", [ref[i, i] for i in range(4)])
# non-orthogonal records: the record reading no longer reads x
kap = R(1, 2)
Dn = Matrix([[1, kap], [0, sqrt(1 - kap**2)]])  # |0> -> |0>, |1> -> kap|0> + sqrt(1-kap^2)|1>
# not unitary as a CNOT-like map unless built properly; show the overlap only: P(record 0 | x = 1) = kap^2
say(" non-orthogonal records (overlap 1/2): P(record 0 | x = 1) =", kap**2, "-> the law in records is not the law in x; orthogonal records are needed (CRY-2037 put-in (3))")

# ---------------------------------------------------------------- T4
say("== T4: Born on the joint record lines")
xs = symbols('w1:5', nonnegative=True)
Psi = Matrix([sqrt(w) for w in xs])
say(" weights of Psi = sum sqrt(w_i)|i> on the four product lines:", [simplify(Psi[i]**2) for i in range(4)],
    "-> every point of the 4-simplex; the Cauchy step of CRY-2041 runs verbatim on C^2 (x) C^2")

# ---------------------------------------------------------------- T5
say("== T5: which put-ins CHSH > 2 needs")
def chsh_max(T):
    ev = sorted([sp.nsimplify(e) for e in (T.T*T).eigenvals(multiple=True)], key=lambda e: float(e), reverse=True)
    return sp.nsimplify(2*sqrt(ev[0] + ev[1]))
def cayley(x, y, zz):
    K = Matrix([[0, -zz, y], [zz, 0, -x], [-y, x, 0]])
    return ((eye(3) - K).inv() * (eye(3) + K)).applyfunc(simplify)
Ms = {"identity": eye(3), "mirror diag(1,-1,1)": Matrix.diag(1, -1, 1), "parity -1": -eye(3),
      "Cayley(1,2,3)": cayley(1, 2, 3), "Cayley(1/2,0,1) * mirror": cayley(R(1, 2), 0, 1)*Matrix.diag(1, 1, -1)}
for name, M in Ms.items():
    say(" B's frame off by", name, ": T = -M, max CHSH =", chsh_max(-M))
say(" no one i (run 2220 H, T = diag(-1,0,-1)): max CHSH =", chsh_max(Matrix.diag(-1, 0, -1)))
for (pv, qv) in [((1, 2, 0, -1), (3, 0, 1, 1)), ((2, 1, 1, 0), (0, 1, -1, 3))]:
    T = Tmat_real(realdiff(pv, qv))
    say(" no one i, generic real inputs", pv, qv, ": max CHSH =", chsh_max(T), "~", sp.N(chsh_max(T), 8))

# ---------------------------------------------------------------- T6
say("== T6: Gisin on the machine's two-level pair states")
lam = symbols('lam', real=True)
st = sp.cos(lam)*TP(k0, k0) + sp.sin(lam)*TP(k1, k1)
T = Matrix(3, 3, lambda i, j: simplify(sp.trigsimp((st.T*TP((sx, sy, sz)[i], (sx, sy, sz)[j])*st)[0])))
mA = Matrix([simplify((st.T*TP((sx, sy, sz)[i], eye(2))*st)[0]) for i in range(3)])
mB = Matrix([simplify((st.T*TP(eye(2), (sx, sy, sz)[i])*st)[0]) for i in range(3)])
say(" T =", T.applyfunc(sp.trigsimp).tolist(), " mA =", list(mA), " mB =", list(mB))
say(" outcome-independence defect T - mA mB^T =", (T - mA*mB.T).applyfunc(lambda e: sp.trigsimp(sp.simplify(e))).tolist(),
    " (zero iff sin 2 lam = 0); max CHSH = 2 sqrt(1 + sin^2 2 lam) (CRY-1655)")

open("<local-path>", "w").write("\n".join(out) + "\n")
