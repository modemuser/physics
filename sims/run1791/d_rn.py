"""D. Reissner-Nordstrom as one table with a turn.
Candidate: 2w = 1 + u (count), tau = turn, psi^2 = (2w)^2 - tau^2, N psi^2 = 4 a w + tau^2 (2a = 1 - u),
A_t = 2 tau / psi^2.  Test Einstein-Maxwell G = 8 pi T (G = 1, Gaussian units) with sympy.
"""
import sympy as sp, json, itertools, mpmath as mp
t,x,y,z = sp.symbols('t x y z', real=True)
X = [t,x,y,z]

def christoffel(g):
    gi = g.inv()
    n = 4
    G = [[[0]*n for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                G[a][b][c] = sp.Rational(1,2)*sum(gi[a,d]*(sp.diff(g[d,b],X[c])+sp.diff(g[d,c],X[b])-sp.diff(g[b,c],X[d])) for d in range(n))
    return G

def ricci(g, Gm):
    n = 4
    R = sp.zeros(n)
    for b in range(n):
        for c in range(n):
            R[b,c] = sum(sp.diff(Gm[a][b][c],X[a]) for a in range(n)) - sum(sp.diff(Gm[a][b][a],X[c]) for a in range(n)) \
                + sum(Gm[a][a][d]*Gm[d][b][c] for a in range(n) for d in range(n)) - sum(Gm[a][c][d]*Gm[d][b][a] for a in range(n) for d in range(n))
    return R

def einstein_maxwell(N, psi2, At):
    g = sp.diag(-N**2, psi2**2, psi2**2, psi2**2)
    Gm = christoffel(g); R = ricci(g, Gm); gi = g.inv()
    Rs = sum(gi[a,b]*R[a,b] for a in range(4) for b in range(4))
    Gt = R - Rs*g/2
    A = [At,0,0,0]
    F = sp.zeros(4)
    for a in range(4):
        for b in range(4):
            F[a,b] = sp.diff(A[b],X[a]) - sp.diff(A[a],X[b])
    Fup = gi*F*gi
    F2 = sum(F[a,b]*Fup[a,b] for a in range(4) for b in range(4))
    T = sp.zeros(4)
    for m in range(4):
        for n in range(4):
            T[m,n] = (sum(F[m,a]*F[n,b]*gi[a,b] for a in range(4) for b in range(4)) - g[m,n]*F2/4)/(4*sp.pi)
    sqrtg = N*psi2**3   # sqrt(-g) = N psi^6
    maxw = [sum(sp.diff(sqrtg*Fup[a,b],X[a]) for a in range(4)) for b in range(4)]
    return Gt, T, maxw

out = {}
rho = sp.sqrt(x**2+y**2+z**2)
M, Q = sp.symbols('M Q', positive=True)

def fields(u, tau):
    psi2 = (1+u)**2 - tau**2
    N = (1 - u**2 + tau**2)/psi2
    At = 2*tau/psi2
    return N, psi2, At

# (i) one body
u = M/(2*rho); tau = Q/(2*rho)
N, psi2, At = fields(u, tau)
Gt, T, maxw = einstein_maxwell(N, psi2, At)
pt = {x: sp.Rational(3,2), y: sp.Rational(-2,3), z: sp.Rational(5,4), M: sp.Rational(7,10), Q: sp.Rational(1,3)}
res_one = max(abs(sp.N((Gt[a,b]-8*sp.pi*T[a,b]).subs(pt), 30)) for a in range(4) for b in range(4))
mx_one = max(abs(sp.N(m.subs(pt),30)) for m in maxw)
# exact symbolic check of two components
s00 = sp.simplify((Gt[0,0]-8*sp.pi*T[0,0]))
s11 = sp.simplify((Gt[1,1]-8*sp.pi*T[1,1]))
print('one body: max |G - 8 pi T| at a rational point:', res_one, ' maxwell:', mx_one, ' simplify 00, 11:', s00, s11)
# areal radius and the textbook form
r_areal = sp.simplify(rho*psi2)
f = sp.simplify((N**2).subs({x:sp.Symbol('R',positive=True),y:0,z:0}))
Rr = sp.Symbol('R', positive=True)
chk = sp.simplify(N**2 - (1 - 2*M/r_areal + Q**2/r_areal**2))
print('N^2 - (1 - 2M/r + Q^2/r^2) =', chk, '  r = rho psi^2 =', sp.factor(r_areal))
chkA = sp.simplify(At - Q/r_areal)
print('A_t - Q/r =', chkA)
out['one_body'] = dict(max_residual=str(res_one), maxwell=str(mx_one), G00_res=str(s00), G11_res=str(s11), N2_vs_RN=str(chk), At_vs_Q_over_r=str(chkA))

# (ii)/(iii) two bodies on the z axis at +-A
Aa = sp.Rational(1)
M1, M2, Q1, Q2 = sp.symbols('M1 M2 Q1 Q2', real=True)
r1 = sp.sqrt(x**2+y**2+(z+Aa)**2); r2 = sp.sqrt(x**2+y**2+(z-Aa)**2)
u2 = M1/(2*r1) + M2/(2*r2); tau2 = Q1/(2*r1) + Q2/(2*r2)
N2, psi22, At2 = fields(u2, tau2)
Gt2, T2, maxw2 = einstein_maxwell(N2, psi22, At2)
def resid(vals, P):
    sub = dict(vals); sub.update(P)
    E = [[sp.N((Gt2[a,b]-8*sp.pi*T2[a,b]).subs(sub), 25) for b in range(4)] for a in range(4)]
    Mx = [sp.N(m.subs(sub),25) for m in maxw2]
    return E, Mx
P = {x: sp.Rational(3,10), y: sp.Rational(1,5), z: sp.Rational(1,7)}
cases = {'MP (Q=M)': {M1:sp.Rational(1,5),M2:sp.Rational(3,10),Q1:sp.Rational(1,5),Q2:sp.Rational(3,10)},
         'generic': {M1:sp.Rational(1,5),M2:sp.Rational(3,10),Q1:sp.Rational(1,10),Q2:sp.Rational(-1,7)},
         'proportional Q=M/2': {M1:sp.Rational(1,5),M2:sp.Rational(3,10),Q1:sp.Rational(1,10),Q2:sp.Rational(3,20)},
         'neutral': {M1:sp.Rational(1,5),M2:sp.Rational(3,10),Q1:0,Q2:0}}
out['two_bodies'] = {}
for name, vals in cases.items():
    E, Mx = resid(vals, P)
    mE = max(abs(E[a][b]) for a in range(4) for b in range(4)); mM = max(abs(m) for m in Mx)
    print(name, ': max |G - 8 pi T| =', mE, ' (00:', E[0][0], ') maxwell', mM)
    out['two_bodies'][name] = dict(maxres=str(mE), res00=str(E[0][0]), maxwell=str(mM),
                                   comps={f'{a}{b}': str(E[a][b]) for a in range(4) for b in range(a,4)})

# weighted stress flux through the mid plane z = 0 (and z = 0.3): (1/8pi) int N psi^2 (G_zz - 8 pi T_zz) dx dy
rr = sp.Symbol('rr', positive=True)
def flux(vals, z0):
    W = (N2*psi22*(Gt2[3,3]-8*sp.pi*T2[3,3]))
    Wn = W.subs(vals).subs({y:0, z:z0})
    fn = sp.lambdify(x, Wn, 'mpmath')
    mp.mp.dps = 25
    I = mp.quad(lambda r: 2*mp.pi*r*fn(r), [0, 0.5, 1, 2, 5, 20, mp.inf])
    return I/(8*mp.pi)
out['flux'] = {}
for name, vals in [('neutral', cases['neutral']), ('generic', cases['generic']), ('MP (Q=M)', cases['MP (Q=M)']),
                   ('proportional Q=M/2', cases['proportional Q=M/2'])]:
    for z0 in (0, sp.Rational(3,10)):
        F = flux(vals, z0)
        m1,m2,q1,q2 = [float(vals[s]) for s in (M1,M2,Q1,Q2)]
        lead = (m1*m2 - q1*q2)/4.0   # d = 2
        print(f'flux {name} z0={z0}: {mp.nstr(F,15)}   (M1M2 - Q1Q2)/d^2 = {lead}')
        out['flux'][f'{name} z0={z0}'] = dict(flux=mp.nstr(F,20), lead=lead)
json.dump(out, open('<local-path>','w'), indent=1)
