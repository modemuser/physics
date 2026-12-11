import pickle, sympy as sp, mpmath as mp
from fractions import Fraction
mp.mp.dps = 50
A = pickle.load(open("asym.pkl", "rb"))
n1,n2,n3 = sp.symbols('n1 n2 n3')
fs = {m: sp.lambdify((n1,n2,n3), sp.sympify(s, locals={'n1':n1,'n2':n2,'n3':n3}), 'mpmath') for m, s in A.items()}
pts = [(1,0,0),(1,1,0),(1,1,1),(2,1,0),(3,2,1),(1,2,2),(3,1,1),(5,3,1),(1,4,2),(2,5,3),(7,2,1),(4,3,3)]
def invs(p):
    N2 = mp.mpf(sum(x*x for x in p)); u2 = [x*x/N2 for x in p]
    return u2[0]*u2[1]+u2[0]*u2[2]+u2[1]*u2[2], u2[0]*u2[1]*u2[2]
for m, mons in [(1, ['1','a']), (2, ['1','a','b','a^2']), (3, ['1','a','b','a^2','ab','a^3','b^2'])]:
    rows=[]; rhs=[]
    for p in pts:
        a, b = invs(p)
        val = {'1':1,'a':a,'b':b,'a^2':a*a,'ab':a*b,'a^3':a**3,'b^2':b*b}
        rows.append([val[k] for k in mons])
        nrm = mp.sqrt(sum(x*x for x in p))
        rhs.append(fs[m](*[mp.mpf(x) for x in p])*nrm**(2*m+1)*mp.pi)  # pi*g_m(u)
    Mx = mp.matrix(rows); y = mp.matrix(rhs)
    sol = mp.lu_solve(Mx, y)   # least squares
    resid = max(abs(v) for v in (Mx*sol - y))
    fr = [Fraction(str(mp.nstr(c, 30))).limit_denominator(10**8) for c in sol]
    print("m =", m, "pi g_m(u) =", " + ".join(f"({f})*{k}" for f, k in zip(fr, mons)), " resid", mp.nstr(resid, 3), " rational check", [mp.nstr(abs(mp.mpf(f.numerator)/f.denominator - c), 2) for f, c in zip(fr, sol)])
