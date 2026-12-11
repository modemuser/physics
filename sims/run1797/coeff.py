"""Run 1797 part B: k1, k2 in terms of the own masses m_i (the notes' definition E_int = M_tot - m1 - m2 = -k1 m1m2/d + k2 m1m2(m1+m2)/d^2 + ...)"""
import sympy as sp, json
a1,a2,m1,m2,lam = sp.symbols('a1 a2 m1 m2 lam', positive=True)
d = 1/lam
B1 = a1*(2*d+a1-a2)/(2*d+a1+a2); B2 = a2*(2*d+a2-a1)/(2*d+a1+a2)
A = a1+a2
Mg00 = (A+B1+B2)/2
u1 = a2*lam/2; u2 = a1*lam/2
N1 = (1-B2*lam/2)/(1+a2*lam/2); N2 = (1-B1*lam/2)/(1+a1*lam/2)
defs = {
 'C2 spatial monopole  m_i = a_i(1+a_j/2d)': (a1*(1+u1), a2*(1+u2)),
 'C3 clock-redshift   m_i = a_i(1+u_i)/(1-u_i)': (a1*(1+u1)/(1-u1), a2*(1+u2)/(1-u2)),
 'clock amount over local rate m_i = b_i/N_i (= a_i)': (B1/N1, B2/N2),
 'C8 marking net      a_i = m_i(1-a_j/2d)': (a1/(1-u1), a2/(1-u2)),
 'C8 at the clock count b_i = m_i(1-b_j/2d)': (B1/(1-B2*lam/2), B2/(1-B1*lam/2)),
}
tots = {'ruler A=a1+a2': A, 'g00 (A+B)/2': Mg00, 'clock B=b1+b2': B1+B2}
res = {}
def inv(f1, f2, n=4):
    # solve f_i(a1,a2) = m_i for a_i as series in lam
    s1, s2 = m1, m2
    for _ in range(n+1):
        e1 = sp.series(f1.subs({a1:s1,a2:s2},simultaneous=True),lam,0,n).removeO()
        e2 = sp.series(f2.subs({a1:s1,a2:s2},simultaneous=True),lam,0,n).removeO()
        s1 = sp.expand(s1 + (m1 - e1)); s2 = sp.expand(s2 + (m2 - e2))
        s1 = sp.series(s1,lam,0,n).removeO(); s2 = sp.series(s2,lam,0,n).removeO()
    return s1, s2
for dn,(f1,f2) in defs.items():
    s1,s2 = inv(f1,f2)
    for tn,T in tots.items():
        E = sp.expand(sp.series(sp.simplify(T.subs({a1:s1,a2:s2},simultaneous=True)) - m1 - m2, lam, 0, 3).removeO())
        k1 = sp.simplify(-E.coeff(lam,1)/(m1*m2)); k2 = sp.simplify(E.coeff(lam,2)/(m1*m2*(m1+m2)))
        res[dn+' | total '+tn] = {'E_int':str(E),'k1':str(k1),'k2':str(k2)}
        print(dn,'|',tn,'| k1 =',k1,' k2 =',k2, flush=True)
json.dump(res, open('<local-path>','w'), indent=1)
