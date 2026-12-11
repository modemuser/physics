import numpy as np, sympy as sp, itertools, json
from sympy.combinatorics import Permutation
pairs = list(itertools.combinations(range(5),2))
def eps(p): return Permutation(list(p)).signature()
def hodge(Hs):
    """5x10: M[a,{b,c}] = eps(a,b,c,d,e) Hs[d,e], d<e the complement"""
    M = sp.zeros(5,10) if isinstance(Hs, sp.MatrixBase) else np.zeros((5,10),dtype=complex)
    for a in range(5):
        for n,(b,c) in enumerate(pairs):
            if a in (b,c): continue
            d,e = [k for k in range(5) if k not in (a,b,c)]
            M[a,n] = eps((a,b,c,d,e))*Hs[d,e]
    return M
x,y,xb,yb = sp.symbols('x y xb yb')
F = {1:x,2:y,3:-y,4:-x}
Hc = sp.Matrix(5,5,lambda a,b: 0 if a==b else F[(b-a)%5])
M = hodge(Hc)
# identity check symbolic, with general skew symbols
h = {p: sp.Symbol('h%d%d'%p) for p in pairs}; hb = {p: sp.Symbol('hb%d%d'%p) for p in pairs}
Hg = sp.Matrix(5,5,lambda a,b: 0 if a==b else (h[(a,b)] if a<b else -h[(b,a)]))
Hgb= sp.Matrix(5,5,lambda a,b: 0 if a==b else (hb[(a,b)] if a<b else -hb[(b,a)]))
Mg = hodge(Hg); Mgb = hodge(Hgb)
s2 = sum(h[p]*hb[p] for p in pairs)
lhs = (Mg*Mgb.T).applyfunc(sp.expand)            # M M^dag  (Mgb = conj entries)
rhs = (s2*sp.eye(5) - Hg*(Hgb.T)).applyfunc(sp.expand)
print('Hodge dual: M M^dag = s^2 I - h h^dag (symbolic, general 10 amplitudes):', (lhs-rhs)==sp.zeros(5,5))
# Fourier blocks of the circulant (x,y): spectrum
Mn = np.array(M.subs({x:0.7,y:-0.3}).tolist(), dtype=float)
print('numeric circulant singular values', np.round(np.linalg.svd(Mn,compute_uv=False),6))
phi=(1+5**.5)/2
a_ = 5**.5*abs(0.7*np.cos(np.arctan(1/phi))+(-0.3)*np.sin(np.arctan(1/phi))); b_=5**.5*abs(0.7*np.sin(np.arctan(1/phi))-(-0.3)*np.cos(np.arctan(1/phi)))
print('closed form a,b', a_, b_, ' s0', np.hypot(a_,b_), 'sqrt(5(x^2+y^2))', np.sqrt(5*(0.49+0.09)))
# 5-momentum content of circulant: eigenvalues of skew circulant 2i[x sin(2 pi m/5)+y sin(4 pi m/5)]
for m in (1,2): print('m',m, 2*abs(0.7*np.sin(2*np.pi*m/5)+(-0.3)*np.sin(4*np.pi*m/5)))
for nm,R in (('Hg Hgb^T',Hg*Hgb.T),('Hgb Hg^T',Hgb*Hg.T),('Hg^T Hgb',Hg.T*Hgb),('Hgb^T Hg',Hgb.T*Hg)):
    print(nm, (lhs-(s2*sp.eye(5)-R).applyfunc(sp.expand))==sp.zeros(5,5))
print((lhs-rhs)[0,1], '|', lhs[0,1], '|', rhs[0,1])
