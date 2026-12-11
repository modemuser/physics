import sympy as sp, json
from sympy import symbols, Poly, ZZ, cyclotomic_poly
x=symbols('x')
exec(open('run.py').read().split("cyc={m")[0])   # reuse coxpoly
res={}
# 1 closed formula (E_n: n>=3): [x^(n-2)(x^3-x-1)+(x^3+x^2-1)]/(x-1)
ok=[]
for n in range(3,41):
    f=sp.cancel((x**(n-2)*(x**3-x-1)+(x**3+x**2-1))/(x-1))
    ok.append(sp.expand(f-coxpoly(n).as_expr())==0 or sp.expand(f*1-coxpoly(n).as_expr())==0)
print('closed formula matches charpoly n=3..40:',all(ok)); res['closed_formula_ok_3_40']=all(ok)
# 2 cyclotomic divisibility from formula up to n=300, all m up to 200
H=[2,3,5,8,12,18,30]; found={}
cyc={m:Poly(cyclotomic_poly(m,x),x) for m in range(1,201)}
for n in range(3,301):
    P=Poly(sp.cancel((x**(n-2)*(x**3-x-1)+(x**3+x**2-1))/(x-1)),x)
    for m in range(1,201):
        if m==1: continue
        if sp.rem(P,cyc[m])==0: found.setdefault(m,[]).append(n)
print({m:v[:8] for m,v in found.items()})
bad=[m for m in found if m not in H]; print('cyclotomic m outside list (m<=200, n<=300):',bad)
pat={m:sorted({n%m for n in v}) for m,v in found.items()}; print('residues',pat)
res['residues_n_mod_m_to_300']=pat; res['first_n']={str(m):v[:4] for m,v in found.items()}
# combos by CRT-like search
def first(ms,lim=300): return [n for n in range(3,lim) if all(n in found[m] for m in ms)][:3]
for ms in [[2,3,5],[2,3,5,8],[2,3,5,8,12],[3,5,8],[2,3,5,8,12,18,30],[2,8],[3,12],[5,8]]:
    print(ms,first(ms))
res['combos']={str(ms):first(ms) for ms in [[2,3,5],[2,3,5,8],[3,5,8],[2,3,8],[5,8,12]]}
# 3 Lehmer vs sqrt5
L=Poly(x**10+x**9-x**7-x**6-x**5-x**4-x**3+x+1,x)
print('irreducible',L.is_irreducible,'disc',sp.discriminant(L.as_expr(),x))
wit=None
for p in sp.primerange(7,400):
    if sp.legendre_symbol(5,p)==-1 and L.discriminant()%p!=0:
        fl=sp.factor_list(L.as_expr(),modulus=p)[1]
        degs=[sp.degree(f,x) for f,e in fl]
        if any(d%2 for d in degs): wit=(p,degs); break
print('witness prime (5 nonresidue, odd-degree factor):',wit); res['lehmer_no_sqrt5_witness']=wit
# 4 limit
import numpy as np
for n in (40,100,200):
    P=Poly(sp.cancel((x**(n-2)*(x**3-x-1)+(x**3+x**2-1))/(x-1)),x)
    r=np.roots([float(c) for c in P.all_coeffs()]); print(n,max(abs(r)))
pl=max(np.roots([1,0,-1,-1]).real); print('plastic',pl)
res['plastic']=float(pl)
json.dump(res,open('results2.json','w'),default=str,indent=1)
