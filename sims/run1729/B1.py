import sys,json
sys.path.insert(0,"<local-path>")
from lib import *
from fractions import Fraction as Fr
x=sp.symbols('x')
vp={int(k):v for k,v in json.load(open('sims/run1729/vp_E8_60.json')).items()}
Ns=list(range(9,61))
cox={N:sp.Poly(cox_poly(N),x) for N in Ns}
P={N:sp.Poly(sp.expand(x**(N-2)*(x**3-x-1)+(x**3+x**2-1)),x) for N in Ns}
divs60=[d for d in range(1,61) if 60%d==0]
inv={}
def res(p,q): return int(sp.resultant(p,q))
phi={d:sp.Poly(sp.cyclotomic_poly(d,x),x) for d in range(1,121)}
for d in divs60+[8,9,18,24,36,40]:
    inv['Res(cox,Phi_%d)'%d]={N:res(cox[N],phi[d]) for N in Ns}
inv['cox(1)']={N:int(cox[N].eval(1)) for N in Ns}
inv['cox(-1)']={N:int(cox[N].eval(-1)) for N in Ns}
for nm_,pp in (('x^15+1',x**15+1),('x^30-1',x**30-1),('x^60-1',x**60-1),('x^15-1',x**15-1)):
    inv['Res(cox,%s)'%nm_]={N:res(cox[N],sp.Poly(pp,x)) for N in Ns}
# derivative norms: Norm of P_N'(zeta30) = Res(Phi_30, P_N') ; also of cox_N'
for d in (30,15,10,6,5,3):
    inv['Res(Phi_%d,P_N\')'%d]={N:res(phi[d],P[N].diff(x)) for N in Ns}
    inv['Res(Phi_%d,cox_N\')'%d]={N:res(phi[d],cox[N].diff(x)) for N in Ns}
# Taylor coefficients at x=1 (polynomial in N)
t=sp.symbols('t')
for j in range(0,10):
    inv['cox_N^(%d)(1)/j!'%j]={N:int(sp.Poly(sp.expand(cox[N].as_expr().subs(x,1+t)),t).coeff_monomial(t**j)) for N in Ns}
# pocket det D_h = Phi_h(1)|Res(Phi_h, cox/Phi_h)|
for h in (2,3,5,8,12,18,30,24,20,10,6,9,15,4,36):
    D={}
    for N in Ns:
        q,r=sp.div(cox[N],phi[h])
        D[N]= int(phi[h].eval(1))*abs(res(phi[h],q)) if r.is_zero else 0
    inv['D_pocket_h%d'%h]=D
# Gram of first k links in E_N form, det and index
def gram_n(N,k):
    CN=sp.Matrix(cartan_N(N)); V=sp.Matrix.hstack(*[sp.Matrix(link_vec(i,N)) for i in range(1,k+1)])
    return V.T*CN*V
inv['det Gram(n_1..n_q)']={N:int(gram_n(N,N-8).det()) for N in Ns}
inv['det Gram(n_1..n_{q-1})']={N:int(gram_n(N,N-9).det()) if N>9 else 1 for N in Ns}
json.dump({k:{str(a):b for a,b in v.items()} for k,v in inv.items()},open('sims/run1729/B_inv.json','w'))
# comparisons with Vp_{N-8+s}, s in -6..6 : exact equality count, constant ratio, residue-class ratio
print('invariants:',len(inv))
rows=[]
for name,v in inv.items():
    for s in range(-6,7):
        pts=[(N,v[N],vp.get(N-8+s)) for N in Ns if vp.get(N-8+s) is not None and N-8+s>=1]
        eq=sum(1 for N,a,b in pts if a==b); 
        rat=set(Fr(b,a) for N,a,b in pts if a!=0)
        nz=sum(1 for N,a,b in pts if a!=0)
        # per residue class mod 30 const ratio
        byr={}
        for N,a,b in pts:
            if a!=0: byr.setdefault(N%30,set()).add(Fr(b,a))
        constclasses=sum(1 for r,sset in byr.items() if len(sset)==1)
        rows.append((name,s,len(pts),eq,len(rat),constclasses,len(byr)))
best=sorted(rows,key=lambda r:(-r[3],r[4]))
print('top by equality count (name,shift,npts,#equal,#distinct ratios,#classes with const ratio/#classes):')
for r in best[:12]: print(r)
print('exact-identity (all pts equal):',[r for r in rows if r[3]==r[2] and r[2]>0])
print('constant ratio over all N:',[r for r in rows if r[4]==1])
print('classes all const-ratio but non const globally (partial):',[r for r in rows if r[5]==r[6] and r[4]>1 and r[6]<=30][:10])
