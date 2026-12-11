import sys,json
sys.path.insert(0,"<local-path>")
from lib import *
from sympy import factorint, mobius, totient, divisors
import math
x=sp.symbols('x'); y=sp.symbols('y'); kk=sp.symbols('k')
days=json.load(open('sims/run1729/D_days.json'))
def cdsum(d,h): 
    g=math.gcd(d,h); return int(mobius(h//g)*totient(h)//totient(h//g))
def disc_phi(h):
    f=sp.factorint(h); num=h**int(totient(h)); den=1
    for p in f: den*=p**(int(totient(h))//(p-1))
    return num//den
print('--- D: general law  Vp_{H n + r} = (Vp_phi/|disc Phi_h|) det(H n I + S_r), Gamma_r = Toeplitz c_h(i-j), H = h/2 (h even) or h (h odd)')
for nm,h in (('A4',5),('D5',8),('E6',12),('E7',18)):
    seq={int(k):v for k,v in days[nm]['seq'].items()}
    ph=int(totient(h)); H=h if h%2 else h//2
    lead=sp.Rational(seq[ph],disc_phi(h))
    bad=0;checked=0
    for k in range(ph,max(seq)+1):
        r=k%H; n=k//H
        Gm=sp.Matrix(r,r,lambda i,j:cdsum(abs(i-j),h)) if r>0 else sp.zeros(0,0)
        ch=(y*sp.eye(r)+Gm).det() if r>0 else 1
        # det((k-r)I_ph + S_r), S_r nonzero spectrum = Gamma_r
        val=sp.expand(sp.sympify(ch).subs(y,k-r))*sp.Integer(k-r)**(ph-r) if r<=ph else sp.cancel(sp.sympify(ch).subs(y,k-r)/sp.Integer(k-r)**(r-ph)) if k-r!=0 else None
        if val is None:
            # n=0 and r>phi: use polynomial division symbolically
            pol=sp.cancel(sp.sympify(ch).subs(y,kk-r)/(kk-r)**(r-ph)); val=pol.subs(kk,k)
        checked+=1
        if lead*val!=seq[k]: bad+=1
    print(nm,'h',h,'phi',ph,'Vp_phi',seq[ph],'disc Phi_h',disc_phi(h),'leading coeff',lead,'checked k=%d..%d'%(ph,max(seq)),'mismatches',bad)
# divisibility between days
e8={int(k):v for k,v in json.load(open('sims/run1729/vp_E8_60.json')).items()}
for nm in ('A4','D5','E6','E7'):
    s={int(k):v for k,v in days[nm]['seq'].items()}
    ks=[k for k in range(8,61) if k in s and s[k]!=0 and e8[k]%s[k]==0]
    print('E8 Vp_k divisible by',nm,'Vp_k at k in 8..60:',len(ks),'of',len([k for k in range(8,61) if k in s]), '(chance-level for small numbers)')
print('--- E: values and factorisations')
for k in (1,5,10,11,17,20,28,30,45,53,60):
    v=e8.get(k) if k in e8 else None
    print(' k',k,'N=%d'%(k+8),'Vp',v,factorint(v) if v else None)
# Vp_k for k up to 80 via quasi-polynomial law: use C_polys
polys={int(r):sp.sympify(s) for r,s in json.load(open('sims/run1729/C_polys.json')).items()}
disc=3**4*5**6
def VP(k): return sp.Rational(polys[k%15].subs(kk,k),disc)
print('Vp_53 =',VP(53),factorint(int(VP(53))),'; Vp_61?',VP(61),factorint(int(VP(61))),' Vp_60',VP(60),factorint(int(VP(60))))
print('check VP matches stored for k=8..60:',all(VP(k)==e8[k] for k in range(8,61)))
# E: cox of E19, E28, E36, E61 : cyclotomic factors
def cyc_factors(N):
    pc=sp.Poly(cox_poly(N),x); out=[];rest=pc
    for d in range(1,400):
        P=sp.Poly(sp.cyclotomic_poly(d,x),x)
        while True:
            q,r=sp.div(rest,P)
            if r.is_zero and rest.degree()>=P.degree() and P.degree()>0: rest=q; out.append(d)
            else: break
    return out,rest.degree()
for N in (9,13,18,19,25,28,36,38,53,61,68):
    cf,degrest=cyc_factors(N)
    print(' E%d: det=%d cyclotomic Phi_d factors d=%s ; degree of non-cyclotomic part %d'%(N,9-N,cf,degrest))
# muon guide on class polynomial
import mpmath as mp
mp.mp.dps=30
for r in (5,):
    f=sp.lambdify(kk,polys[r]/disc,'mpmath')
    for target in (16541.46,16541.44,16543.26,16625,16596):
        root=mp.findroot(lambda t:f(t)-target,20)
        print(' P_%d(k)=%s at real k = %s'%(r,target,mp.nstr(root,8)))
print(' P_5 slope at 20:',sp.diff(polys[5]/disc,kk).subs(kk,20), ' P_11 value at 20:',(polys[11]/disc).subs(kk,20), 'P_%d(20) others:'%0,[(r,float((polys[r]/disc).subs(kk,20))) for r in range(15)])
