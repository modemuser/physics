"""run1617 part 4: two-tick walk (forward tetra even ticks, mirror tetra odd ticks, S each) vs the eight-link rule."""
import json, itertools, numpy as np, sympy as sp
R = {}
eps_plus = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s = np.array(eps_plus)/2.0
S = np.ones((4,4))/2 - np.eye(4)
def D(k, sign=1): return np.diag(np.exp(1j*sign*(s@k)))
def W(k): return D(k,-1)@S@D(k,1)@S          # odd tick (mirror) after even tick (forward);  one tick = D S
def U1(k): return D(k)@S
def U8(k):
    D8 = np.diag(np.concatenate([np.exp(1j*(s@k)), np.exp(-1j*(s@k))]))
    return D8@(np.ones((8,8))/4-np.eye(8))
def phases(U):
    return np.sort(np.angle(np.linalg.eigvals(U)))
rng = np.random.default_rng(7)
# 1 small-k: eigenphases of W per two ticks, omega per tick = phase/2
out=[]
for direction in [(1,0,0),(0,0,1),(1,1,0),(1,1,1),(1,2,3),(0.3,-1,0.7)]:
    d=np.array(direction,float); d/=np.linalg.norm(d)
    row={}
    for kk in (0.02,0.04):
        ph=phases(W(kk*d))
        row[kk]=[float(x) for x in ph]
    out.append((direction,row))
R['W_eigenphases_small_k']=[(d,{str(k):v for k,v in r.items()}) for d,r in out]
# leading coefficient: phase/(k) for the largest |phase|, expected 1 (omega=k/2 per tick)
lead=[]
for direction in [(1,0,0),(0,0,1),(1,1,0),(1,1,1),(1,2,3),(0.3,-1,0.7),(-2,1,5)]:
    d=np.array(direction,float); d/=np.linalg.norm(d); kk=1e-3
    ph=phases(W(kk*d)); lead.append([float(x/kk) for x in ph])
R['W_phase_over_k_leading(expect +-1,0,0 -> per tick omega=k/2)']=lead
# second-order of the middle pair: phase/k^2
sec=[]
for direction in [(1,0,0),(1,1,0),(1,1,1),(1,2,3)]:
    d=np.array(direction,float); d/=np.linalg.norm(d); kk=2e-2
    ph=phases(W(kk*d)); sec.append([direction,[float(x/kk**2) for x in ph]])
R['W_phase_over_k2']=sec
# 2 exact comparison: 8-link scalar law cos w = C ; eigenphases of U8
def C(k): return np.prod(np.cos(k/2))
cmp=[]
for _ in range(5):
    k=rng.uniform(-2,2,3)
    p8=np.sort(np.abs(np.angle(np.linalg.eigvals(U8(k)))))
    pW=np.sort(np.abs(np.angle(np.linalg.eigvals(W(k)))))
    cmp.append({'k':list(map(float,k)),'arccosC':float(np.arccos(C(k))),'U8_abs_phases':[float(x) for x in p8],'W_phases/2':[float(x)/2 for x in pW],'U1_phases':[float(x) for x in phases(U1(k))]})
R['compare_k_random']=cmp
# 3 does W equal the square of something? eigenvalues of W vs U8^2 restricted: compare multiset of cos(2*phase8)
# symbolic char poly of W with p_i=k.s_i  (sum p_i =0)
z1,z2,z3,z4=sp.symbols('z1 z2 z3 z4')
Ds=sp.diag(z1,z2,z3,z4); Dm=sp.diag(1/z1,1/z2,1/z3,1/z4)
Ss=sp.Matrix(4,4,lambda i,j: sp.Rational(1,2)-(1 if i==j else 0))
Ws=Dm*Ss*Ds*Ss
lam=sp.symbols('lam')
cp=sp.expand((lam*sp.eye(4)-Ws).det(method='berkowitz'))
coef=[sp.expand(cp.coeff(lam,j)) for j in range(5)]
R['W_charpoly_coeffs_(lam^0..lam^4) in z_i=exp(i k.s_i), z1 z2 z3 z4=1']=[str(c) for c in coef]
# numeric checks: det W =1 ; trace
for kv in [np.array([0.3,0.5,0.2]),np.array([1.1,-0.4,0.9])]:
    R.setdefault('detW',[]).append(float(abs(np.linalg.det(W(kv)))))
# tr W in terms of cos: 
kv=np.array([0.7,-0.3,1.2]); a,b,c_=kv/2
R['trW_numeric_vs_formulas']=[complex(np.trace(W(kv))).real, complex(np.trace(W(kv))).imag]
# compare with symbolic coefficient of lam^3
zz=np.exp(1j*(s@kv)); sub={z1:zz[0],z2:zz[1],z3:zz[2],z4:zz[3]}
R['coef_lam3_numeric']=[complex(coef[3].subs(sub)).real,complex(coef[3].subs(sub)).imag]
# isotropy test of the exact cos(omega_8)=C law along rays: compute min positive phase of U8 and of W/2 along rays
iso=[]
for direction in [(1,0,0),(1,1,0),(1,1,1),(1,2,3)]:
    d=np.array(direction,float); d/=np.linalg.norm(d)
    for kk in (0.05,0.5,1.5):
        k=kk*d
        w8=float(np.arccos(C(k)))
        wW=sorted([abs(float(x))/2 for x in np.angle(np.linalg.eigvals(W(k)))])
        iso.append({'dir':direction,'k':kk,'omega8':w8,'W_over2':wW})
R['iso']=iso
json.dump(R,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(R,indent=1,default=str)[:9000])
