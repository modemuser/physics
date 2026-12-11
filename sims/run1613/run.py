import itertools, json, numpy as np, sympy as sp
from fractions import Fraction as F
R = {}
# --- M in the n-basis
G = sp.Matrix(4,4,lambda i,j: 0 if i==j else -1)
R['gram_det'] = int(G.det())
# future-null lattice vectors with time unit sum(a)=1 : Q(a) = sum a^2 - (sum a)^2
sols=[a for a in itertools.product(range(-3,4),repeat=4) if sum(a)==1 and (np.array(a)@np.array(G.tolist(),dtype=int)@np.array(a))==0]
R['future_null_at_one_tick']=sols
# space parts
eps_plus=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=[tuple(F(e,2) for e in ep) for ep in eps_plus]
R['sum_s']=[str(sum(x[k] for x in s)) for k in range(3)]
# time-reflected / parity images w/4 - s_i : coordinates in n-basis
imgs=[]
for i in range(4):
    # a with sum=1 and sum a_j s_j = -s_i ; a = -e_i + t(1,1,1,1), sum=-1+4t=1 -> t=1/2
    a=[F(-1 if j==i else 0)+F(1,2) for j in range(4)]
    imgs.append([str(x) for x in a])
R['parity_images_n_coords']=imgs
# Z4 class of A3* points (x in (1/2)Z^3: integer or all half-integer)
def cls(x):
    if all(c.denominator==1 for c in x):
        return 0 if sum(int(c) for c in x)%2==0 else 2
    h=F(1,2); d=[c-h for c in x]; return 1 if sum(int(c) for c in d)%2==0 else 3
R['class_s_i']=[cls(x) for x in s]
# reachable slices after k ticks (forward n_i only)
pts={(F(0),F(0),F(0))}; slices=[]
for k in range(1,7):
    pts={tuple(p[c]+si[c] for c in range(3)) for p in pts for si in s}
    cl=sorted({cls(p) for p in pts}); par=sorted({(2*p[0])%2 for p in pts})
    slices.append({'k':k,'npoints':len(pts),'classes':cl,'old_par_n0_parity':[int(x) for x in par]})
R['slices']=slices
# all 8 triples: old forward-time set vs M: space of the other four
R['second_tetrahedron_is_minus_s']=[tuple(-c for c in x) and [str(-c) for c in x] for x in s]
# old step sites: n=2x; is a third step (1,0,0) old = (1/2,0,0) in A3*? 
R['third_step_in_A3star']=cls((F(1,2),F(0),F(0))) if False else False
# --- spin
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
I2=np.eye(2)
P=lambda a,e:(I2+e*sig[a])/2
Ap=sum(P(0,e1)@P(1,e2)@P(2,e3) for e1,e2,e3 in itertools.product([1,-1],repeat=3) if e1*e2*e3==1)
Am=sum(P(0,e1)@P(1,e2)@P(2,e3) for e1,e2,e3 in itertools.product([1,-1],repeat=3) if e1*e2*e3==-1)
R['A_plus']=[[str(np.round(x,6)) for x in r] for r in Ap]
R['A_minus']=[[str(np.round(x,6)) for x in r] for r in Am]
R['tr_each_triple']=sorted({str(np.round(np.trace(P(0,e1)@P(1,e2)@P(2,e3)),6)) for e1,e2,e3 in itertools.product([1,-1],repeat=3) if e1*e2*e3==1})+['|']+sorted({str(np.round(np.trace(P(0,e1)@P(1,e2)@P(2,e3)),6)) for e1,e2,e3 in itertools.product([1,-1],repeat=3) if e1*e2*e3==-1})
# w(p) = prod exp(i p_a sigma_a) ; compare with sum_eps P_eps e^{i p.eps} (ordering x,y,z, the shift commutes)
rng=np.random.default_rng(1); err=0; err_r=0
for _ in range(200):
    p=rng.uniform(-3,3,3)
    U=[np.cos(p[a])*I2+1j*np.sin(p[a])*sig[a] for a in range(3)]
    w=U[0]@U[1]@U[2]
    w2=sum(P(0,e1)@P(1,e2)@P(2,e3)*np.exp(1j*(p[0]*e1+p[1]*e2+p[2]*e3)) for e1,e2,e3 in itertools.product([1,-1],repeat=3))
    err=max(err,np.abs(w-w2).max())
    c=np.cos(p); sn=np.sin(p); r=c.prod()+sn.prod()
    Sp=sum(np.exp(1j*(p[0]*e1+p[1]*e2+p[2]*e3)) for e1,e2,e3 in eps_plus)/4
    err_r=max(err_r,abs(r-(( (1+1j)*Sp).real)), abs(r-np.trace(w).real/2))
R['max_err_w_projector_expansion']=err
R['max_err_r_equals_Re((1+i)S_plus)']=err_r
# M-tick symbol |S4|^2 vs r^2
p=rng.uniform(-3,3,3); c=np.cos(p); sn=np.sin(p)
R['r2_minus_absS4_sq_equals_2cccsss']=float((c.prod()+sn.prod())**2-(c.prod()**2+sn.prod()**2)-2*c.prod()*sn.prod())
# shells of A3*
pts=[(F(a,2),F(b,2),F(c,2)) for a in range(-8,9) for b in range(-8,9) for c in range(-8,9)]
pts=[x for x in pts if (all(v.denominator==1 for v in x) or all(v.denominator==2 for v in x))]
from collections import Counter
sh=Counter(str(sum(v*v for v in x)) for x in pts if 0<sum(v*v for v in x)<=3)
R['A3star_shells_norm:count']=dict(sh)
# second shell = s_i+s_j
R['second_shell_from_two_forward_links']=sorted({tuple(str(s[i][k]+s[j][k]) for k in range(3)) for i in range(4) for j in range(4) if i!=j})
# Watson BCC
import mpmath as mp
R['Watson_BCC_Gamma14^4/(4pi^3)']=str(mp.gamma(0.25)**4/(4*mp.pi**3))
f=lambda x,y: 1/mp.sqrt(max(mp.mpf('1e-30'),1-mp.cos(x)**2*mp.cos(y)**2))
mp.mp.dps=15
R['Watson_BCC_numeric_(1/pi^2)intint']=str(mp.quad(f,[0,mp.pi/2],[0,mp.pi/2])*4/mp.pi**2)
# symbol of the 8 min vectors = prod cos
k=rng.uniform(-3,3,3)
R['lambda8_minus_prodcos_half_k']=float(abs(sum(np.exp(1j*sum(k[a]*e[a]/2 for a in range(3))) for e in itertools.product([1,-1],repeat=3))/8-np.prod(np.cos(k/2))))
json.dump(R,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(R,indent=1,default=str))
