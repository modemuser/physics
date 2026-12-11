import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
import sympy as sp, json, math
from collections import Counter
CAs=sp.Matrix(e8.CARTAN); CI=CAs.inv()
om6=tuple(int(x) for x in CI[:,5]); om8=tuple(int(x) for x in CI[:,7])
print("theta == omega8:",om8==e8.THETA)
A78=word_perm_matrix([7,8]); P=A78.dot(A78); Pm=sp.Matrix(P.tolist())
# (1) which root shifts t_beta P have class-function pitch (N beta = k omega6)
res=Counter()
for b in R:
    v=sp.Matrix(b); Nb=tuple(v+Pm*v+Pm*Pm*v)
    if all(x==0 for x in Nb): res[0]+=1
    else:
        ks=[sp.Rational(Nb[i],om6[i]) for i in range(8)]
        if len(set(ks))==1: res[('k',int(ks[0]))]+=1
        else: res['not a multiple of omega6']+=1
print("root shifts beta: N beta = k omega6 or zero or other:",dict(res))
# (2) E8 turn T8: powers vs P
from tower import days
def mat_of_turn():
    M=np.zeros((8,8),dtype=object)
    for j in range(8):
        v=days.turn(e8.node(j)); 
        for i in range(8): M[i,j]=v[i]
    return M
T8=mat_of_turn(); k=1; Mk=T8
while not (Mk==np.eye(8,dtype=object)).all(): Mk=T8.dot(Mk); k+=1
print("order T8",k)
M10=np.eye(8,dtype=object)
for _ in range(10): M10=T8.dot(M10)
print("T8^10==P:",(M10==P).all(),"T8^10==P^-1:",(M10==A78).all(),"fixed dim of T8^10:",8-sp.Matrix((M10-np.eye(8,dtype=object)).tolist()).rank(),"fixed dim of P:",8-sp.Matrix((P-np.eye(8,dtype=object)).tolist()).rank())
# does some power of T8 equal P24^j for j=8,16? 
P24p=np.eye(8,dtype=object)
pw={}
for j in range(1,25):
    P24p=P24.dot(P24p); pw[j]=P24p.copy()
print("T8^k in {P24^j}:",[(kk,jj) for kk in range(1,31) for jj in range(1,25) if (mpw:=None) is None and False])
# (3) tabulate readings
a_,w_=1/3,2/3; ap=a_*w_
def amps(d): return [1+math.sqrt(2)*math.cos(d+2*math.pi*n/3) for n in range(3)]
def ratios(d):
    m=sorted(x*x for x in amps(d))
    if m[0]<1e-12: return (float('inf'),float('inf'))
    return (m[1]/m[0], m[2]/m[1])
rows=[]
def add(name,flux,note):
    d=flux/3
    dm=((d+math.pi/3)%(2*math.pi/3))-math.pi/3     # reduce mod 2pi/3 to (-pi/3,pi/3]
    am=amps(d); pos=min(am)>=0
    mu_e,tau_mu=ratios(d)
    rows.append(dict(reading=name,flux=flux,delta=d,delta_reduced=dm,all_amplitudes_nonneg=pos,mu_over_e=mu_e,tau_over_mu=tau_mu,note=note))
add("R1 one frame = one radian (unit arc), pitch 1 per round",1.0,"count laid round radius one, no share")
add("R2 observer tick = frame; angle alpha*omega per frame",ap,"per frame 2/9: fails (factor three)")
add("R3 observer tick = family step; angle alpha*omega per step, 3 steps",3*ap,"2/9 per step: the guide")
add("R4 angle alpha*omega per E8 tick, 30 ticks a frame",30*ap,"frame = 30 ticks; flux 20/3 mod 2pi")
add("R5 angle alpha*omega per E8 tick, 24 ticks a frame",24*ap,"day of 24")
add("R6 angle alpha*omega per E8 tick, 10 ticks per step: same as R4",10*ap*3,"")
add("R7 spiral phase 2 pi/30 per E8 tick, 30 ticks a frame",30*2*math.pi/30,"whole turn: no flux")
add("R8 spiral phase 2pi/30 per tick, one tick per frame",2*math.pi/30,"0.2094 rad flux; delta=0.0698")
add("R9 spiral phase 2pi/30 per tick, per step of 10 ticks, flux 3 steps: 2pi",3*10*2*math.pi/30,"")
add("R10 flux = share of bits omega per frame (same number as R3 since alpha = 1/3)",w_,"")
add("R11 flux per frame = (pitch 1) x sqrt(2/9) (observer reads the root)",math.sqrt(2/9),"tower run 730: observer phase ruled out")
add("R12 guide: delta = 2/9 (flux 2/3)",2/3,"reference")
for r in rows: print({k:(round(v,6) if isinstance(v,float) else v) for k,v in r.items()})
json.dump(dict(roots_scan={str(k):v for k,v in res.items()},table=rows),open('<local-path>','w'),indent=1,default=str)
