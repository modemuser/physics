import sys; sys.path.insert(0,'<local-path>')
from lib4 import *
import itertools
OUT={}
N=13
T,C=Tmat(N)
Phi8=sp.Matrix(T.tolist())**4+sp.eye(N)
Vb=np.array(L0.int_kernel(Phi8),dtype=np.int64)
Amat=np.array([L0.split(v,N)[1] for v in Vb],dtype=float)   # rows: link coefficients a(b_i) (4 x 5)
OUT['rank of M-projection of V']=int(np.linalg.matrix_rank(Amat))
perms=list(itertools.permutations(range(5)))
res={}
for k in range(1,8):
    Tk=np.linalg.matrix_power(T,k)
    Aimg=np.array([L0.split(Tk@v,N)[1] for v in Vb],dtype=float)
    ok=[]
    for p in perms:
        Pm=np.eye(5)[list(p)]            # a -> a[p]
        for sgn in (1,-1):
            if np.abs(Aimg-sgn*Amat[:,list(p)]).max()<1e-9: ok.append((p,sgn))
    res[k]=len(ok)
OUT['number of signed link permutations pi with a(T^k v)=pi a(v) on the pocket basis, k=1..7']=res
print(res)
# eigenvalues of H=1+(T+T^-1)/sqrt2 on each island's pocket (exponents from runs 1700,1702,1703)
isl={'E9 Phi5':(5,[1,2,3,4]),'E13 Phi8':(8,[1,3,5,7]),'E18 Phi12':(12,[1,5,7,11]),'E25 Phi18':(18,[1,5,7,11,13,17]),'E38 Phi30':(30,[1,7,11,13,17,19,23,29])}
sp_={}
for nm,(n,ex) in isl.items():
    ev=sorted(set(round(1+np.sqrt(2)*np.cos(2*np.pi*m/n),6) for m in ex))
    sp_[nm]={'planes (distinct 1+sqrt2 cos(2 pi m/n))':ev,'number of planes':len(ev),'|trace of T+T^-1 on pocket|':float(sum(2*np.cos(2*np.pi*m/n) for m in ex))}
    # Koide Q for signed roots if three planes
    if len(ev)==3:
        r=np.array(ev); OUT_Q=float((r**2).sum()/r.sum()**2); sp_[nm]['Q=sum r^2/(sum r)^2 with signed r']=OUT_Q
        pos=r[r>0]
OUT['island family matrices']=sp_
for k,v in sp_.items(): print(k,v)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
