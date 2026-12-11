from common import *
import json
out={}
# 1. spectrum at generic k, rank, J^2
for k in KS[:4]:
    V=VL(k); J,s,r=canonJ(V); ph=np.sort(np.angle(np.linalg.eigvals(V)))
    P=-J@J
    print("k",np.round(k,2),"rank",r,"phases",np.round(ph,4),"|J^2+P|",abs(J@J+P).max(),"|[J,V]|",abs(J@V-V@J).max(),"min sin phi",s.min())
# static eigenvectors real? check +1 and -1 eigenspaces dimension
for k in KS[:3]:
    V=VL(k); e=np.linalg.eigvals(V); print("n(+1)",(abs(e-1)<1e-7).sum(),"n(-1)",(abs(e+1)<1e-7).sum())
# 2. phases near 0 or pi: sample for min |sin phi| over moving
mins=[]
for _ in range(2000):
    k=rng.uniform(-np.pi,np.pi,3)*2; V=VL(k); e=np.angle(np.linalg.eigvals(V)); e=e[abs(np.sin(e))>1e-6]; mins.append(abs(np.sin(e)).min())
print("min over samples of smallest moving |sin phi|",min(mins))
# 3. small-k limit of J(k): direction k^, scale lam
def Jk(k): return canonJ(VL(k),tol=1e-6)[0]
for khat in ([1,0,0],[1,1,1],[1,2,3]):
    kh=np.array(khat,float); kh/=np.linalg.norm(kh)
    Js=[]
    for lam in (1e-1,1e-2,1e-3):
        J,s,r=canonJ(VL(lam*kh),tol=1e-6); Js.append(J)
    print("khat",np.round(kh,3),"rank",canonJ(VL(1e-2*kh),1e-6)[2],"|J(1e-2)-J(1e-3)|",abs(Js[1]-Js[2]).max(),"|J(1e-1)-J(1e-2)|",abs(Js[0]-Js[1]).max())
# candidates: helicity-like k^.L on each block, k^.R, with projection on the moving space
def cmp(kh,lam=1e-3):
    V=VL(lam*kh); J,s,r=canonJ(V,1e-6); Pm=-J@J
    cands={'khat.L (both blocks)':np.kron(np.eye(2),sum(kh[a]*L3[a] for a in range(3))),
           'khat.R (both blocks)':np.kron(np.eye(2),sum(kh[a]*Rr[a] for a in range(3))),
           'Rev khat.L':Rv@np.kron(np.eye(2),sum(kh[a]*L3[a] for a in range(3))),
           'Z khat.L (fwd/bwd signs)':np.diag(np.r_[np.ones(4),-np.ones(4)])@np.kron(np.eye(2),sum(kh[a]*L3[a] for a in range(3)))}
    res={}
    for nm,C in cands.items():
        Cp=Pm@C@Pm; n=np.linalg.norm(Cp)
        if n<1e-9: res[nm]=None; continue
        # best scalar s: J ~ s Cp
        sc=np.trace(J.T@Cp)/np.trace(Cp.T@Cp); res[nm]=(float(sc),float(np.linalg.norm(J-sc*Cp)/np.linalg.norm(J)))
    return res
for khat in ([1,0,0],[1,1,1],[1,2,3]):
    kh=np.array(khat,float); kh/=np.linalg.norm(kh); print("candidates for",np.round(kh,3)); 
    for nm,v in cmp(kh).items(): print("   ",nm,v)
out['note']='see lab notes'
json.dump(out,open('tC_results.json','w'))
