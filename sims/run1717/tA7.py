from lib17 import *
import json
# (1) R_a V'_n R_a^-1 : n=a -> V'_n ; n != a -> -(V' with D->Rev D Rev)
rng=np.random.default_rng(5); k=rng.uniform(-2,2,3)
for a in range(3):
    Ra=np.kron(np.eye(2),Rr[a])
    for n in range(3):
        V=V1(n,k); Vsw=Rv@(Rv@blockD(k)@Rv)@Sa(n)
        print('a',a,'n',n,'R_a V R_a^-1 = V:',round(abs(Ra@V@Ra.T-V).max(),3),' = -Vsw:',round(abs(Ra@V@Ra.T+Vsw).max(),3))
# (2) IIb first order speeds table
dirs={'x':[1,0,0],'y':[0,1,0],'z':[0,0,1],'(1,1,0)':[1,1,0],'(1,1,1)':[1,1,1],'(1,2,3)':[1,2,3]}
res={}
for hops,d in (((0,1,2),0),((0,1,2),1),((0,1,2),2),((2,1,0),0)):
    f=lambda k:TIIb(k,hops,d,'fwd'); nm='IIb %s fwd d%d'%(''.join('xyz'[a] for a in hops),d)
    row={}
    for dn,v in dirs.items():
        v=np.array(v,float); v/=np.linalg.norm(v); P=np.sort(np.abs(np.angle(np.linalg.eigvals(f(1e-5*v)))))[::2]/1e-5
        row[dn]=np.round(P,4).tolist()
    # max group speed over random k, bands by finite difference of sorted phases (nondegenerate only approx): use |dw/dk| of eigenphases by perturbation theory
    mx=0
    for _ in range(400):
        k=rng.uniform(-3,3,3); T=f(k); ew,vv=np.linalg.eig(T)
        # first order: dw_j/dk_a = Im( v^dag T^-1 dT v ) for nondegenerate eigen; use the normalized left/right eigvec (T unitary => orthonormal)
        for a in range(3):
            dk=1e-6*np.eye(3)[a]; dT=(f(k+dk)-f(k-dk))/(2e-6)
            for j in range(8):
                if np.min(np.abs(ew[j]-np.delete(ew,j)))<1e-3: continue
                v=vv[:,j]/np.linalg.norm(vv[:,j]); g=np.angle(v.conj()@(np.linalg.inv(T)@dT)@v*1) if False else (v.conj()@(dT@v)/ew[j]).imag
                mx=max(mx,abs(g)) if a==0 else mx
        # full speed vector norm
        for j in range(8):
            if np.min(np.abs(ew[j]-np.delete(ew,j)))<1e-3: continue
            v=vv[:,j]/np.linalg.norm(vv[:,j]); gs=[]
            for a in range(3):
                dk=1e-6*np.eye(3)[a]; dT=(f(k+dk)-f(k-dk))/(2e-6); gs.append((v.conj()@(dT@v)/ew[j]).imag)
            mx=max(mx,np.linalg.norm(gs))
    row['max |group velocity| over 400 random k']=float(mx)
    res[nm]=row; print(nm,row)
json.dump(res,open('tA7_results.json','w'),indent=1)
