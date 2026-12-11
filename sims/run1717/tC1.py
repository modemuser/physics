from lib17 import *
import json
res={}
# (a) k=0 spectra of the product pieces and of P~ (IIa) exactly in sympy (trace and cube)
import sympy as sp
exec(open('s1.py').read().split("lam=sp.symbols")[0].split("from lib17")[1].split("\n",1)[1]) if False else None
# (b) hand difference of eigenphases, I and IIb, as function of K along several directions
def sp_(f,k): return np.sort(np.abs(np.angle(np.linalg.eigvals(f(k)))))[::2]
dirs={'x':[1,0,0],'(1,1,0)':[1,1,0],'(1,1,1)':[1,1,1],'(1,2,3)':[1,2,3]}
for nm,(f1,f2) in {'I':(lambda k:TI(k,(0,1,2)),lambda k:TI(k,(2,1,0))),
                   'IIb d0 (xyz fwd d0 vs zyx fwd d0)':(lambda k:TIIb(k,(0,1,2),0,'fwd'),lambda k:TIIb(k,(2,1,0),0,'fwd')),
                   'IIb d1/ d2 reflected':(lambda k:TIIb(k,(0,1,2),1,'fwd'),lambda k:TIIb(k,(2,1,0),2,'fwd')),
                   'IIa d1 xyz vs d0 zyx':(lambda k:TII(k,(0,1,2),1),lambda k:TII(k,(2,1,0),0))}.items():
    for dn,d in dirs.items():
        d=np.array(d,float); d/=np.linalg.norm(d)
        row=[]
        for K in (0.02,0.04,0.08):
            diff=sp_(f1,K*d)-sp_(f2,K*d); row.append(np.round(diff/K**2,4).tolist())
        print(nm,dn,'(w_xyz - w_zyx)/K^2 at K=.02,.04,.08:',row)
        res[nm+' '+dn]=row
# IIa exact: w(C-S)-w(C+S) leading term = k_x k_y k_z/(2|k|) 
for dn,d in dirs.items():
    d=np.array(d,float); d/=np.linalg.norm(d); K=0.02
    k=K*d; C=np.prod(np.cos(k/2)); S=np.prod(np.sin(k/2)); print('IIa hand split',dn,(np.arccos(C-S)-np.arccos(C+S))/K**2,' k_xk_yk_z/(2|k|)/K^2 =',np.prod(d)*K**3/(2*K)/K**2)
json.dump(res,open('tC1_results.json','w'),indent=1)
