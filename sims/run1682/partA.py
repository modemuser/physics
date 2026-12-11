# run 1682 part A: pairs of spin-1 light quanta (triplet bands of V*) and of four chi
import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
import numpy as np
P_,err=sector_basis()          # 8x3 real, local Walsh triplet frame
eps=np.zeros((3,3,3)); eps[0,1,2]=eps[1,2,0]=eps[2,0,1]=1; eps[0,2,1]=eps[2,1,0]=eps[1,0,2]=-1
S=[-1j*eps[a] for a in range(3)]
res={'sector_basis_err':float(err)}
def photon_states(k):
    """the two moving triplet bands (phases +-(pi-theta)) with F = P^T v (3-vector), helicity along khat"""
    b=bands(k); n=np.asarray(k,float)/np.linalg.norm(k); out=[]
    for lab in ['qp','qm']:
        v,ph,d=b[lab]; v=v/np.linalg.norm(v); F=P_.conj().T@v
        w=np.linalg.norm(F)**2; Fn=F/np.linalg.norm(F)
        Sn=sum(n[a]*S[a] for a in range(3)); h=(Fn.conj()@Sn@Fn).real
        out.append(dict(lab=lab,F=Fn,w=w,h=h,ph=ph,v=v))
    return out
def th(k): return float(theta(np.asarray(k,float)))
# ---------- A(i) on axis: energy and helicity ----------
rows=[]
for K in [0.05,0.2,0.5,1.0,2.0]:
    for fr in [0.0,0.1,0.3,0.45]:
        k1=np.array([0,0,K*(0.5+fr)]); k2=np.array([0,0,K*(0.5-fr)])
        rows.append(dict(K=K,share=0.5+fr,E_minus_cK=th(k1)+th(k2)-K/2))
res['axis_energy']=rows
res['axis_energy_maxabs']=max(abs(r['E_minus_cK']) for r in rows)
# helicity content of pair states on axis
k1=np.array([0,0,0.3]); k2=np.array([0,0,0.2]); a=photon_states(k1); b=photon_states(k2)
J=[np.kron(S[i],np.eye(3))+np.kron(np.eye(3),S[i]) for i in range(3)]
J2=sum(j@j for j in J)
pairs=[]
for x in a:
    for y in b:
        st=np.kron(x['F'],y['F']); st=st/np.linalg.norm(st)
        Jz=(st.conj()@J[2]@st).real; j2=(st.conj()@J2@st).real
        pairs.append(dict(h1=x['h'],h2=y['h'],Jz=float(Jz),J2=float(j2),w1=x['w'],w2=y['w']))
res['axis_pairs']=pairs
# ---------- A(iii) the symmetric traceless product tensor and its T_d content ----------
def tdweights(T):
    T=np.asarray(T); T=(T+T.T)/2; T=T-np.trace(T)/3*np.eye(3)
    E1=np.diag([1,-1,0])/np.sqrt(2); E2=np.diag([1,1,-2])/np.sqrt(6)
    t2=[ (np.eye(3)[i:i+1].T@np.eye(3)[j:j+1]+np.eye(3)[j:j+1].T@np.eye(3)[i:i+1])/np.sqrt(2) for (i,j) in [(0,1),(1,2),(2,0)]]
    tot=np.sum(abs(T)**2)
    wE=sum(abs(np.sum(B.conj()*T))**2 for B in (E1,E2)); wT=sum(abs(np.sum(B.conj()*T))**2 for B in t2)
    return float(wE/tot),float(wT/tot),float(tot)
def prodtensor(F1,F2):
    return np.outer(F1,F2)+np.outer(F2,F1)
tens=[]
for K in [0.2,0.5]:
    for n in [(0,0,1),(1,1,1),(1,2,2),(1,1,0)]:
        n=np.array(n,float); n/=np.linalg.norm(n)
        k1=0.5*K*n; k2=0.5*K*n
        ps1=photon_states(k1); ps2=photon_states(k2)
        for i,x in enumerate(ps1):
            for j,y in enumerate(ps2):
                if abs(x['h']-y['h'])<0.5 or True:
                    T=prodtensor(x['F'],y['F']); wE,wT,tot=tdweights(T)
                    # trace part (F1.F2) before removing it:
                    tr=abs(x['F']@y['F'])**2
                    tens.append(dict(K=K,n=list(map(float,n)),h1=x['h'],h2=y['h'],wE=wE,wT2=wT,norm=tot,trace_abs2=float(tr)))
res['product_tensor']=tens
# ---------- A(i) off axis: energy against sharing (collinear) and its spread vs K ----------
sp={}
for name,n in [('111',(1,1,1)),('122',(1,2,2)),('110',(1,1,0)),('100',(0,0,1))]:
    n=np.array(n,float); n/=np.linalg.norm(n); rr=[]
    for K in [0.05,0.1,0.2,0.4,0.8]:
        E=[th(a*K*n)+th((1-a)*K*n) for a in np.linspace(0.05,0.95,19)]
        E1=th(K*n)
        rr.append(dict(K=K,spread=max(E)-min(E),max_minus_edge=max(E)-E1,min_minus_edge=min(E)-E1,Kn_edge=E1,Ehalf=th(.5*K*n)*2))
    sp[name]=rr
res['collinear_sharing_spread']=sp
# fit of the exponent
for name in sp:
    r=sp[name];
    if r[0]['spread']>1e-15:
        sl=np.polyfit(np.log([x['K'] for x in r]),np.log([x['spread'] for x in r]),1)[0]
        res['collinear_sharing_spread_exponent_'+name]=float(sl)
# transverse relative momentum: lowest energy at fixed total K along n
tr={}
for name,n in [('111',(1,1,1)),('100',(0,0,1))]:
    n=np.array(n,float); n/=np.linalg.norm(n); t1=np.cross(n,[0.3,0.5,0.7]); t1/=np.linalg.norm(t1); rr=[]
    for K in [0.2,0.4]:
        for q in [0.0,0.02,0.05,0.1]:
            k1=0.5*K*n+q*t1; k2=0.5*K*n-q*t1
            rr.append(dict(K=K,q=q,E=th(k1)+th(k2),E_minus_cK=th(k1)+th(k2)-K/2))
    tr[name]=rr
res['transverse_sharing']=tr
# helicity and J content of collinear pairs off axis (spin only)
off=[]
for K in [0.2,0.5]:
    for name,n in [('111',(1,1,1)),('122',(1,2,2))]:
        n=np.array(n,float); n/=np.linalg.norm(n)
        ps1=photon_states(0.5*K*n); ps2=photon_states(0.5*K*n)
        for x in ps1:
            for y in ps2:
                st=np.kron(x['F'],y['F']); st/=np.linalg.norm(st)
                Jn=(st.conj()@sum(n[i]*J[i] for i in range(3))@st).real; j2=(st.conj()@J2@st).real
                off.append(dict(K=K,dir=name,h1=x['h'],h2=y['h'],Jn=float(Jn),J2=float(j2)))
res['offaxis_J']=off
# ---------- A(ii) four chi: helicity and energy along an axis ----------
sys.path.insert(0,'<local-path>')
from lat import posbasis
four=[]
rng=np.random.default_rng(3)
for t in range(6):
    p=rng.uniform(0.05,0.6,4)
    Jz={}; En=0
    for name,pp in zip(['L','Rb','L','Rb'],p):
        B,Jm=posbasis(name,np.array([0,0,pp])); jz=B.conj().T@Jm[2]@B
        ev=np.linalg.eigvalsh((jz+jz.conj().T)/2)
        Jz.setdefault(name,[]).append([float(x) for x in ev]); En+=th(np.array([0,0,pp]))
    four.append(dict(p=list(map(float,p)),Jz=Jz,E_minus_sum_p_over2=float(En-p.sum()/2)))
res['four_chi_axis']=four
json.dump(res,open('<local-path>','w'),indent=1)
print(json.dumps({k:res[k] for k in res if k not in ('axis_energy','product_tensor','collinear_sharing_spread','transverse_sharing','offaxis_J','four_chi_axis')},indent=1))
print('axis pairs'); [print(p) for p in pairs]
print('tensor'); [print(t) for t in tens]
print('spread'); [print(n,[ (x['K'],x['spread']) for x in sp[n]]) for n in sp]
print('transverse');[print(n,[(x['K'],x['q'],x['E_minus_cK']) for x in tr[n]]) for n in tr]
print('offaxis J');[print(o) for o in off]
print('four');[print(f) for f in four]
