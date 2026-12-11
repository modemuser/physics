from lib15 import *
import json, sys, itertools
from scipy.linalg import schur
S=frame14(); N=6; c=1/np.sqrt(6)
PAIRS=[(i,j) for i in range(N) for j in range(i+1,N)]; P=len(PAIRS)
A=np.zeros((P,P))
for a,(i,j) in enumerate(PAIRS):
    for b,(k,l) in enumerate(PAIRS):
        if a!=b and len({i,j}&{k,l})==1: A[a,b]=1
ew,ev=np.linalg.eigh(A)
def proj(x): v=ev[:,abs(ew-x)<1e-6]; return v@v.T
Pr={'1':proj(8),'5':proj(2),'9':proj(-2)}
def sym5(u,v): return (np.outer(u,v)+np.outer(v,u))/2
Tm=np.array([sym5(S[i],S[j]).ravel() for i,j in PAIRS])
hop=np.array([S[i]+S[j] for i,j in PAIRS])
def rot_gen(n):
    n=np.array(n,float); n=n/np.linalg.norm(n)
    Ag=np.zeros((5,5)); Ag[0,1]=-n[2]; Ag[1,0]=n[2]; Ag[0,2]=n[1]; Ag[2,0]=-n[1]; Ag[1,2]=-n[0]; Ag[2,1]=n[0]
    return Ag
def Jt(n):
    a=-1j*rot_gen(n); I=np.eye(5); return np.kron(a,I)+np.kron(I,a)
def hel_w(Ts,n):
    J=Jt(n); ev_,V=np.linalg.eigh(J); out=np.zeros(5); tot=0
    for T in Ts:
        cc=V.conj().T@T; tot+=np.vdot(T,T).real
        for m in range(-2,3): out[m+2]+=np.sum(abs(cc[abs(ev_-m)<1e-9])**2)
    return out/tot if tot>1e-30 else out, tot/len(Ts)
def cluster(ph,tol):
    idx=np.argsort(ph); groups=[]; cur=[idx[0]]
    for a,b in zip(idx[:-1],idx[1:]):
        if ph[b]-ph[a]<tol: cur.append(b)
        else: groups.append(cur); cur=[b]
    groups.append(cur)
    if len(groups)>1 and (ph[groups[0][0]]+2*np.pi-ph[groups[-1][-1]])<tol:
        groups[0]=groups[-1]+groups[0]; groups.pop()
    return groups
def analyse(Uf,Tmap,K,d,label):
    d=np.asarray(d,float); d=d/np.linalg.norm(d)
    n3=d[:3] if np.linalg.norm(d[:3])>0.3 else np.array([0,0,1.])
    M=Uf(K*d); Tt,Z=schur(M,output='complex'); ev_=np.diag(Tt); ph=np.angle(ev_)
    groups=cluster(ph,2e-3*K); rows=[]
    for g in groups:
        p=float(np.mean(ph[g])); nearpi=abs(abs(p)-np.pi)<0.5; pp=p-np.sign(p)*np.pi if nearpi else p
        Ts=[Z[:,a]@Tmap for a in g]; hw,tn=hel_w(Ts,n3)
        rows.append(dict(pi=bool(nearpi),v=pp/(K*c),dim=len(g),hw=np.round(hw,3).tolist(),T2=float(tn)))
    return rows
def show(rows,title,only_moving=True):
    print('  ',title)
    for o in sorted(rows,key=lambda o:(o['pi'],o['v'])):
        if only_moving and abs(o['v'])<1e-3: continue
        print('     %s v/c=%8.4f dim %2d w(m=-2..2)=%s |T|^2=%.3f'%('pi+' if o['pi'] else '   ',o['v'],o['dim'],o['hw'],o['T2']))
def nfrozen(rows): return sum(o['dim'] for o in rows if abs(o['v'])<1e-3)
dirs={'z':[0,0,1,0,0],'111':[1,1,1,0,0],'110':[1,1,0,0,0],'gen3':[.3,-.5,.7,0,0],'hid h1':[0,0,0,1,0],'gen5':[.3,-.5,.7,.4,.35]}
signs=list(itertools.product((1,-1),repeat=3))
K=0.02
summary={}
def builderA(eps):
    G=eps[0]*Pr['1']+eps[1]*Pr['5']+eps[2]*Pr['9']
    return (lambda k: np.diag(np.exp(1j*hop@k))@G)
for eps in signs:
    if eps==(1,1,1): continue   # G = 1 no scattering: each pair free, speeds |hop|
    tag='G=(%+d,%+d,%+d)on(1,5,9)'%eps
    Uf=builderA(eps); line=[]
    for dn,d in dirs.items():
        rows=analyse(Uf,Tm,K,d,tag)
        nc=[o for o in rows if abs(abs(o['v'])-1)<2e-3]
        # helicity-2 weight at c
        h2=[round(o['hw'][0]+o['hw'][4],3) for o in nc]
        line.append((dn,len(nc),h2))
        summary[tag+'|'+dn]=rows
    print(tag,'| #bands at |v|=c (dir: count, helicity-2 weight):',[(a,b,c_) for a,b,c_ in line])
# detailed prints for the most interesting ones will be done after seeing the summary
json.dump(summary,open('A3_A.json','w'),default=float)
