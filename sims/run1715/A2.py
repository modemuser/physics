from lib15 import *
import json, sys
from scipy.linalg import schur
S=frame14(); N=6
PAIRS=[(i,j) for i in range(N) for j in range(i+1,N)]; P=len(PAIRS)
pid={p:a for a,p in enumerate(PAIRS)}
# Johnson adjacency: pairs sharing one link
A=np.zeros((P,P))
for a,(i,j) in enumerate(PAIRS):
    for b,(k,l) in enumerate(PAIRS):
        if a!=b and len({i,j}&{k,l})==1: A[a,b]=1
ew,ev=np.linalg.eigh(A)
print('adjacency eigenvalues',sorted(set(np.round(ew,6))),[int(sum(abs(ew-x)<1e-6)) for x in sorted(set(np.round(ew,6)))])
def proj(x): 
    v=ev[:,abs(ew-x)<1e-6]; return v@v.T
P1,P5,P9=proj(8),proj(2),proj(-2)
# tensor map
def sym5(u,v): return (np.outer(u,v)+np.outer(v,u))/2
Tm=np.array([sym5(S[i],S[j]).ravel() for i,j in PAIRS])     # 15 x 25
sv=np.linalg.svd(Tm,compute_uv=False); print('tensor map 15->Sym^2 R^5: singular values min/max',sv.min(),sv.max(),'rank',int((sv>1e-9).sum()))
# S6-isotypic subspaces in tensor space (Frobenius)
def img(Pr): 
    q,r=np.linalg.qr((Pr@Tm).T if False else (Pr.T@Tm).T)   # columns spanning image
    return q
# use equivariance: image of P_r is S6-isotypic; projector onto it in tensor space
def timg(Pr):
    M=(Pr@Tm)            # rows: images of columns of Pr ... rows are 15 x 25
    u,s,vh=np.linalg.svd(M,full_matrices=False); r=int((s>1e-9).sum()); return vh[:r].T   # 25 x r
I5=np.eye(5)
def vis_sector(kind):
    # projectors in 25-dim space on: trace-free visible sym (5), visible trace (1), mixed vis-hid (6), hidden-hidden sym (3) 
    sy=np.zeros((25,25))
    E=[]
    def e(a,b): 
        M=np.zeros((5,5)); M[a,b]+=0.5; M[b,a]+=0.5
        if a==b: M[a,a]=1
        return M.ravel()/np.linalg.norm(M)
    vis=[(a,b) for a in range(3) for b in range(a,3)]
    # visible trace-free: basis of sym 3x3 minus trace
    B=[]
    for a,b in vis: B.append(e(a,b))
    B=np.array(B)
    tr=np.zeros((5,5)); tr[0,0]=tr[1,1]=tr[2,2]=1; tr=tr.ravel()/np.linalg.norm(tr)
    Bv=B.T
    # orthonormalise the 6-dim visible sym space then split trace
    q,_=np.linalg.qr(Bv)
    # remove trace direction
    Qtr=np.outer(tr,tr)
    Pvis=q@q.T
    Ptl=Pvis-Qtr
    mix=[]
    for a in range(3):
        for h in (3,4):
            mix.append(e(a,h))
    qm,_=np.linalg.qr(np.array(mix).T); Pmix=qm@qm.T
    hid=[e(3,3),e(3,4),e(4,4)]
    qh,_=np.linalg.qr(np.array(hid).T); Phid=qh@qh.T
    return dict(spin2_vis=Ptl,vis_trace=Qtr,mixed_vec=Pmix,hid_hid=Phid)
sec=vis_sector(None)
print('sector dims',{k:round(np.trace(v)) for k,v in sec.items()})
tab={}
for name,Pr,d in (('1',P1,1),('5',P5,5),('9',P9,9)):
    Pt=timg(Pr); Pt=Pt@Pt.T
    tab[name]={k:round(float(np.trace(Pt@v)),4) for k,v in sec.items()}
    print('S6 irrep',name,'dim',round(np.trace(Pt)),' weight (as dims) on visible spin2 / visible trace / mixed / hid-hid:',tab[name])
# O_h content of the 15 and of S6 irreps: elements = signed perms of axes, acting on links 0..5 (links 2a,2a+1 = +-axis a)
def link_perm(pi,sg):
    pm=[0]*6
    for a in range(3):
        for s in (0,1):
            t = s if sg[a]>0 else 1-s
            pm[2*a+s]=2*pi[a]+t
    return pm
def pair_perm_matrix(pm):
    M=np.zeros((P,P))
    for a,(i,j) in enumerate(PAIRS):
        b=pid[tuple(sorted((pm[i],pm[j])))]; M[b,a]=1
    return M
els=[(pi,sg) for pi in itertools.permutations(range(3)) for sg in itertools.product((1,-1),repeat=3)]
# O_h class labels: proper rotation iff det(signed perm matrix)=1; classes via (trace, det, order)
def rotmat(pi,sg):
    R=np.zeros((3,3))
    for a in range(3): R[pi[a],a]=sg[a]
    return R
cls={}
for pi,sg in els:
    R=rotmat(pi,sg); key=(round(np.linalg.det(R)),round(np.trace(R)),int(np.linalg.matrix_power(R,2).trace()))
    cls.setdefault(key,[]).append((pi,sg))
# O_h irreps via characters: build from known table in terms of (det,trace,trace R^2): classes
# classes: E(1,3,3); C3 (1,0,0); C2 axis (1,-1,3); C4 (1,1,-1); C2' (1,-1,-1)... separate C2 axis (trace R^2=3) vs C2' (tr -1)? C2 axis tr=-1,trR2=3; C2' tr=-1, trR2=3 too. distinguish by trace of R only not enough -> use perm cycle type of axes
def ckey(pi,sg):
    R=rotmat(pi,sg); d=round(np.linalg.det(R)); fixed=sum(1 for a in range(3) if pi[a]==a)
    return (d,round(np.trace(R)),fixed)
classes={}
for pi,sg in els: classes.setdefault(ckey(pi,sg),[]).append((pi,sg))
print('number of classes',len(classes),{k:len(v) for k,v in classes.items()})
# Oh character table via construction from characters of rotation group O and parity
# O irreps by class (E,8C3,3C2,6C4,6C2'): A1(1,1,1,1,1) A2(1,1,1,-1,-1) E(2,-1,2,0,0) T1(3,0,-1,1,-1) T2(3,0,-1,-1,1)
def Oclass(pi,sg):
    R=rotmat(pi,sg)
    if round(np.linalg.det(R))<0: R=-R
    tr=round(np.trace(R)); fixed=sum(1 for a in range(3) if np.allclose(R[a,a],1))
    if tr==3: return 'E'
    if tr==0: return 'C3'
    if tr==1: return 'C4'
    # tr=-1: C2 about axis (diagonal entries +1,-1,-1) or C2' (face diagonal: zero diagonal entry...)
    return 'C2' if np.allclose(np.abs(np.diag(R)).sum(),3) else "C2'"
Ochar={'A1':dict(E=1,C3=1,C2=1,C4=1,**{"C2'":1}),'A2':dict(E=1,C3=1,C2=1,C4=-1,**{"C2'":-1}),'E':dict(E=2,C3=-1,C2=2,C4=0,**{"C2'":0}),'T1':dict(E=3,C3=0,C2=-1,C4=1,**{"C2'":-1}),'T2':dict(E=3,C3=0,C2=-1,C4=-1,**{"C2'":1})}
def decomp(Pr_or_None):
    out={}
    for par in (1,-1):
        for ir,ch in Ochar.items():
            s=0
            for pi,sg in els:
                R=rotmat(pi,sg); d=round(np.linalg.det(R))
                pm=link_perm(pi,sg); M=pair_perm_matrix(pm)
                tr=np.trace(M if Pr_or_None is None else Pr_or_None@M)
                s+= ch[Oclass(pi,sg)]*(1 if d==1 else par)*tr   # parity label: g/u via inversion factor
            out[ir+('g' if par==1 else 'u')]=round(s/48,4)
    return out
# parity: inversion -1 is the element with det -1 giving R=-R0; character for 'g' = chi_O(R0), 'u' = det*chi_O(R0)
for name,Pr in (('15',None),('1',P1),('5',P5),('9',P9)):
    dd=decomp(Pr); print('O_h content of',name,{k:v for k,v in dd.items() if abs(v)>1e-6})
json.dump(dict(S6_in_spin_sectors=tab),open('A2a.json','w'))
