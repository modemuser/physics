# run 1645: does any rule of the tower make circulations of the frozen sector propagate (light)? Maxwell question.
import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, itertools
import numpy as np
sys.path.insert(0,"<local-path>")
from lib import links, S8, Sth, bloch
OUT={}
rng=np.random.default_rng(7)
D=4; q,v,rev=links(D)
def Ubl(p,S,phi=None):
    U=np.zeros((q,q),complex)
    for l in range(q):
        U[rev[l],:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return U
def bands(U):
    return np.sort(np.angle(np.linalg.eigvals(U)))
def flatinfo(Sfun,nsamp=12,tol=1e-7,**kw):
    """number of eigenphases that stay constant over random momenta, and mobile phases"""
    ps=[rng.uniform(-np.pi,np.pi,4) for _ in range(nsamp)]
    allb=np.array([bands(Ubl(p,Sfun)) for p in ps])
    # flat: phase values that appear (within tol) at every sample
    ref=allb[0]; nflat=0; flatvals=[]
    for x in ref:
        ok=all(np.min(np.abs(np.angle(np.exp(1j*(b-x)))))<tol for b in allb[1:])
        if ok: nflat+=1; flatvals.append(float(x))
    return nflat,flatvals,ps
# ------------------------------------------------------------------ A
A={}
# A1: minimal diagonal of a unitary S = a J + b I
best=1e9
for al in np.linspace(0,2*np.pi,721):
    for be in np.linspace(0,2*np.pi,721):
        d=abs((np.exp(1j*al)-np.exp(1j*be))/q+np.exp(1j*be))
        best=min(best,d)
A['min_diag_unitary_exchange_symmetric']=float(best); A['(q-2)/q']=(q-2)/q
# A2: classical count chain, never turn back: S_nb=(J-I)/(q-1), arrival on reverse link
Snb=(np.ones((q,q))-np.eye(q))/(q-1)
def Mnb(p): return Ubl(p,Snb)
spec=[]
for p in [rng.uniform(-np.pi,np.pi,4) for _ in range(4)]:
    ev=np.linalg.eigvals(Mnb(p)); spec.append(sorted([(round(float(abs(x)),6),round(float(np.angle(x)),6)) for x in ev],reverse=True))
A['nb_spectrum_random_p']=spec
# small p scan along axis and diagonal: modes with |lam| > 0.2
def nb_small(p):
    ev=np.linalg.eigvals(Mnb(p)); return sorted(ev,key=lambda x:-abs(x))
sc=[]
for eps in (0.4,0.2,0.1,0.05):
    ev=nb_small(np.array([eps,0,0,0.])); sc.append(dict(eps=eps,mods=[round(float(abs(x)),6) for x in ev],phases=[round(float(np.angle(x)),6) for x in ev]))
A['nb_axis_small_p']=sc
# frozen count modes: eigenvalues of modulus 1/(q-1) and phase
ev=np.linalg.eigvals(Mnb(rng.uniform(-3,3,4))); A['nb_n_modes_modulus_1/7']=int(np.sum(np.abs(np.abs(ev)-1/7)<1e-9))
A['nb_eigs_complex_modulus_gt_0.3']=[(float(abs(x)),float(np.angle(x))) for x in ev if abs(x)>0.3]
# unitary version with the incoming link kept straight through: Rev only (S=I on arrival): free walk: no scattering
OUT['A']=A
# ------------------------------------------------------------------ B coin families
B=[]
H2=np.array([[1,1],[1,-1]])/np.sqrt(2)
H4=np.kron(H2,H2)  # rows: [++,+-,-+,--]; first row = sum/2
Hf=np.kron(np.eye(2),H4)   # blocks fwd (links 0..3), bwd (links 4..7)
# order in Hf rows: 0 sum_f,1,2,3 diffs_f ; 4 sum_b, 5,6,7 diffs_b
def coin(a,b,deltas_f=(np.pi,)*3,deltas_b=(np.pi,)*3):
    K=H2
    T2=K@np.diag([a,b])@K   # on (sum_f,sum_b)
    T=np.zeros((8,8),complex)
    T[0,0]=T2[0,0];T[0,4]=T2[0,1];T[4,0]=T2[1,0];T[4,4]=T2[1,1]
    for i in range(3):
        T[1+i,1+i]=np.exp(1j*deltas_f[i]); T[5+i,5+i]=np.exp(1j*deltas_b[i])
    return Hf.T@T@Hf
# check S8 recovered
Sc=coin(1,-1); B_check=float(np.abs(Sc-S8(q)).max())
rows=[]
def summarize(name,S,nsamp=10):
    nfl,fv,ps=flatinfo(S,nsamp)
    # mobile bandwidth: spread of non-flat eigenphases
    allb=np.array([bands(Ubl(p,S)) for p in ps])
    # speed: small p along axis x and along diagonal
    def sp(pdir):
        out=[]
        for eps in (0.02,):
            b1=bands(Ubl(eps*np.array(pdir),S)); b0=bands(Ubl(0*np.array(pdir),S))
            out=[float(x) for x in b1]
        return out
    return dict(name=name,n_flat=int(nfl),flatvals=[round(x,4) for x in fv][:8],unitary_err=float(np.abs(S.conj().T@S-np.eye(q)).max()))
rows.append(summarize("S8 (a=1,b=-1,diffs flip)",Sc))
rows.append(summarize("block S4+S4 (a=b=1, diffs flip)",coin(1,1)))
rows.append(summarize("a=1,b=1, diffs +1 = identity-ish",coin(1,1,(0,)*3,(0,)*3)))
rows.append(summarize("exchange sums, diffs +1",coin(1,-1,(0,)*3,(0,)*3)))
for dl in (0.3,0.7,np.pi/2,2.0):
    rows.append(summarize(f"S8 with all diffs phase {dl:.2f} (a=1,b=-1)",coin(1,-1,(dl,)*3,(dl,)*3)))
for dl in (0.3,np.pi/2):
    rows.append(summarize(f"block, diffs phase {dl:.2f}",coin(1,1,(dl,)*3,(dl,)*3)))
# split phases between fwd and bwd, and among the three differences
rows.append(summarize("S8, fwd diffs pi, bwd diffs 0.5",coin(1,-1,(np.pi,)*3,(0.5,)*3)))
rows.append(summarize("S8, diffs (pi,pi,0.4) fwd only",coin(1,-1,(np.pi,np.pi,0.4),(np.pi,)*3)))
rows.append(summarize("S8, diffs (pi,2.5,2.0) both",coin(1,-1,(np.pi,2.5,2.0),(np.pi,2.5,2.0))))
# random unitary diag T
for s in range(3):
    ph=rng.uniform(0,2*np.pi,8)
    T=np.diag(np.exp(1j*ph)); rows.append(summarize(f"random diag phases in Hadamard basis #{s}",Hf.T@T@Hf))
# Peierls-like link phases after coin: S8 @ diag(exp i phi_l)
for name,ph in [("phi_l=0.3 all links",np.full(q,0.3)),("phi fwd 0.3, bwd -0.3 (a pure vector potential: shifts p)",np.r_[np.full(4,0.3),np.full(4,-0.3)]),
                ("phi_l random",rng.uniform(0,0.6,q))]:
    rows.append(summarize("S8 diag(link phases): "+name,S8(q)@np.diag(np.exp(1j*ph))))
    rows.append(summarize("diag(link phases) S8: "+name,np.diag(np.exp(1j*ph))@S8(q)))
B=dict(S8_recovered_err=B_check,rows=rows)
OUT['B']=B
json.dump(OUT,open("<local-path>","w"),indent=1,default=str)
for r in rows: print(r)
print(A['min_diag_unitary_exchange_symmetric'],A['(q-2)/q'],A['nb_n_modes_modulus_1/7'])
print(A['nb_axis_small_p'])
print(A['nb_eigs_complex_modulus_gt_0.3'])
