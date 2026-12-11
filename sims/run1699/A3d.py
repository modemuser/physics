# run 1699 task A, 3D: two walkers at fixed total momentum K; gates with a HOP (acting at contact, at neighbouring places r = +-s_i,
# or at the face-diagonal separations s_i - s_j). T-matrix on the finite set R of relative positions.
import os,sys
os.environ['OMP_NUM_THREADS']='2'
sys.path.insert(0,'<local-path>')
from lib90 import *
import time
from scipy.linalg import schur
Lg=int(sys.argv[1]); Utype=sys.argv[2]; Kdir=[float(x) for x in sys.argv[3].split(',')]; Kmag=float(sys.argv[4]); region=sys.argv[5]; nphi=int(sys.argv[6]) if len(sys.argv)>6 else 240
Ufun=Unet if Utype=='net' else Vst
n=u_unit(Kdir); K=Kmag*n
s=[np.array(t,float)/2 for t in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
corner=[np.array(m,float)/2 for m in itertools.product([1,-1],repeat=3)]        # +-s_i : 8 neighbouring places
face=[]
for i in range(4):
    for j in range(4):
        if i!=j:
            v=s[i]-s[j]
            if not any(np.allclose(v,w) for w in face): face.append(v)
zero=[np.zeros(3)]
R={'C0':zero,'N8':corner,'C0N8':zero+corner,'F12':face,'C0F12':zero+face}[region]
nR=len(R)
qs=-2*np.pi+4*np.pi*(np.arange(Lg)+0.5)/Lg
QX,QY,QZ=np.meshgrid(qs,qs,qs,indexing='ij'); Q=np.stack([QX.ravel(),QY.ravel(),QZ.ravel()],1); N=len(Q)
t0=time.time()
mus=np.zeros((N,64),complex);Vs=np.zeros((N,64,64),complex)
for i,q in enumerate(Q):
    A=Ufun(K/2+q); B=Ufun(K/2-q)
    TA,ZA=schur(A.astype(complex),output='complex'); TB,ZB=schur(B.astype(complex),output='complex')
    Vs[i]=np.kron(ZA,ZB); mus[i]=np.kron(np.diag(TA),np.diag(TB))
print('built',N,time.time()-t0,flush=True)
# phases between R positions: ph[(r,r'),q]=exp(i q.(r-r'))
Rm=np.array(R)
dr=(Rm[:,None,:]-Rm[None,:,:]).reshape(nR*nR,3)
PH=np.exp(1j*(dr@Q.T))      # (nR*nR, N)
I64=np.eye(64); IR=np.eye(nR); IRR=np.eye(nR*64)
SW=np.zeros((64,64))
for a in range(8):
    for c in range(8): SW[a*8+c,c*8+a]=1
sqSW=(1+1j)/2*I64+(1-1j)/2*SW
S64=np.ones((64,64))/32-I64
S8s=np.ones((8,8))/4-np.eye(8); S8S8=np.kron(S8s,S8s)
Pr=np.zeros((nR,nR))
for a,r in enumerate(R):
    for b,r2 in enumerate(R):
        if np.allclose(r,-r2): Pr[b,a]=1
G={'SWAPlab':np.kron(IR,SW),'sqrtSWAPlab':np.kron(IR,sqSW),'HOP':np.kron(Pr,I64),
   'sqrtHOP':(1+1j)/2*IRR+(1-1j)/2*np.kron(Pr,I64),'S64':np.kron(IR,S64),'S8xS8':np.kron(IR,S8S8),
   'sign-1':-IRR,'HOPthenS64':np.kron(IR,S64)@np.kron(Pr,I64)}
G={k:v.astype(complex) for k,v in G.items()}
if region=='C0':   # HOP is identity at contact: drop
    G.pop('HOP'); G.pop('sqrtHOP'); G.pop('HOPthenS64')
eps_list=[0.08,0.03]
phis=np.linspace(-np.pi,np.pi,nphi+1)[:-1]
dens={e:{g:np.zeros(nphi) for g in ['free']+list(G)} for e in eps_list}
for e in eps_list:
    for ip,ph in enumerate(phis):
        z=(1-e)*np.exp(1j*ph)
        w=1.0/(mus-z)                                  # N,64
        W=np.matmul(Vs*w[:,None,:],Vs.conj().transpose(0,2,1))   # N,64,64
        Pi=(PH@W.reshape(N,64*64)/N).reshape(nR,nR,64,64).transpose(0,2,1,3).reshape(nR*64,nR*64)
        nn=nR*64
        dens[e]['free'][ip]=float(np.real(nn+2*z*np.trace(Pi)))/nn
        for g,Gm in G.items():
            Dl=Gm.conj().T-IRR
            Pg=Pi@np.linalg.solve(IRR-z*Dl@Pi,Gm.conj().T)
            dens[e][g][ip]=float(np.real(nn+2*z*np.trace(Pg)))/nn
    print('eps',e,'done',time.time()-t0,flush=True)
tag='%s_%s_%s_%s_L%d'%(Utype,region,sys.argv[3].replace(',',''),sys.argv[4].replace('.',''),Lg)
json.dump({str(e):{g:v.tolist() for g,v in d.items()} for e,d in dens.items()}|{'phis':phis.tolist(),'K':K.tolist(),'region':region,'utype':Utype},open('<local-path>'%tag,'w'))
# peaks
a=dens[0.08]; b=dens[0.03]
pk0=[(round(float(phis[i]),3)) for i in range(nphi) if b['free'][i]/max(a['free'][i],1e-9)>1.8 and b['free'][i]>1.5]
print('free delta-like phases',pk0)
for g in G:
    pk=[(round(float(phis[i]),3),round(float(a[g][i]),2),round(float(b[g][i]),2)) for i in range(nphi) if b[g][i]/max(a[g][i],1e-9)>1.8 and b[g][i]>1.5]
    print(g,'delta-like (phi,d.08,d.03):',pk,flush=True)
