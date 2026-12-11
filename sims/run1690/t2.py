import os,sys
os.environ['OMP_NUM_THREADS']='2'
from lib90 import *
import time
Lg=int(sys.argv[1]) if len(sys.argv)>1 else 32
Utype=sys.argv[2] if len(sys.argv)>2 else 'net'
Kdir=[float(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else [0,0,1]
Kmag=float(sys.argv[4]) if len(sys.argv)>4 else 0.4
Tmax=int(sys.argv[5]) if len(sys.argv)>5 else 40
Ufun=Unet if Utype=='net' else Vst
n=u_unit(Kdir); K=Kmag*n
qs=-2*np.pi+4*np.pi*np.arange(Lg)/Lg
QX,QY,QZ=np.meshgrid(qs,qs,qs,indexing='ij'); Q=np.stack([QX.ravel(),QY.ravel(),QZ.ravel()],1); N=len(Q)
t0=time.time()
U1=np.array([Ufun(K/2+q) for q in Q]); U2=np.array([Ufun(K/2-q) for q in Q])
print('built',N,time.time()-t0,flush=True)
# rigid-pair initial states: helicity-2 state qm x qm at K/2 (V*); for net: the moving pair mover x mover
k=K/2; b=bands(k) if Utype=='star' else None
if Utype=='star':
    v=b['qm'][0]; v=v/np.linalg.norm(v); Phi0=np.outer(v,v)
else:
    w,V=np.linalg.eig(Unet(k)); i=np.argmax(np.angle(w)*(np.abs(np.angle(w))<2.5)); v=V[:,i]/np.linalg.norm(V[:,i]); Phi0=np.outer(v,v)
Phi0=Phi0/np.linalg.norm(Phi0)
# gates on 64
I64=np.eye(64)
SW=np.zeros((64,64))
for a in range(8):
    for c in range(8): SW[a*8+c,c*8+a]=1
sqSW=(1+1j)/2*I64+(1-1j)/2*SW
S64=np.ones((64,64))/32-I64
Sb,Ab=sym_basis(8)
PS=Sb@Sb.T; PA=Ab@Ab.T
u36=np.ones(36)/6; S36=Sb@(2*np.outer(u36,u36)-np.eye(36))@Sb.T+PA
gates={'free':I64.astype(complex),'SWAP':SW.astype(complex),'sqrtSWAP':sqSW,'pairS64':S64.astype(complex),'sym36flat_alt1':S36.astype(complex),'sign-1':-I64.astype(complex),'pairS64xSWAP':(S64@SW).astype(complex)}
for nm,G in gates.items(): assert np.abs(G.conj().T@G-I64).max()<1e-12,nm
res={}
Dm=np.zeros((Lg,Lg,Lg),bool)
m=np.fft.fftfreq(Lg,1/Lg).astype(int)
MX,MY,MZ=np.meshgrid(m,m,m,indexing='ij'); ball=(np.maximum(np.maximum(abs(MX),abs(MY)),abs(MZ))<=2)
for nm,G in gates.items():
    psi=np.tile(Phi0.astype(complex),(N,1,1))   # psi[q,a,b]
    ret=[];ballw=[];rig=[]
    for t in range(Tmax+1):
        ph0=psi.mean(0)           # amplitude at r=0 (8x8)
        ret.append(float(np.linalg.norm(ph0)**2))
        # ball weight
        arr=psi.reshape(Lg,Lg,Lg,64)
        r=np.fft.ifftn(arr,axes=(0,1,2))
        pw=np.abs(r)**2
        ballw.append(float(pw[ball].sum()))
        # overlap with initial rigid state (momentum q=0 component): psi at q index of 0
        i0=np.argmin(np.linalg.norm(Q,axis=1))
        rig.append(float(abs(np.vdot(Phi0.ravel(),psi[i0].ravel()))**2))
        if t==Tmax: break
        # free tick: psi' = U1 psi U2^T
        psi=np.einsum('qab,qbc->qac',U1,psi); psi=np.einsum('qac,qdc->qad',psi,U2)
        # contact gate
        ph=psi.mean(0).reshape(64)
        d=((gates[nm]-I64)@ph).reshape(8,8)
        psi=psi+d[None,:,:]
    res[nm]=dict(r0_weight=ret,ball_weight=ballw,overlap_q0_rigid=rig)
    print(nm,'ball weight t=0,5,10,20,40:',[round(ballw[i],4) for i in (0,5,10,20,min(40,Tmax))],'norm',round(float(np.sum(np.abs(psi)**2)/N),6),'rigid overlap@q0',[round(rig[i],4) for i in (0,10,Tmax)],flush=True)
json.dump(dict(L=Lg,U=Utype,K=K.tolist(),res=res),open('res2_%s_%s_L%d.json'%(Utype,'_'.join(sys.argv[3:5]).replace(',','').replace('.',''),Lg),'w'))
