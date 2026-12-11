import os,sys
os.environ['OMP_NUM_THREADS']='2'
from lib90 import *
import time
Lg=int(sys.argv[1]); Utype=sys.argv[2]; Kdir=[float(x) for x in sys.argv[3].split(',')]; Kmag=float(sys.argv[4])
Ufun=Unet if Utype=='net' else Vst
n=u_unit(Kdir); K=Kmag*n
qs=-2*np.pi+4*np.pi*(np.arange(Lg)+0.5)/Lg   # offset grid (avoid q=0 singular sampling)
QX,QY,QZ=np.meshgrid(qs,qs,qs,indexing='ij'); Q=np.stack([QX.ravel(),QY.ravel(),QZ.ravel()],1); N=len(Q)
t0=time.time()
mus=np.zeros((N,64),complex);Vs=np.zeros((N,64,64),complex)
from scipy.linalg import schur
for i,q in enumerate(Q):
    A=Ufun(K/2+q); B=Ufun(K/2-q)
    TA,ZA=schur(A.astype(complex),output='complex'); TB,ZB=schur(B.astype(complex),output='complex')
    Vs[i]=np.kron(ZA,ZB); mus[i]=np.kron(np.diag(TA),np.diag(TB))
print('built',N,time.time()-t0,flush=True)
I64=np.eye(64)
SW=np.zeros((64,64))
for a in range(8):
    for c in range(8): SW[a*8+c,c*8+a]=1
sqSW=(1+1j)/2*I64+(1-1j)/2*SW
S64=np.ones((64,64))/32-I64
Sb,Ab=sym_basis(8); u36=np.ones(36)/6
S36=Sb@(2*np.outer(u36,u36)-np.eye(36))@Sb.T+Ab@Ab.T
gates={'SWAP':SW.astype(complex),'sqrtSWAP':sqSW,'pairS64':S64.astype(complex),'sym36flat_alt1':S36.astype(complex),'sign-1':-I64.astype(complex)}
Vflat=Vs.transpose(1,0,2).reshape(64,N*64)  # [i, (q,a)]
Vc=Vs.conj().transpose(0,2,1).reshape(N*64,64)   # [(q,a), j]  = conj V[q][j,a]
out={}
for eps in [0.08,0.03]:
    phis=np.linspace(-np.pi,np.pi,361)[:-1]
    rows={g:[] for g in gates}; rows['free']=[]
    for ph in phis:
        z=(1-eps)*np.exp(1j*ph)
        w=(1.0/(mus-z)).reshape(N*64)
        Pi=(Vflat*w[None,:])@Vc/N
        def dens(Pg): return float(np.real(64+2*np.trace(z*Pg)))/ (64)   # Poisson-kernel weight per internal state, ->(1-|z|^2)/|e-z|^2 average
        rows['free'].append(dens(Pi))
        for g,G in gates.items():
            Dl=G.conj().T-I64
            Pg=Pi@np.linalg.solve(I64-z*Dl@Pi,G.conj().T)
            rows[g].append(dens(Pg))
    out[str(eps)]=dict(phis=phis.tolist(),**rows)
    f=np.array(rows['free'])
    print('eps',eps,'free mean %.4f'%f.mean(),flush=True)
    for g in gates:
        a=np.array(rows[g]); d=a-f
        i=np.argmax(np.abs(d))
        print('  ',g,'mean %.4f'%a.mean(),'max|gate-free| %.4f at phi=%.3f (free %.4f gate %.4f); max gate %.3f  max free %.3f'%(abs(d[i]),phis[i],f[i],a[i],a.max(),f.max()),flush=True)
json.dump(out,open('res2b_%s_%s_L%d.json'%(Utype,sys.argv[3].replace(',','')+'_'+sys.argv[4].replace('.',''),Lg),'w'))
# post: delta-like peaks: density ratio between eps=0.03 and 0.08 above 1.8, and density > 1.5, away from the free flat phases
d1=out['0.08']; d2=out['0.03']; phis=np.array(d1['phis'])
rep={}
for g in ['free']+list(gates):
    a=np.array(d1[g]); b=np.array(d2[g]); ratio=b/np.maximum(a,1e-9)
    pk=[(round(float(phis[i]),3),round(float(a[i]),2),round(float(b[i]),2)) for i in range(len(phis)) if ratio[i]>1.8 and b[i]>1.5]
    rep[g]=pk
    print('delta-like phases (phi, d@.08, d@.03) for',g,':',pk[:20],flush=True)
json.dump(rep,open('res2b_peaks_%s_%s_L%d.json'%(Utype,sys.argv[3].replace(',','')+'_'+sys.argv[4].replace('.',''),Lg),'w'))
