# run 1748 B1: real lattice time-domain radiation of a rotating quadrupole source through the lattice's own propagation (periodic grid 128^3, grid unit = half a cube side, c = 1 grid unit a tick, w = 0.3).
# Laws: 'C2' componentwise scalar rule  h(t+1)+h(t-1) = 2F h + s;  'C3' Einstein form with the lattice's own Laplacian 2(F-1) and the link-built gradient s_a = sin k_a cos k_b cos k_c:
#   h(t+1)+h(t-1) = 2h + L h + s',  (L h)_ij = lam h_ij + s_i div_j + s_j div_i - s_i s_j tr h, lam = 2(F-1);  s' = s (raw) or s - delta X, X = (tr s - S_00)/2, S_00 = -D_i D_j s_ij / w^2 (conservation) (corr).
# Time stepping is done in k space (exact lattice operator); fields sampled in real space by trilinear interpolation.
import numpy as np, sys, json, os, time
from scipy.ndimage import map_coordinates
HERE=os.path.dirname(os.path.abspath(__file__))
law=sys.argv[1]; N=int(sys.argv[2]); T=int(sys.argv[3]); w=float(sys.argv[4]); sig=float(sys.argv[5]); epol=sys.argv[6] if len(sys.argv)>6 else 'p2'
kx=2*np.pi*np.fft.fftfreq(N); kz=2*np.pi*np.fft.rfftfreq(N)
KX,KY,KZ=np.meshgrid(kx,kx,kz,indexing='ij')
C=[np.cos(KX),np.cos(KY),np.cos(KZ)]; S_=[np.sin(KX),np.sin(KY),np.sin(KZ)]
F=C[0]*C[1]*C[2]; lam=2*(F-1)
s=[S_[0]*C[1]*C[2],C[0]*S_[1]*C[2],C[0]*C[1]*S_[2]]
if law.startswith('C3g'): lam=-(s[0]**2+s[1]**2+s[2]**2)   # gauge-exact lattice version: Laplacian built from the link gradient
x=np.arange(N)-N//2
X,Y,Z=np.meshgrid(x,x,x,indexing='ij')
g=np.exp(-(X**2+Y**2+Z**2)/(2*sig**2)); g=np.fft.ifftshift(g); ghat=np.fft.rfftn(g)
# polarisation tensor eps (complex): p2 = e_+ e_+ about z (M=+2); m0 = diag(-1,-1,2)/sqrt6 (helicity-0 about z, spin-2 M=0)
if epol=='p2':
    e=np.array([1,1j,0])/np.sqrt(2); eps=np.outer(e,e)
elif epol=='m0': eps=np.diag([-1,-1,2.])/np.sqrt(6)+0j
elif epol=='xz': eps=np.zeros((3,3),complex); eps[0,2]=eps[2,0]=1/np.sqrt(2)
idx=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]; pos={p:i for i,p in enumerate(idx)}
gt=lambda a,b: pos[(min(a,b),max(a,b))]
def Lop(h):
    if law=='C2': return np.array([ (2*F-2)*h[i] for i in range(6)])   # 2F h - 2h
    div=[sum(s[k]*h[gt(k,j)] for k in range(3)) for j in range(3)]
    tr=h[0]+h[1]+h[2]
    return np.array([lam*h[gt(a,b)]+s[a]*div[b]+s[b]*div[a]-s[a]*s[b]*tr for a,b in idx])
# source in k space: s_ij(t) = ramp(t) Re[eps_ij e^{-iwt}] g ; corrected: minus delta_ij X, X = (tr s - S_00)/2 = (0 - S_00)/2 for traceless eps
trace_eps=np.trace(eps)
def src(t):
    ramp=min(1.0,t/10.0); ramp=0.5-0.5*np.cos(np.pi*ramp)
    ph=np.exp(-1j*w*t)
    out=np.zeros((6,)+ghat.shape,complex)
    for i,(a,b) in enumerate(idx):
        out[i]=ramp*0.5*(eps[a,b]*ph+np.conj(eps[a,b])*np.conj(ph))*ghat
    if law.endswith('corr'):
        # S_00 = -D_i D_j s_ij / w^2 ; D_i D_j -> -s_i s_j  =>  S_00 = + s_i s_j s_ij / w^2 ; X = (tr s - S_00)/2
        S00=sum(s[a]*s[b]*(out[gt(a,b)]) for a in range(3) for b in range(3))/w**2
        trs=out[0]+out[1]+out[2]
        Xk=(trs-S00)/2
        for i in range(3): out[i]=out[i]-Xk
    return out
# sample points: sphere radii and rays
def fib(n):
    i=np.arange(n)+0.5; ct=1-2*i/n; ph=np.pi*(1+5**0.5)*i; st=np.sqrt(1-ct**2)
    return np.stack([st*np.cos(ph),st*np.sin(ph),ct],1)
pts=[];tag=[]
dirs=fib(150)
R1,R2=24.0,36.0
for r in (R1,R2):
    for d in dirs: pts.append(r*d); tag.append(('s',r))
rays={'z':np.array([0,0,1.]),'x':np.array([1.,0,0]),'111':np.ones(3)/np.sqrt(3),'110':np.array([1,1,0])/np.sqrt(2)}
radii=[12,18,24,30,36]
for nm,d in rays.items():
    for r in radii: pts.append(r*d); tag.append((nm,r))
pts=np.array(pts)+N//2
# map_coordinates on array shifted so that origin at N//2
hist=[]
h0=np.zeros((6,)+ghat.shape,complex); h1=h0.copy()   # h(t-1), h(t)
ts=[]
t0=time.time()
for t in range(T):
    st=src(t)
    hn=2*h1+Lop(h1)-h0+st if law!='C2' else 2*F*h1-h0+st
    h0,h1=h1,hn
    # sample h1 = h(t+1)
    re=[np.fft.fftshift(np.fft.irfftn(h1[i],s=(N,N,N),axes=(0,1,2))) for i in range(6)]
    # fftshift puts origin at N//2 (index): fine for g defined with ifftshift
    hist.append(np.array([map_coordinates(r_,pts.T,order=1,mode='wrap') for r_ in re]))
    ts.append(t+1)
hist=np.array(hist); ts=np.array(ts,float)
# demodulate window
tw=(ts>=48)&(ts<=T)
A=np.stack([np.cos(w*ts[tw]),np.sin(w*ts[tw])],1)
coef=np.linalg.lstsq(A,hist[tw].reshape(tw.sum(),-1),rcond=None)[0]
Hc=(coef[0]+1j*coef[1]).reshape(6,len(pts))
resid=np.linalg.norm(A@coef-hist[tw].reshape(tw.sum(),-1))/np.linalg.norm(hist[tw])
np.save(os.path.join(HERE,'B1hist_%s_%s_N%d.npy'%(law,epol,N)),hist.astype(np.float32))
np.savez_compressed(os.path.join(HERE,'B1_%s_%s_N%d.npz'%(law,epol,N)),H=Hc,pts=pts-N//2,tag=np.array([f'{a}:{b}' for a,b in tag]),w=w,resid=resid)
print(law,epol,'done in %.0fs, fit residual %.2e'%(time.time()-t0,resid))
