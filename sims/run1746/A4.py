# run 1746 A(iii-b): small light wave eps on a uniform background psi0 on the four links: dP_ij = psi0 (eps_i+eps_j). Tensor content (via the 6x6 map P_ij=s_i^a s_j^b h_ab) and helicity.
import sys; sys.path.insert(0,'<local-path>')
from lib25 import *
EPSV=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float); S=EPSV/2
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
sym=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
M=np.zeros((6,6))
for r,(i,j) in enumerate(pairs):
    for c,(a,b) in enumerate(sym):
        M[r,c]=S[i,a]*S[j,b] if a==b else S[i,a]*S[j,b]+S[i,b]*S[j,a]
print('det of map h->P (6 pair counts):',np.linalg.det(M))
def h_from_P(P):
    x=np.linalg.solve(M,P); h=np.zeros((3,3),complex)
    for c,(a,b) in enumerate(sym): h[a,b]=h[b,a]=x[c]
    return h
def Jn_sym(n):
    Sn=sn(n); I=np.eye(3); return np.kron(Sn,I)+np.kron(I,Sn)
def hw(h,n):
    H=Jn_sym(n); w,V=np.linalg.eigh(H); v=h.reshape(9); out={}
    for m in (-2,-1,0,1,2):
        sel=np.abs(w-m)<1e-6; out[m]=np.sum(np.abs(V[:,sel].conj().T@v)**2)/np.sum(np.abs(v)**2)
    return out
for nm,d in (('z',[0,0,1]),('x',[1,0,0]),('110',[1,1,0]),('111',[1,1,1]),('123',[1,2,3])):
    n=np.array(d,float); n/=np.linalg.norm(n); k=0.05
    for band_ in ('qm','qp'):
        e,p,v=pol(k*n,band_)
        eps=np.array([ (EPSV[i]@e)/np.sqrt(8) for i in range(4)])    # link amplitudes of the wave
        psi0=1.0
        dP=np.array([psi0*(eps[i]+eps[j]) for (i,j) in pairs])
        h=h_from_P(dP)
        tr=np.trace(h); hn=np.linalg.norm(h)
        w=hw(h,n)
        # second order: eps_i eps_j
        P2=np.array([eps[i]*eps[j] for (i,j) in pairs]); h2=h_from_P(P2); w2=hw(h2,n)
        # T2-structure test: is h of form eps_abc e_c (off-diagonal only)?
        diag=np.linalg.norm(np.diag(h))/hn
        print('%-4s %s  linear dP: trace/|h|=%.1e diag share=%.1e  helicity weights m=-2..2: %s | sum eps_i=%.1e | quadratic eps eps: m weights %s'%(nm,band_,abs(tr)/hn,diag,' '.join('%.3f'%w[m] for m in (-2,-1,0,1,2)),abs(eps.sum()),' '.join('%.3f'%w2[m] for m in (-2,-1,0,1,2))))
# which tensor: h_xy ~ e_z etc?
e=np.array([0.3,0.5j,-0.7+0.1j]); eps=np.array([(EPSV[i]@e)/np.sqrt(8) for i in range(4)])
dP=np.array([eps[i]+eps[j] for (i,j) in pairs]); h=h_from_P(dP)
print('generic e: h=',np.round(h,4),'\n e=',e,' ratios h_yz/e_x,h_xz/e_y,h_xy/e_z:',h[1,2]/e[0],h[0,2]/e[1],h[0,1]/e[2])
