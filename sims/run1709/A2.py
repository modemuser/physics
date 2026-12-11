# (a) S5 content of the two light-speed states of (ii); (b) helicity-2 weight of a pair of movers WITHOUT equal sharing (relative momentum q)
from A import *
import itertools
from scipy.linalg import schur
Uf,Tm,name,B=sym2()
K=0.02; Kv=np.array([0,0,K,0.])
M=Uf(Kv); T_,Z=schur(M,output='complex'); ph=np.angle(np.diag(T_))
i=np.argmin(abs(ph-C*K))   # +c state
psi=B@Z[:,i]      # 100-vector
print('phase/(K c)=',ph[i]/(K*C))
# S5 action on 10 labels
def perm_mat(p):
    P=np.zeros((10,10))
    for a,(i_,s_) in enumerate(LAB):
        P[LAB.index((p[i_],s_)),a]=1
    return P
chars={ (1,1,1,1,1):5,(2,1,1,1):1,(2,2,1):1,(3,1,1):-1,(3,2):1,(4,1):-1,(5,):0}
def ctype(p):
    seen=set(); c=[]
    for a in range(5):
        if a in seen: continue
        l=0;b=a
        while b not in seen: seen.add(b); b=p[b]; l+=1
        c.append(l)
    return tuple(sorted(c,reverse=True))
P5=np.zeros((100,100)); P1=np.zeros((100,100)); P4=np.zeros((100,100))
chi4={(1,1,1,1,1):4,(2,1,1,1):2,(2,2,1):0,(3,1,1):1,(3,2):-1,(4,1):0,(5,):-1}
for p in itertools.permutations(range(5)):
    Pm=perm_mat(p); R=np.kron(Pm,Pm); ct=ctype(p)
    P5+=chars[ct]*R*5/120; P4+=chi4[ct]*R*4/120; P1+=R/120
print('S5 weights of the +c state: 1: %.4f  4: %.4f  5: %.4f'%tuple(np.vdot(psi,P@psi).real for P in (P1,P4,P5)))
# also weight on forward-forward pairs (sigma=+,+)
ff=np.zeros(100)
for a in range(5):
    for b in range(5): ff[a*10+b]=1
print('weight on (fwd,fwd) labels: %.4f ; (bwd,bwd): %.4f'%(np.sum(np.abs(psi[:])**2*ff), np.sum(np.abs(psi)**2*ff[::-1].reshape(10,10).T.ravel()) if False else np.sum(np.abs(psi.reshape(10,10)[5:,5:])**2)))
# (b) two movers at K/2+q, K/2-q (no equal sharing)
def mover_vec(k):
    ev,V=np.linalg.eig(U1(k)); w=w1(k); j=np.argmin(abs(ev-np.exp(1j*w))); u=V[:,j]; u=u/np.linalg.norm(u)
    return u
J=Jtensor(np.array([0,0,1.]))
evJ,VJ=np.linalg.eigh(J)
print('q(transverse x)   E-excess/(cK)   |T|^2  weight m=2   weight m=0   (T = sym tensor of the two arrival vectors)')
for q in (0.0,0.002,0.005,0.01,0.02,0.05):
    for qdir,lab in ((np.array([1,0,0,0.]),'x'),(np.array([0,0,0,1.]),'y(hid)')):
        k1=Kv/2+q*qdir; k2=Kv/2-q*qdir
        u1,u2=mover_vec(k1),mover_vec(k2)
        w1v=u1@V10; w2v=u2@V10
        T=(np.outer(w1v,w2v)+np.outer(w2v,w1v)).ravel()
        c=VJ.conj().T@T; tot=np.vdot(T,T).real
        wm=lambda m: np.sum(np.abs(c[np.abs(evJ-m)<1e-9])**2)/tot
        print('%7.3f %s   %.3e   %.3e  %.3e  %.3e'%(q,lab,(w1(k1)+w1(k2)-C*K)/(C*K),tot,wm(2)+wm(-2),wm(0)))
