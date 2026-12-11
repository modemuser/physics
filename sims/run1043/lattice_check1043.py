# independent check of run 1043's 16x16 form against the lattice walk of Dirac3.lean / Dwell.lean
import os, sys, io, contextlib, numpy as np
D=sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
src=open(os.path.join(D,"run1043","unused1043.py")).read().split("# a check of the 16 x 16")[0]
src=src.replace('os.path.join(HERE, "..", "run1042", "octo1042.py")','os.path.join(D,"run1042","octo1042.py")').replace('os.path.dirname(os.path.abspath(__file__))','D')
with contextlib.redirect_stdout(io.StringIO()): exec(src)
# my own quaternion arithmetic on arrays (...,4)
def qmul(a,b):
    w1,x1,y1,z1=[a[...,i] for i in range(4)]; w2,x2,y2,z2=[b[...,i] for i in range(4)]
    return np.stack([w1*w2-x1*x2-y1*y2-z1*z2, w1*x2+x1*w2+y1*z2-z1*y2, w1*y2-x1*z2+y1*w2+z1*x2, w1*z2+x1*y2-y1*x2+z1*w2],-1)
conj=lambda a: a*np.array([1,-1,-1,-1.])
I_=np.array([0,1.,0,0]); J_=np.array([0,0,1.,0]); K_=np.array([0,0,0,1.])
N=9
sh=lambda psi,a,d: np.roll(psi,d,axis=a)          # sh(psi,a,+1)(n) = psi(n - ax a)
def move(q,a,psi):
    m=sh(psi,a,1); p=sh(psi,a,-1)
    return 0.5*(m-qmul(qmul(q,m),I_))+0.5*(p+qmul(qmul(q,p),I_))
def moveInv(q,a,psi):
    m=sh(psi,a,1); p=sh(psi,a,-1)
    return 0.5*(p-qmul(qmul(q,p),I_))+0.5*(m+qmul(qmul(q,m),I_))
weylMove=lambda psi: move(I_,0,move(J_,1,move(K_,2,psi)))
weylInv=lambda psi: moveInv(K_,2,moveInv(J_,1,moveInv(I_,0,psi)))
def flipQ(P,M,q):   # left multiplication by the octonion (q0, d), d = ql + qi i + qj j + qk k, product (a,b)(c,d)=(ac - d conj b, conj a d + c b)
    d=np.array([q[1],q[2],q[3],q[4]])
    return q[0]*P-qmul(M,conj(d)), q[0]*M+qmul(P,d)
idx=np.stack(np.meshgrid(np.arange(N),np.arange(N),np.arange(N),indexing="ij"),-1)
def pw(p,chi):
    t=idx@p; ce=np.stack([np.cos(t),np.sin(t),0*t,0*t],-1); return qmul(np.broadcast_to(chi,ce.shape),ce)
rng=np.random.default_rng(3); worst=0; worst_wrong=0
for trial in range(20):
    p=2*np.pi*rng.integers(1,5,3)*rng.choice([1,-1],3)/N
    q=rng.standard_normal(5); q/=np.linalg.norm(q)
    c=rng.standard_normal(16)          # (P+,M+,P-,M-)
    P=pw(p,c[0:4])+pw(-p,c[8:12]); M=pw(p,c[4:8])+pw(-p,c[12:16])
    P1,M1=flipQ(weylMove(P),weylInv(M),q)
    c2=step16(p,q)@c
    Pp=pw(p,c2[0:4])+pw(-p,c2[8:12]); Mp=pw(p,c2[4:8])+pw(-p,c2[12:16])
    worst=max(worst,np.abs(P1-Pp).max(),np.abs(M1-Mp).max())
    # a wrong form for comparison: move at +p in both blocks
    Dg=q[0]*I8+q[1]*U["l"]+q[2]*U["il"]; Of=q[3]*U["jl"]+q[4]*U["kl"]; mvw=np.block([[Lm(emb(weyl(p))),np.zeros((8,8))],[np.zeros((8,8)),Lm(emb(weyl(p)))]])
    c3=np.block([[Dg,Of],[Of,Dg]])@mvw@c
    worst_wrong=max(worst_wrong,np.abs(P1-pw(p,c3[0:4])-pw(-p,c3[8:12])).max())
print("lattice step (Lean defs, N=9 periodic) against step16 on waves at p and -p: %.1e   (a deliberately wrong block form: %.1e)"%(worst,worst_wrong))
# and the lattice step law: eigen-phases via power: apply step to check E=|p-a|,p+a along an axis is from step16 only (not redone here)
