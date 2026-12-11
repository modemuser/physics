from lib96 import *
import json
rng=np.random.default_rng(4)
R={}
w_=(np.eye(2)-1j*(sig[0]+sig[1]+sig[2]))/2      # unit quaternion w=(1+ex+ey+ez)/2 as 2x2 (e_a=-i sigma_a)
R['w unitary, det, rotation angle (cos(theta/2)=Re tr w/2)']=[float(np.abs(w_@w_.conj().T-np.eye(2)).max()),complex(np.linalg.det(w_)).real,float(2*np.degrees(np.arccos(np.trace(w_).real/2)))]
# rotation R_w on vectors: w sigma_a w^+ = sum R_ba sigma_b
Rw=np.array([[np.trace(sig[b]@w_@sig[a]@w_.conj().T).real/2 for a in range(3)] for b in range(3)])
R['R_w (rotation of the vector part by w)']=np.round(Rw,6).tolist()
# 1. S8 as Psi -> -Psi + (sum psi /2) w
e1=0
for _ in range(50):
    v=rng.normal(size=8)+1j*rng.normal(size=8); Pf,Pb=blockPsi(S8@v); Qf,Qb=blockPsi(v); s=v.sum()/2
    e1=max(e1,np.abs(Pf-(-Qf+s*w_)).max(),np.abs(Pb-(-Qb+s*w_)).max())
R['S8: Psi -> -Psi + (sum_8 psi / 2) w : error']=float(e1)
# 2. left walk: chi_L -> A chi_L A^+, chi_R constant
k=np.array([.3,-.7,1.1]); A=Astar(k); 
e2=0
for _ in range(20):
    ps=rng.normal(size=4)+1j*rng.normal(size=4); P=Psi_of(ps); Pn=Psi_of(A@ps)
    # A acts on psi comps; as a matrix map Psi -> g Psi ?
    pass
# find g: A on psi = left multiplication by g in 2x2 form
ps=np.array([1,0,0,0],complex); g=Psi_of(A@ps)    # image of Psi=1
e2=0
for _ in range(20):
    ps=rng.normal(size=4)+1j*rng.normal(size=4); P=Psi_of(ps); e2=max(e2,np.abs(Psi_of(A@ps)-g@P).max())
R['A(k)=left multiplication by g (SU(2)); err; det g']=[float(e2),complex(np.linalg.det(g)).real,float(np.abs(g-expm(1j*k[2]/2*sig[2])@expm(1j*k[1]/2*sig[1])@expm(1j*k[0]/2*sig[0])).max())]
# backward block B = A(-k)^+ also left
B=Arev(k); gb=Psi_of(B@np.array([1,0,0,0],complex)); e2b=0
for _ in range(20):
    ps=rng.normal(size=4)+1j*rng.normal(size=4); P=Psi_of(ps); e2b=max(e2b,np.abs(Psi_of(B@ps)-gb@P).max())
R['B=A(-k)^+ left multiplication too (err)']=float(e2b)
# 3. U0=Rev S8 on (Psi_+, Psi_-): Psi_- fixed, Psi_+ -> tr(w^+ Psi_+) w - Psi_+
e3=0;e3b=0;e3c=[0,0,0,0]
for _ in range(50):
    v=rng.normal(size=8)+1j*rng.normal(size=8); Pf,Pb=blockPsi(v); Pp=(Pf+Pb)/np.sqrt(2); Pm=(Pf-Pb)/np.sqrt(2)
    u=Rev@S8@v; Uf,Ub=blockPsi(u); Up=(Uf+Ub)/np.sqrt(2); Um_=(Uf-Ub)/np.sqrt(2)
    e3=max(e3,np.abs(Um_-Pm).max()); e3b=max(e3b,np.abs(Up-(np.trace(w_.conj().T@Pp)*w_-Pp)).max())
    # chi relations for the symmetric part
    nL,vL=nv(chiL(Pp)); nR,vR=nv(chiR(Pp)); nL2,vL2=nv(chiL(Up)); nR2,vR2=nv(chiR(Up))
    e3c[0]=max(e3c[0],abs(nL2-nL),abs(nR2-nR)); e3c[1]=max(e3c[1],np.abs(vL2+Rw@vR).max()); e3c[2]=max(e3c[2],np.abs(vR2+Rw.T@vL).max())
    e3c[3]=max(e3c[3],abs(np.linalg.det(Up)+np.linalg.det(Pp)) if False else abs(abs(np.linalg.det(Up))-abs(np.linalg.det(Pp))))
R['U0=Rev S8: antisym part fixed (err); sym part Psi_+ -> tr(w^+Psi_+) w - Psi_+ (err)']=[float(e3),float(e3b)]
R['on Psi_+: n_L,n_R kept (err); v_L-> -R_w v_R (err); v_R -> -R_w^T v_L (err); |det| kept (err)']=[float(x) for x in e3c]
# 4. the tick is not closed on (chi_L,chi_R) of the blocks: depends on the two extra numbers
def chis(Pf,Pb): return [nv(chiL(Pf)),nv(chiR(Pf)),nv(chiL(Pb)),nv(chiR(Pb))]
def flat(c): return np.concatenate([[x[0]]+list(x[1]) for x in c])
v=rng.normal(size=8)+1j*rng.normal(size=8); v/=np.linalg.norm(v)
Pf,Pb=blockPsi(v)
V=Vst(k)
base=flat(chis(*blockPsi(V@v)))
outs={}
# (a) global phase: trivially same
outs['global phase']=np.abs(flat(chis(*blockPsi(V@(np.exp(.8j)*v))))-base).max()
# (b) relative phase of Psi_b against Psi_f  (does not change any chi of the input)
ph=np.r_[np.ones(4),np.exp(.8j)*np.ones(4)]
outs['relative phase f/b (input chis unchanged)']=float(np.abs(flat(chis(*blockPsi(ph*v)))-flat(chis(Pf,Pb))).max()), float(np.abs(flat(chis(*blockPsi(V@(ph*v))))-base).max())
# (c) twist about each block's own v_R axis: Psi_f -> Psi_f g_f, Psi_b -> Psi_b g_b (input chis unchanged)
def twist(P,th):
    nR,vR=nv(chiR(P)); vh=vR/np.linalg.norm(vR); return P@expm(1j*th*sum(vh[a]*sig[a] for a in range(3)))
Tf,Tb=twist(Pf,.6),twist(Pb,-.9)
inp_same=float(np.abs(flat(chis(Tf,Tb))-flat(chis(Pf,Pb))).max())
vt=np.r_[psi_of(Tf),psi_of(Tb)]
outs['twist of each block about its own axis (input chis unchanged, err)']=inp_same, float(np.abs(flat(chis(*blockPsi(V@vt)))-base).max())
# (d) pure left walk (no scattering): closed
Vp=Rev@blk(Astar(k),Arev(k))
b0=flat(chis(*blockPsi(Vp@v)))
outs['left walk + Rev only: dependence on relative phase / twist']=float(np.abs(flat(chis(*blockPsi(Vp@(ph*v))))-b0).max()), float(np.abs(flat(chis(*blockPsi(Vp@vt)))-b0).max())
R['dependence of the tick output chis on input phases not seen by the input chis']={k_:(list(map(float,v_)) if isinstance(v_,tuple) else float(v_)) for k_,v_ in outs.items()}
# 5. entry-by-entry example of S8 on one block: alpha,omega,c before and after
Pf,Pb=blockPsi(v); s=v.sum()/2; Pf2=-Pf+s*w_
a0=aoc(chiL(Pf)); a1=aoc(chiL(Pf2)); r0=aoc(chiR(Pf)); r1=aoc(chiR(Pf2))
R['S8 on forward block: chi_L (alpha,omega,c) before/after; chi_R before/after']=[[a0[0],a0[1],complex(a0[2]).real,complex(a0[2]).imag],[a1[0],a1[1],complex(a1[2]).real,complex(a1[2]).imag],[r0[0],r0[1],complex(r0[2]).real,complex(r0[2]).imag],[r1[0],r1[1],complex(r1[2]).real,complex(r1[2]).imag]]
# formula: chi_L' = chi_L + |s|^2 1 - s Psi w^+ - conj(s) w Psi^+
fml=chiL(Pf)+abs(s)**2*np.eye(2)-np.conj(s)*Pf@w_.conj().T-s*w_@Pf.conj().T
R['S8 formula chi_L\' = chi_L + |s|^2 - s Psi w^+ - s* w Psi^+ : err; chi_R\' similarly']=[float(np.abs(fml-chiL(Pf2)).max()), float(np.abs(chiR(Pf)+abs(s)**2*np.eye(2)-s*Pf.conj().T@w_-np.conj(s)*w_.conj().T@Pf-chiR(Pf2)).max())]
# 6. left turn alone: chi_L -> g chi_L g^+, chi_R const
g=Psi_of(Astar(k)@np.array([1,0,0,0],complex)); P=Psi_of(rng.normal(size=4)+1j*rng.normal(size=4)); P2=g@P
R['left walk: chi_L -> g chi_L g^+ (err), chi_R unchanged (err)']=[float(np.abs(chiL(P2)-g@chiL(P)@g.conj().T).max()),float(np.abs(chiR(P2)-chiR(P)).max())]
# (alpha,omega,c) transformation of the left walk: g = W(k/2): vector part rotated by R(g)
json.dump(R,open('res4.json','w'),indent=1,default=str)
for k_,v_ in R.items(): print(k_,'->',v_)
