from lib96 import *
import json, sympy as sp
rng=np.random.default_rng(1696)
R={}
def rpsi(): return rng.normal(size=4)+1j*rng.normal(size=4)
# P1: identities
err=[0,0,0,0]
for _ in range(200):
    ps=rpsi(); P=Psi_of(ps)
    HL,HR=chiL(P),chiR(P)
    nL,vL=nv(HL); nR,vR=nv(HR)
    err[0]=max(err[0],abs(nL-nR), abs(2*nL-2*np.sum(abs(ps)**2)))   # tr/2 = sum |psi|^2 ... tr chi = 2 sum|psi|^2
    err[1]=max(err[1],abs(np.linalg.det(HL)-abs(np.linalg.det(P))**2),abs(np.linalg.det(HR)-abs(np.linalg.det(P))**2))
    err[2]=max(err[2],abs(np.linalg.norm(vL)-np.linalg.norm(vR)))
    dP=ps[0]**2+ps[1]**2+ps[2]**2+ps[3]**2
    err[3]=max(err[3],abs(np.linalg.det(P)-dP))
R['P1: |n_L-n_R|, |tr-2 sum|psi|^2|; det chi vs |det Psi|^2; ||v_L|-|v_R||; det Psi vs psi.psi']=[float(e) for e in err]
# fix: n=tr/2 = sum|psi|^2 ; check
# P2: formulas for v_L, v_R
cyc=[(0,1,2),(1,2,0),(2,0,1)]
e2=0
for _ in range(200):
    ps=rpsi(); P=Psi_of(ps); _,vL=nv(chiL(P)); _,vR=nv(chiR(P))
    fL=np.array([-2*(np.imag(ps[0]*np.conj(ps[a+1]))+np.imag(ps[b+1]*np.conj(ps[c+1]))) for a,b,c in cyc])
    fR=np.array([-2*(np.imag(ps[0]*np.conj(ps[a+1]))-np.imag(ps[b+1]*np.conj(ps[c+1]))) for a,b,c in cyc])
    e2=max(e2,np.abs(vL-fL).max(),np.abs(vR-fR).max())
R['P2: max error of v_L,v_R formulas (self-dual/anti-self-dual of Im rho)']=float(e2)
# fibre: Jacobian of (n,vL,vR) w.r.t. 8 real params
def f(x):
    ps=x[:4]+1j*x[4:]; P=Psi_of(ps); nL,vL=nv(chiL(P)); nR,vR=nv(chiR(P)); return np.r_[nL,vL,nR,vR]
x0=np.r_[rng.normal(size=8)]
h=1e-6; J=np.array([(f(x0+h*e)-f(x0-h*e))/(2*h) for e in np.eye(8)]).T   # 8 x 8 (n_L,vL(3),n_R,vR(3))
sv=np.linalg.svd(J,compute_uv=False)
R['Jacobian singular values (rank of (n,vL,vR) as a map of Psi)']=np.round(sv,6).tolist()
# independent outputs: n, vL, vR with nL=nR : count distinct numbers: n, vL(3), vR(3) = 7, minus |vL|=|vR| constraint = 6
u,s,vh=np.linalg.svd(J); null=vh[s<1e-6]
P0=Psi_of(x0[:4]+1j*x0[4:]); nL,vL=nv(chiL(P0)); nR,vR=nv(chiR(P0))
vhat=vR/np.linalg.norm(vR)
gen1=np.r_[(1j*P0).reshape(4)]; gen2=(P0@(1j*sum(vhat[a]*sig[a] for a in range(3)))).reshape(4)
def toreal(Pm): ps=psi_of(Pm.reshape(2,2)); return np.r_[ps.real,ps.imag]
g1=toreal(1j*P0); g2=toreal(P0@(1j*sum(vhat[a]*sig[a] for a in range(3))))
# does the null space of J equal span(g1,g2)?
G=np.vstack([g1,g2]); 
resid=max(np.linalg.norm(null.T@(null@g)-g) for g in (g1,g2))
R['null space of J: dimension; (i Psi) and (Psi i vhat.sigma) lie in it (residual)']=[int(null.shape[0]),float(resid)]
# which numbers do the 2 generators change? det Psi
th=0.7
Pb=P0@expm(1j*th*sum(vhat[a]*sig[a] for a in range(3)))
R['twist leaves det Psi, chi_L, chi_R: |d det|, |d chiL|, |d chiR|']=[float(abs(np.linalg.det(Pb)-np.linalg.det(P0))),float(np.abs(chiL(Pb)-chiL(P0)).max()),float(np.abs(chiR(Pb)-chiR(P0)).max())]
Pp=np.exp(0.7j)*P0
R['overall phase: det Psi picks up e^{2 i phi}: ratio']=[complex(np.linalg.det(Pp)/np.linalg.det(P0)).real,complex(np.linalg.det(Pp)/np.linalg.det(P0)).imag,float(np.cos(1.4)),float(np.sin(1.4))]
# q1 + i q2 : v_L, v_R from two real quaternions
# P3: symmetric cases
res3={}
for z in range(3):
    ps=rpsi(); ps[z+1]=0; P=Psi_of(ps); _,vL=nv(chiL(P)); _,vR=nv(chiR(P)); a_L,w_L,cL=aoc(chiL(P)); a_R,w_R,cR=aoc(chiR(P))
    res3['link %d silent: vL, vR'%(z+1)]=[np.round(vL,4).tolist(),np.round(vR,4).tolist()]
ps=rpsi(); ps[3]=0; P=Psi_of(ps); aL,wL,cL=aoc(chiL(P)); aR,wR,cR=aoc(chiR(P))
res3['psi3=0 example: alpha_L,omega_L,c_L | alpha_R,omega_R,c_R']=[aL,wL,complex(cL).real,complex(cL).imag,aR,wR,complex(cR).real,complex(cR).imag]
# real-M case a=d
M=np.array([[1.3,0.4],[-0.7,1.3]]); 
res3['real M with a=d: chi_A=MM^T, chi_B=M^T M']=[(M@M.T).tolist(),(M.T@M).tolist()]
# general condition: dimension of family {Psi: chi_R = sigma_x chi_L^T sigma_x}: solve numerically via random search by least squares
def cond(x):
    ps=x[:4]+1j*x[4:]; P=Psi_of(ps); HL,HR=chiL(P),chiR(P); return np.r_[(HR-sig[0]@HL.T@sig[0]).real.ravel(),(HR-sig[0]@HL.T@sig[0]).imag.ravel()]
# jacobian rank at a point on family psi3=0
x1=np.r_[ps.real,ps.imag]
Jc=np.array([(cond(x1+h*e)-cond(x1-h*e))/(2*h) for e in np.eye(8)]).T
sc=np.linalg.svd(Jc,compute_uv=False)
res3['constraint Jacobian sing.vals at psi3=0 point (dimension of family = 8 - rank)']=np.round(sc,5).tolist()
# conditions as formulas: flip z iff Im psi0 psi3*=Im psi2 psi3*=Im psi3 psi1*=0 : general psi with common phase on psi3
ps=rpsi(); ps[3]=abs(ps[3])*np.exp(1j*np.angle(ps[0]))  # phase aligned with psi0 only
res3['aligned only with psi0: vL,vR']=[np.round(nv(chiL(Psi_of(ps)))[1],4).tolist(),np.round(nv(chiR(Psi_of(ps)))[1],4).tolist()]
ps=rpsi(); ph=np.exp(1j*0.9); ps=np.array([abs(x)*ph for x in ps])*np.array([1,-1,1,-1])  # all real up to a common phase
res3['all real up to common phase: vL,vR, det Psi, concurrence']=[np.round(nv(chiL(Psi_of(ps)))[1],6).tolist(),np.round(nv(chiR(Psi_of(ps)))[1],6).tolist(),abs(np.linalg.det(Psi_of(ps)))/np.sum(abs(ps)**2)]
# transposition: Psi symmetric iff psi2=0 -> chi_R = chi_L^T (c<->c*, v_y flips)
ps=rpsi(); ps[2]=0; P=Psi_of(ps); res3['Psi symmetric (psi2=0): chiR - chiL^T']=float(np.abs(chiR(P)-chiL(P).T).max())
R['P3']=res3
# concurrence = 2|detPsi|/tr(Psi^+Psi) ; det chi / (tr chi/2)^2 = C^2
ps=rpsi(); P=Psi_of(ps); H=chiL(P)
R['det chi/(tr chi/2)^2 vs concurrence^2']=[float(np.linalg.det(H).real/(np.trace(H).real/2)**2),float((2*abs(np.linalg.det(P))/np.trace(P.conj().T@P).real)**2)]
# q1 + i q2: v_L = 2 Vec(q2 q1bar)?? test
def quat(p): return Psi_of(p)   # real quaternion as 2x2
e=0
for _ in range(50):
    q1=rng.normal(size=4); q2=rng.normal(size=4); P=Psi_of(q1+1j*q2)
    _,vL=nv(chiL(P)); _,vR=nv(chiR(P))
    A=quat(q2)@quat(q1).conj().T   # q2 qbar1 as 2x2
    B=quat(q1).conj().T@quat(q2)
    # vector part: coefficient of sigma_a in A; A = s + (-i vec).sigma form
    vecA=np.array([np.trace(sig[a]@A)/2 for a in range(3)])  # = -i*vec
    vecB=np.array([np.trace(sig[a]@B)/2 for a in range(3)])
    e=max(e,np.abs(vL-(-2*np.imag(vecA*1j)*0+2*np.array([ (1j*x).real*0 + (x/(-1j)).real for x in vecA]))).max()) if False else e
json.dump(R,open('res1.json','w'),indent=1,default=str)
for k,v in R.items(): print(k,'->',v)
