import sys, json, numpy as np, sympy as sp, itertools
sys.path.insert(0,'<local-path>')
from lib89 import *
from scipy.linalg import null_space
out={}
# ---------- 1a exact algebra
s2=sp.sqrt(2)
E=sp.Matrix([[1,1],[1,-1]])/s2; Z=sp.Matrix([[1,0],[0,-1]]); J=sp.Matrix([[0,-1],[1,0]])
EZ=sp.simplify(E*Z); ZE=sp.simplify(Z*E)
out['EZ']=str(EZ.tolist()); out['ZE']=str(ZE.tolist())
out['EZ^2==J']=bool(sp.simplify(EZ**2-J)==sp.zeros(2)); out['ZE^2==-J']=bool(sp.simplify(ZE**2+J)==sp.zeros(2))
out['EZ^4==-1']=bool(sp.simplify(EZ**4+sp.eye(2))==sp.zeros(2)); out['EZ^8==1']=bool(sp.simplify(EZ**8-sp.eye(2))==sp.zeros(2))
out['E^2==1']=bool(sp.simplify(E*E-sp.eye(2))==sp.zeros(2))
out['(1+J)/sqrt2==EZ']=bool(sp.simplify((sp.eye(2)+J)/s2-EZ)==sp.zeros(2))
# J = EZEZ : event, NOT, event, NOT. Also E Z E = ? 
out['EZE']=str(sp.simplify(E*Z*E).tolist())
# NOT as swap instead of sign: X=[[0,1],[1,0]]: E X = ?
Xs=sp.Matrix([[0,1],[1,0]]); out['E*swap']=str(sp.simplify(E*Xs).tolist()); out['(E swap)^2']=str(sp.simplify((E*Xs)**2).tolist())
# ---------- 1b real form
sx=np.array([[0,1],[1,0.]]); sz=np.diag([1,-1.]); Jc=np.array([[0,-1],[1,0.]])  # = -i sigma_y real part
Jint=np.array([[0,-1],[1,0.]])
def Hreal(d): return (np.kron(sz,np.eye(2))+np.cos(d)*np.kron(sx,np.eye(2))+np.sin(d)*np.kron(Jc,Jint))/np.sqrt(2)
d=2/9
Hc=np.array([[1,np.exp(-1j*d)],[np.exp(1j*d),-1]])/np.sqrt(2)
H=Hreal(d); out['Hreal symmetric']=float(np.abs(H-H.T).max()); out['Hreal^2-1']=float(np.abs(H@H-np.eye(4)).max())
# check homomorphism: complex phase->real: x+iy -> x+yJ
def realify(Mc):
    n=Mc.shape[0]; R=np.zeros((2*n,2*n))
    for i in range(n):
        for j in range(n):
            R[2*i:2*i+2,2*j:2*j+2]=Mc[i,j].real*np.eye(2)+Mc[i,j].imag*Jint
    return R
out['Hreal==realify(Hc)']=float(np.abs(realify(Hc)-H).max())
# the term structure: sin delta (J_copy (x) J_int) symmetric, square +1
T=np.kron(Jc,Jint); out['(Jcopy x Jint) symmetric,square']=[float(np.abs(T-T.T).max()),float(np.abs(T@T-np.eye(4)).max())]
# 6x6 real family matrix: three events
def event_c(i,j,dl,nc=3): return event(i,j,dl,nc)
Mc=sum(event(i,(i+1)%3,d) for i in range(3)); out['sum events == Mfam']=float(np.abs(Mc-Mfam(d)).max())
MR=realify(Mc); ev=np.sort(np.linalg.eigvalsh(MR)); pred=np.sort(np.r_[[1+np.sqrt(2)*np.cos(d+2*np.pi*n/3) for n in range(3)]*2])
out['M^R eigenvalues']=ev.tolist(); out['M^R eig dev from 1+sqrt2cos(delta+2pi n/3) twice']=float(np.abs(ev-pred).max())
# sum of real events directly
MR2=sum(realify(event(i,(i+1)%3,d)) for i in range(3)); out['sum of real events==M^R']=float(np.abs(MR2-MR).max())
# delta -> -delta : same set? and the J=+i / -i halves
w,v=np.linalg.eigh(MR)
Jbig=np.kron(np.eye(3),Jint); out['[M^R,Jint]']=float(np.abs(MR@Jbig-Jbig@MR).max())
evJ=np.linalg.eigvals(Jbig)  # +-i
# halves: projector onto J=+i
Pp=(np.eye(6)-1j*Jbig)/2  # J=+i eigenspace
Mp=Pp@MR@Pp
# in the +i sector the matrix is M(delta); in the -i sector M(-delta)
ev_plus=np.sort(np.linalg.eigvals(Mfam(d)).real); ev_minus=np.sort(np.linalg.eigvals(Mfam(-d)).real)
out['spectrum delta vs -delta equal']=float(np.abs(ev_plus-ev_minus).max())
# explicit sector check: eigenvalues of M^R restricted to J=+i vs M(delta)
U=np.linalg.svd(Pp)[0][:,:3]  # basis of J=+i space
Msec=U.conj().T@MR@U; out['J=+i sector spectrum']=np.sort(np.linalg.eigvals(Msec).real).tolist(); out['J=-i sector spectrum']=np.sort(np.linalg.eigvals((lambda U2:U2.conj().T@MR@U2)(np.linalg.svd(np.eye(6)-Pp)[0][:,:3])).real).tolist()
# conjugation by an orthogonal operator mapping +i to -i sector: Jint -> -Jint is  diag(1,-1)=Z on the internal plane: Z J Z = -J. Z-conjugation sends M^R(delta) to M^R(-delta)
Zc=np.kron(np.eye(3),sz); out['Z Jint Z=-Jint']=float(np.abs(Zc@Jbig@Zc+Jbig).max()); out['Z M^R(delta) Z - M^R(-delta)']=float(np.abs(Zc@MR@Zc-realify(Mfam(-d))).max())
out['mass pair (particle, antiparticle) = delta and -delta halves swapped by Z (internal reflection, K)']=True
json.dump(out,open('a_results.json','w'),indent=1,default=str)
for k,v in out.items(): print(k,v)
