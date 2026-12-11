import numpy as np
from math import *
rng=np.random.default_rng(17451)
w=np.exp(2j*pi/3); s=1/sqrt(2)
P=np.roll(np.eye(3),1,axis=0).astype(complex)   # P e_j = e_{j+1}
def M(d): u=np.exp(1j*d); return np.eye(3)+s*(u*P+np.conj(u)*P.T)
d=2/9; Mm=M(d)
print("[M,P] norm",np.linalg.norm(Mm@P-P@Mm))
F=np.array([[w**(j*k) for k in range(3)] for j in range(3)])/sqrt(3)   # columns = Fourier modes
ev=np.diag(F.conj().T@Mm@F).real; print("Fourier-diagonal:",np.linalg.norm(F.conj().T@Mm@F-np.diag(ev)),"eigenvalues in column order",np.round(ev,4))
print("expected 1+sqrt2 cos(d+2pi j/3), j=0..2:",np.round([1+sqrt(2)*cos(d+2*pi*j/3) for j in range(3)],4))
print("P eigenvalue of mode k:",np.round(np.diag(F.conj().T@P@F),4))
print("|U|^2 Fourier:",np.round(abs(F)**2,4))
# PMNS guide (from memory): sin2 th12=0.307, th23=0.55, th13=0.022, delta_CP unknown -> 0 and 3pi/2
def pmns(s12,s23,s13,dcp):
    c12,c23,c13=[sqrt(1-x) for x in (s12,s23,s13)]; a12,a23,a13=[sqrt(x) for x in (s12,s23,s13)]
    e=np.exp(1j*dcp)
    return np.array([[c12*c13,a12*c13,a13/e],
      [-a12*c23-c12*a23*a13*e,c12*c23-a12*a23*a13*e,a23*c13],
      [a12*a23-c12*c23*a13*e,-c12*a23-a12*c23*a13*e,c23*c13]])
for dc in (0,1.5*pi):
    U=pmns(0.307,0.55,0.022,dc); a=abs(U)**2
    print("PMNS |U|^2 (dCP=%.2f):"%dc,np.round(a,3).tolist(),"max|.-1/3|=%.3f"%abs(a-1/3).max(),"Frobenius dist from 1/3=%.3f"%np.linalg.norm(a-1/3))
# TM2: column 2 = (1,1,1)/sqrt3 -> sin2 th12 relation: |Ue2|^2=1/3 ; observed 0.30
# eigen-gaps of sigma for charged leptons (delta=2/9) and neutrinos (delta=0.478)
for nm,dd in (("charged leptons d=2/9",2/9),("neutrino normal d=0.4783",0.47829)):
    sg=np.sort(1+sqrt(2)*np.cos(dd+2*pi/3*np.arange(3))); print(nm,"sigma",np.round(sg,4),"gaps",np.round(np.diff(sg),4))
# non-circulant part: Hermitian N with only Z3 charge +-1; relative size eps (Frobenius)
def noncirc():
    X=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); X=X+X.conj().T
    # project out circulant (diagonal-wise means)
    C=np.zeros((3,3),complex)
    for k in range(3):
        m=np.mean([X[(i+k)%3,i] for i in range(3)])
        for i in range(3): C[(i+k)%3,i]=m
    return X-C
def mixing(Mat):
    Fe=np.linalg.eigh(Mat)[1]; ev=np.linalg.eigh(Mat)[0]
    # compare to the circulant eigenbasis (Fourier) sorted by the circulant eigenvalue
    return ev,Fe
for share_name,share in (("N^2/M^2 = 1.9%",0.019),("N/M = 1.9%",0.019**2)):
    eps=sqrt(share) if "^2" in share_name else 0.019
    out=[]
    for _ in range(4000):
        N=noncirc(); N*=eps*np.linalg.norm(Mm)/np.linalg.norm(N)
        e0,V0=np.linalg.eigh(Mm); e1,V1=np.linalg.eigh(Mm+N)
        out.append(abs(V0.conj().T@V1)**2)
    out=np.array(out); off=out.copy()
    print(share_name,"mean |overlap|^2 matrix (rows: circulant modes sorted by sigma; cols: perturbed)\n",np.round(out.mean(0),5),"\n median largest off-diagonal:",np.round(np.median(np.max(out*(1-np.eye(3)),axis=(1,2))),5))
# what N size gives a Cabibbo-like 0.05 (sin^2) between lightest two? by gaps ratio
sg=np.sort(1+sqrt(2)*np.cos(2/9+2*pi/3*np.arange(3)))
print("first order: sin(theta_ij) ~ |N_ij|/gap ; for leptons gaps",np.round(np.diff(sg),3),"; need |N|~ gap*sin(0.225)=",np.round(np.diff(sg)*0.225,3),"vs |N| ~ 0.019*|M|_F =",round(0.019*np.linalg.norm(Mm),3) )
# both sectors circulant: PMNS = F_e^+ F_nu = 1 exactly
Mn=M(0.47829*1.0)
Ue=np.linalg.eigh(Mm)[1]; Un=np.linalg.eigh(Mn)[1]
print("both circulant: |U_e^+ U_nu|^2 =",np.round(abs(Ue.conj().T@Un)**2,3).tolist(),"(a permutation of the Fourier column labels: identity, after matching columns)")
# charged copy-diagonal, neutrino circulant: PMNS = Fourier
