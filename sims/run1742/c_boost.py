# Run 1742 C: boosted body on a dealt clock: effective mass m_k from the exact Floquet dispersion, branch tracked by continuity in k from k=0
from fractions import Fraction as Fr
import numpy as np
np.set_printoptions(precision=6,suppress=True,linewidth=170)
sx=np.array([[0,1],[1,0]],complex)
def coin(m): return np.cos(m)*np.eye(2)-1j*np.sin(m)*sx
def S(k): return np.diag([np.exp(-1j*k),np.exp(1j*k)])
def word(q,r): return [((n+1)*q.numerator)//q.denominator-(n*q.numerator)//q.denominator for n in range(r)]
def Theta(q,mu,k):
    r=q.denominator; M=np.eye(2,dtype=complex)
    for e in word(q,r): M=S(k)@(coin(mu) if e else np.eye(2))@M
    return np.arccos(np.clip(np.real(np.trace(M))/2,-1,1)),r
def track(q,mu,ks):
    w=float(q)*mu; out=[]
    prev_k=0.0; 
    for k in ks:
        Th,r=Theta(q,mu,k); cands=[(sg*Th+2*np.pi*j)/r for sg in (1,-1) for j in range(-r,r+1)]
        wn=min(cands,key=lambda c:abs(c-w)); amb=sorted(abs(c-w) for c in cands)[:2]
        out.append((wn,amb[1]-amb[0])); w=wn
    return out
sig=np.array([0.0016281,0.336646,5.661726]); m0=0.07; mus=m0*sig
print("exact amplitude walk (run 1704 form, q=1): cos w = cos mu cos k, so m_k = mu at every k and ratios fixed: by construction.")
print("dealt: m_k = arccos(cos w/cos k), w from the exact Floquet product (branch tracked by continuity in k), compared with q mu; rel = m_k/(q mu) - 1")
ks=np.arange(0.002,0.4001,0.002)
rows={}
for q in (Fr(2,3),Fr(1,2),Fr(2,9),Fr(1,3)):
    print("q=%s:"%q)
    for name,mu in (("e  ",mus[0]),("mu ",mus[1]),("tau",mus[2])):
        tr=track(q,mu,ks); w=np.array([t[0] for t in tr]); gap=np.array([t[1] for t in tr])
        mk=np.arccos(np.clip(np.cos(w)/np.cos(ks),-1,1)); rel=mk/(float(q)*mu)-1
        idx=[24,49,99,199]   # k=0.05,0.1,0.2,0.4
        # group velocity v=dw/dk, local rest rate: invariant check E - k v
        print("  %s mu=%.6f  rel(k=.05,.1,.2,.4) = %s  min branch gap/spacing %.2f"%(name,mu,np.array([rel[i] for i in idx]),gap.min()/(np.pi/q.denominator)))
        rows[(str(q),name)]=rel
# ratio of effective masses vs sigma ratios at k=0.2
print("\nmass ratios from m_k at k=0.2 vs k->0 (q=2/3,1/2,2/9):")
for q in (Fr(2,3),Fr(1,2),Fr(2,9)):
    r0=[]; rk=[]
    for mu in mus:
        tr=track(q,mu,ks); w=tr[99][0]; r0.append(float(q)*mu); rk.append(np.arccos(np.cos(w)/np.cos(ks[99])))
    r0=np.array(r0);rk=np.array(rk)
    print(" q=%s: mu/e %.3f -> %.3f   tau/mu %.4f -> %.4f   (k=0 values 206.77, 16.818)"%(q,r0[1]/r0[0],rk[1]/rk[0],r0[2]/r0[1],rk[2]/rk[1]))
# scaling of the artefact with the coin angle: rel at k=0.2, q=1/2 vs mu
print("\nartefact scaling, q=1/2, k=0.2: rel vs mu")
for mu in (0.01,0.02,0.04,0.08,0.16,0.32):
    tr=track(Fr(1,2),mu,ks); w=tr[99][0]; mk=np.arccos(np.cos(w)/np.cos(ks[99])); print("  mu=%.2f rel=%.3e rel/mu=%.3f"%(mu,mk/(0.5*mu)-1,(mk/(0.5*mu)-1)/mu))
