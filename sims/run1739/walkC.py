import numpy as np
from fractions import Fraction as Fr
sx=np.array([[0,1],[1,0]],complex)
def coin(m): return np.cos(m)*np.eye(2)-1j*np.sin(m)*sx
def word(q,r):  # Sturmian/Christoffel word of period r, q=p/r
    return [int((n+1)*q.numerator//q.denominator - n*q.numerator//q.denominator) if False else (( (n+1)*q.numerator)//q.denominator - (n*q.numerator)//q.denominator) for n in range(r)]
def floquet(q,m,k):
    r=q.denominator; wd=word(q,r)
    S=np.diag([np.exp(-1j*k),np.exp(1j*k)]); C=coin(m); M=np.eye(2,dtype=complex)
    for e in wd: M=S@(C if e else np.eye(2))@M
    th=np.arccos(np.clip(np.real(np.trace(M))/2,-1,1)); return th/r, sum(wd)
print("C(ii): coin e^{-i m sx} applied only at dealt (exact periodic Sturmian) events of frequency q; dispersion at k in [0.02,0.4]")
print(" method: Floquet product over one period r (SU(2), eigenphase Theta), w = (+-Theta+2 pi j)/r, branch nearest the amplitude-coin law cos w = cos(q m) cos k;")
print(" dw = w_dealt - w_amp. Flag AMBIG if |dw| > 0.25 x branch spacing 2pi/r.")
def wdealt(q,m,k):
    r=q.denominator; wd=word(q,r); S=np.diag([np.exp(-1j*k),np.exp(1j*k)]); C=coin(m); M=np.eye(2,dtype=complex)
    for e in wd: M=S@(C if e else np.eye(2))@M
    Th=np.arccos(np.clip(np.real(np.trace(M))/2,-1,1)); wa=np.arccos(np.cos(float(q)*m)*np.cos(k))
    cands=[(sg*Th+2*np.pi*j)/r for sg in (1,-1) for j in range(-r,r+1)]
    w=min(cands,key=lambda c:abs(c-wa)); return w,wa,2*np.pi/r
def report(q,m,ks=np.linspace(0.02,0.4,20)):
    dws=[];mks=[];amb=False
    for k in ks:
        w,wa,sp=wdealt(q,m,k); dws.append(w-wa); mks.append(np.arccos(np.clip(np.cos(w)/np.cos(k),-1,1)))
        if abs(w-wa)>0.25*sp: amb=True
    return np.array(dws),np.array(mks),amb
for alpha in (Fr(1,3),Fr(1,4),Fr(1,5),Fr(2,5),Fr(1,2)):
    for m in (0.05,0.3,1.0):
        a=alpha; o=1-a
        for name,q in (("alpha*omega",a*o),("2*alpha*omega",2*a*o),("4*alpha*omega",4*a*o)):
            if q>=1: continue
            dws,mks,amb=report(q,m)
            print("alpha=%s m=%.2f %-14s q=%.5f m_eff(0)/m=%.5f | m_k/m over k: min %.5f max %.5f | max|dw|=%.2e (dw/m^2=%.3f) %s"%(alpha,m,name,float(q),float(q),mks.min()/m,mks.max()/m,np.abs(dws).max(),np.abs(dws).max()/m**2,"AMBIG" if amb else ""))
print("  root candidate for comparison: 2 sqrt(alpha omega) m/m =",{str(a):round(2*float(np.sqrt(float(a*(1-a)))),5) for a in (Fr(1,3),Fr(1,4),Fr(1,5),Fr(2,5),Fr(1,2))})

print("\nC(i): phase = theta0 x events counted; hops on events; exact Sturmian (irrational q, any offset) vs random")
rng=np.random.default_rng(1)
q=2/9; n=20000; theta0=1.0
worst=0
for rho in rng.random(2000):
    cnt=np.floor((np.arange(1,n+1))*q+rho)-np.floor((np.arange(0,n))*q+rho)
    c=np.cumsum(cnt); worst=max(worst,np.max(np.abs(c-q*np.arange(1,n+1))))
print(" Sturmian q=2/9 (rational, offsets random): max |count - n q| over 2000 offsets x 20000 ticks = %.4f (bound <1)"%worst)
q=(np.sqrt(5)-1)/2*2/9*2  # irrational, ~0.2748 (2/9 *golden-ish) 
w2=0
for rho in rng.random(200):
    cnt=np.floor((np.arange(1,n+1))*q+rho)-np.floor((np.arange(0,n))*q+rho); c=np.cumsum(cnt); w2=max(w2,np.max(np.abs(c-q*np.arange(1,n+1))))
print(" irrational q=%.5f: max |count - n q| = %.4f"%(q,w2))
q=2/9; ens=rng.random((4000,n//10))<q; c=np.cumsum(ens,axis=1); 
print(" random Bernoulli q=2/9: variance of count at n=2000 ticks = %.1f (n q (1-q) = %.1f); spread %.1f rad; passes 1 rad at n ~ %.1f"%(c[:,1999].var(),2000*q*(1-q),np.sqrt(c[:,1999].var()),1/(q*(1-q))))
# unitary evolution of walker on ring with events: shift by one on events, phase theta0
Ns=64; theta0=1.0
def step_op(event,Ns=Ns):
    U=np.zeros((2*Ns,2*Ns),complex)
    # two components: L,R; at events coin(m) then shift; without events shift only
    return None
def U_tick(event,m,Ns=Ns):
    C=np.kron(np.eye(Ns),coin(m) if event else np.eye(2))
    S=np.zeros((2*Ns,2*Ns),complex)
    for x in range(Ns):
        S[2*((x+1)%Ns)+0,2*x+0]=1   # R-hand? comp0 moves +1
        S[2*((x-1)%Ns)+1,2*x+1]=1   # comp1 moves -1
    return S@C
rng=np.random.default_rng(2); psi=rng.normal(size=2*Ns)+1j*rng.normal(size=2*Ns); psi/=np.linalg.norm(psi)
q=Fr(2,9); wd=word(q,9); err=0
Uev=U_tick(True,0.3); Une=U_tick(False,0.3)
print(" unitarity error of one event tick / one plain tick:",np.abs(Uev.conj().T@Uev-np.eye(2*Ns)).max(),np.abs(Une.conj().T@Une-np.eye(2*Ns)).max())
for t in range(900):
    psi=(Uev if wd[t%9] else Une)@psi
print(" norm after 900 dealt ticks: %.15f"%np.linalg.norm(psi))
# single-component walker: moves one place and gets phase theta0 on every event: phase/position locked
print(" single-component walker (hop and phase at the same events): phase = theta0 x position, i.e. a gauge phase = a momentum k = theta0 per place; no independent mass or clock content.")
# random dealing quasi-energy dispersion: spread of Lyapunov-like phase for coin at random events, k=0
print("\nC random coin at k=0 (angle m=0.3, q=2/9): phase after n ticks = m x count: spread as above; ensemble over 4000 runs of exp(-i m count) coherence |<e^{-i m c}>| at n=200,2000:")
for nn in (200,2000):
    print("  n=%d: |<exp(-i m c)>| = %.3e"%(nn,abs(np.exp(-1j*0.3*c[:,nn-1]).mean())))
