# D1: source model. S_ab(t,x) = sum_bodies m u_a u_b delta(x - x_i(t))  (PUT IN: the body's pair amplitude u_a u_b sources the composite h_ab through the wave operator)
# radiated TT amplitude at harmonic m: h_TT(m, n) ~ Lambda(n) S(m, k = m*Omega*n/c); power per solid angle ~ (m Omega)^2 |Lambda S|^2
import os,json
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
c=1.0
def Lam(n):
    P=np.eye(3)-np.outer(n,n)
    def f(S): return P@S@P-0.5*P*np.trace(P@S)
    return f
def sphere(nth=40,nph=40):
    x,w=np.polynomial.legendre.leggauss(nth); ph=np.arange(nph)*2*np.pi/nph
    for ct,wt in zip(x,w):
        for p in ph:
            st=np.sqrt(1-ct*ct); yield np.array([st*np.cos(p),st*np.sin(p),ct]),wt*2*np.pi/nph
def Smk(bodies,Om,m,n,Nt=256):
    """Fourier coefficient at m*Om of sum m_i u_a u_b exp(-i k.x_i(t)),  k=(m Om/c) n; bodies: list of (mass, posfun, velfun)"""
    ts=np.arange(Nt)*2*np.pi/Om/Nt; k=m*Om/c*n; S=np.zeros((3,3),complex)
    for t in ts:
        for (ms,pf,vf) in bodies:
            u=vf(t); S+=ms*np.outer(u,u)*np.exp(-1j*(k@pf(t)))*np.exp(1j*m*Om*t)
    return S/Nt
def orbit(R,Om,phase=0.0,sign=1):
    pf=lambda t: sign*R*np.array([np.cos(Om*t+phase),np.sin(Om*t+phase),0.0])
    vf=lambda t: sign*R*Om*np.array([-np.sin(Om*t+phase),np.cos(Om*t+phase),0.0])
    return pf,vf
def power(bodies,Om,m,**kw):
    tot=0; pat={}
    for n,wt in sphere(**kw):
        a=Lam(n)(Smk(bodies,Om,m,n)); tot+=wt*(np.abs(a)**2).sum()
    return (m*Om)**2*tot
Om=1.0; out={}
print('v/c: binary P_m (m=1..4) normalised to P_2, one-body-on-orbit P_m/P_2, binary P_2 / (quadrupole-limit value from (1/2) Qddot) ')
for v in (0.05,0.1,0.2,0.3):
    R=v*c/Om
    A=[(1.0,*orbit(R,Om,0,1)),(1.0,*orbit(R,Om,0,-1))]; Bb=[(1.0,*orbit(R,Om,0,1))]
    Pb=[power(A,Om,m,nth=24,nph=24) for m in (1,2,3,4)]; P1=[power(Bb,Om,m,nth=24,nph=24) for m in (1,2,3,4)]
    # GR-style reference: effective source (1/2) Qddot at m=2, Q_ab = sum m x_a x_b (two bodies): oscillating part, amplitude via the same TT machinery
    # Q_xx osc = m R^2 cos 2Wt (two bodies, 2 m R^2 cos^2), Q_xy osc = m R^2 sin 2Wt ; (1/2)Qddot -> -2 W^2 m R^2 [...]. build S_quad(m=2) = Fourier coeff at e^{i 2 W t}
    ts=np.arange(256)*2*np.pi/Om/256; Sq=np.zeros((3,3),complex)
    for t in ts:
        for sgn in (1,-1):
            x=orbit(R,Om,0,sgn)[0](t); Sq+= 0.5*(-(2*Om)**2)*np.outer(x,x)*np.exp(1j*2*Om*t)   # second derivative of the 2 Om component only
    Sq/=256
    # (the non-oscillating part has zero second derivative at 2 Om; the Fourier component at 2 Om of x x is what is differentiated)
    Pq=(2*Om)**2*sum(wt*(np.abs(Lam(n)(Sq))**2).sum() for n,wt in sphere(nth=24,nph=24))
    out['v%.2f'%v]=dict(binary=Pb,one=P1,quad=Pq)
    print('v=%.2f  binary: %s  one body: P1/P2=%.3e P3/P2=%.3e | P2(uu)/P2(1/2 Qddot)=%.5f'%(v,[ '%.2e'%(p/Pb[1]) for p in Pb],P1[0]/P1[1],P1[2]/P1[1],Pb[1]/Pq))
# angular pattern at m=2 (binary, v=0.05): dP/dOmega(theta) vs 1+6cos^2+cos^4
R=0.05; A=[(1.0,*orbit(R,1.0,0,1)),(1.0,*orbit(R,1.0,0,-1))]
d={}
for th_ in (0,30,45,60,90):
    n=np.array([np.sin(np.radians(th_)),0,np.cos(np.radians(th_))]); 
    d[th_]=np.mean([ (np.abs(Lam(np.array([np.sin(np.radians(th_))*np.cos(p),np.sin(np.radians(th_))*np.sin(p),np.cos(np.radians(th_))]))(Smk(A,1.0,2,np.array([np.sin(np.radians(th_))*np.cos(p),np.sin(np.radians(th_))*np.sin(p),np.cos(np.radians(th_))]))))**2).sum() for p in np.linspace(0,2*np.pi,8,endpoint=False)])
ref={t:(1+6*np.cos(np.radians(t))**2+np.cos(np.radians(t))**4) for t in d}
print('pattern ratio (ours/(1+6c^2+c^4)) normalised at 90 deg:',{t:round(d[t]/ref[t]/(d[90]/ref[90]),5) for t in d})
out['pattern']={t:float(d[t]/ref[t]/(d[90]/ref[90])) for t in d}
# uniform motion: the source's Fourier support is omega = k.v ; light cone omega = c|k|: gap
for v in (0.1,0.5,0.9): print('uniform motion v/c=%.1f: min over directions of (c|k| - k.v)/(c|k|) = %.2f > 0 : the source never reaches the cone; at rest u=0: S=0'%(v,1-v))
# linearity in the source: two bodies' contributions add
Bb1=[(1.0,*orbit(0.05,1.0,0,1))]; Bb2=[(1.0,*orbit(0.05,1.0,0,-1))]
n=np.array([0.6,0.0,0.8]); s12=Smk(Bb1+Bb2,1.0,2,n); s1=Smk(Bb1,1.0,2,n); s2=Smk(Bb2,1.0,2,n)
print('source-sourced h is linear in the sources: |S12-(S1+S2)| = %.1e'%np.abs(s12-s1-s2).max())
json.dump(out,open(HERE+'/D1.json','w'),indent=1)
