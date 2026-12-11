import numpy as np, json
from lib import *
res={}
def accel_rest(F,m,law,y0=0.0,t=4.0,dt=0.01):
    # integrate H=N(y)*law(q), start y0,q=0; a(0)=lim 2dy/t^2 (Richardson in t)
    def rhs(y,q):
        if law=='walk': return F.N_y(y)*dwe_safe(q,m), -F.dNdy(y)*we(q,m)
        E=np.sqrt(m*m+q*q); return F.N_y(y)*q/E, -F.dNdy(y)*E
    def go(T):
        y=np.array([y0]);q=np.array([1e-300]); n=int(round(T/dt))
        for _ in range(n):
            k1=rhs(y,q);k2=rhs(y+.5*dt*k1[0],q+.5*dt*k1[1]);k3=rhs(y+.5*dt*k2[0],q+.5*dt*k2[1]);k4=rhs(y+dt*k3[0],q+dt*k3[1])
            y=y+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);q=q+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        return (y[0]-y0)*2/T**2
    a1=go(t);a2=go(2*t)
    return (4*a1-a2)/3 if False else a1+(a1-a2)/3   # error ~t^2: a(t)=a0+c t^2
rows=[]
for M,x0 in ((100,500),(400,500),(100,150)):
    F=Field(M,x0)
    for m in (0.05,0.1,0.3,0.6,1.0):
        aw=accel_rest(F,m,'walk'); aH=accel_rest(F,m,'H')
        # analytic a_H = -N N' (place coords)
        aHa=-float(F.N_y(0.0)*F.dNdy(0.0))
        r=aw/aH; pred=m/np.tan(m)
        rows.append(dict(M=M,x0=x0,m=m,a_walk=aw,a_H=aH,a_H_exact=aHa,ratio=r,m_cot_m=pred,diff=r-pred))
        print(f"M={M} x0={x0} U={M/x0:.3f} m={m}: a_H={aH:.6e} (exact {aHa:.6e}) a_walk/a_H={r:.7f}  m cot m={pred:.7f}  diff={r-pred:+.1e}",flush=True)
res['rest']=rows
# moving body: Hamilton acceleration at (y0=0,q): exact algebra  a = N N' (w'^2 - w w'')  vs H : N N'(q^2-m^2)/E^2 ; also with N'' term absent at order
from math import sqrt
def wp(q,m,h=1e-5):
    f=lambda q:np.arccos(np.cos(m)*np.cos(q))
    w=f(q); w1=(f(q+h)-f(q-h))/(2*h); w2=(f(q+h)-2*w+f(q-h))/h**2
    return w,w1,w2
mv=[]
for m,q in ((0.05,0.05),(0.1,0.1),(0.1,0.3),(0.3,0.3),(0.01,0.1),(0.2,0.05)):
    w,w1,w2=wp(q,m); gw=w1*w1-w*w2; E=np.hypot(m,q); gH=(q*q-m*m)/E**2
    # sympy leading correction e^2 m^2 (m^4-2 m^2 q^2 - q^4)/(3 E^4)
    corr=m*m*(m**4-2*m*m*q*q-q**4)/(3*E**4)
    mv.append(dict(m=m,q=q,walk=gw,H=gH,diff=gw-gH,pred_diff=corr))
    print(f"moving m={m} q={q}: g_walk={gw:.8f} g_H={gH:.8f} diff={gw-gH:+.3e} predicted(2nd order)={corr:+.3e}")
res['moving']=mv
# dealt MC
rng=np.random.default_rng(3)
for Nn,wv in ((0.7,0.3),(0.5,0.6),(0.9,0.2)):
    t=2000; ns=200000
    n=rng.binomial(t,Nn,ns)
    z=np.mean(np.exp(-1j*wv*n)); zt=(1-Nn+Nn*np.exp(-1j*wv))**t
    argpred=-Nn*wv+Nn*(1-Nn)*(1-2*Nn)*wv**3/6
    absp=np.sqrt(1+(Nn**2-Nn)*wv**2+(-Nn**2/12+Nn/12)*wv**4)
    print(f"dealt N={Nn} w={wv}: mean rate N w={Nn*wv:.6f}; arg per tick exact={np.angle(1-Nn+Nn*np.exp(-1j*wv)):.8f} series={argpred:.8f}; |z|={abs(1-Nn+Nn*np.exp(-1j*wv)):.8f} series={absp:.8f}; MC mean n/t={n.mean()/t:.5f}, std n={n.std():.2f} vs sqrt(N(1-N)t)={np.sqrt(Nn*(1-Nn)*t):.2f}; |E e^-iwn|={abs(z):.4e} vs |z|^t={abs(zt):.4e}")
json.dump(res,open('results_A3.json','w'),default=float)
