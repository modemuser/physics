"""Two point bodies in the plane.
MODEM rule (the CRY-1274 reading): each body follows the geodesic of the OTHER body's
instantaneous static modem metric, H_a = N_b(x_a) sqrt(m_a^2 + p_a^2/psi_b^4), u_b = m_b/(2|x_a-x_b|).
EIH: the 1PN Einstein-Infeld-Hoffmann accelerations (harmonic gauge; Blanchet's form). Reference for GR.
Same coordinate positions and velocities at the start for both; same measurement."""
import numpy as np,sys,time
def nf(u):  return (1-u)/(1+u), 1+u
def modem_rhs(s,m):
    x=s[:4].reshape(2,2);p=s[4:].reshape(2,2);dx=np.zeros((2,2));dp=np.zeros((2,2))
    for a,b in ((0,1),(1,0)):
        d=x[a]-x[b];r=np.hypot(*d);u=m[b]/(2*r);gu=-m[b]/2*d/r**3
        N,psi=nf(u);P2=p[a]@p[a];S=np.sqrt(m[a]**2+P2/psi**4)
        dx[a]=N*p[a]/(psi**4*S)
        dN=-2*gu/(1+u)**2
        dp[a]=-(dN*S+N*(-2*P2/psi**5*gu)/S)
    return np.concatenate([dx.ravel(),dp.ravel()])
def modem_p_from_v(x,v,m):
    p=np.zeros((2,2))
    for a,b in ((0,1),(1,0)):
        r=np.hypot(*(x[a]-x[b]));N,psi=nf(m[b]/(2*r))
        w=np.linalg.norm(v[a])*psi**2/N
        p[a]=m[a]*psi**2*(v[a]/max(np.linalg.norm(v[a]),1e-300))*w/np.sqrt(1-w*w) if w>0 else 0
    return p
def eih_rhs(s,m):
    x=s[:4].reshape(2,2);v=s[4:].reshape(2,2);acc=np.zeros((2,2))
    for a,b in ((0,1),(1,0)):
        d=x[a]-x[b];r=np.hypot(*d);n=d/r;ma,mb=m[a],m[b];va,vb=v[a],v[b]
        acc[a]=-mb*n/r**2+( (5*ma*mb/r**3+4*mb*mb/r**3+mb/r**2*(1.5*(n@vb)**2-va@va+4*va@vb-2*vb@vb))*n
                             + mb/r**2*(4*(n@va)-3*(n@vb))*(va-vb) )
    return np.concatenate([v.ravel(),acc.ravel()])
def rk4(f,s,m,dt):
    k1=f(s,m);k2=f(s+dt/2*k1,m);k3=f(s+dt/2*k2,m);k4=f(s+dt*k3,m)
    return s+dt/6*(k1+2*k2+2*k3+k4)
def initial(m1,m2,a,e,vboost):
    M=m1+m2;ra=a*(1+e);vrel=np.sqrt(M*(1-e)/(a*(1+e)))
    x=np.array([[ -m2/M*ra,0],[ m1/M*ra,0]]);v=np.array([[0,-m2/M*vrel],[0,m1/M*vrel]])
    v=v+np.array([vboost,0]);return x,v
def run(model,m1,m2,a=100.,e=0.3,vboost=0.,norb=6,spo=20000,live=False):
    m=np.array([m1,m2]);M=m1+m2;x,v=initial(m1,m2,a,e,vboost)
    T=2*np.pi*np.sqrt(a**3/M);dt=T/spo
    if model=='modem': s=np.concatenate([x.ravel(),modem_p_from_v(x,v,m).ravel()]);f=modem_rhs
    else: s=np.concatenate([x.ravel(),v.ravel()]);f=eih_rhs
    rs=[];ang=[];cm=[];t0=time.time()
    for i in range(int(norb*spo)):
        s=rk4(f,s,m,dt);xx=s[:4].reshape(2,2);rel=xx[1]-xx[0]
        rs.append(np.hypot(*rel));ang.append(np.arctan2(rel[1],rel[0]));cm.append((m1*xx[0]+m2*xx[1])/M)
        if i==999 and live: print(f"   [timing] 1000 steps {time.time()-t0:.2f}s -> run est {(time.time()-t0)*norb*spo/1000:.0f}s",flush=True)
    rs=np.array(rs);ang=np.unwrap(np.array(ang));cm=np.array(cm)
    peri=[]
    for i in range(1,len(rs)-1):
        if rs[i]<rs[i-1] and rs[i]<=rs[i+1]:
            y0,y1,y2=rs[i-1],rs[i],rs[i+1];o=0.5*(y0-y2)/(y0-2*y1+y2)   # parabolic refine
            peri.append(ang[i]+o*(ang[i+1]-ang[i-1])/2)
    peri=np.array(peri);adv=np.diff(peri)-2*np.pi
    t=np.arange(len(cm))*dt;drift=np.polyfit(t,cm[:,0]-vboost*t,1)[0] if len(cm) else 0
    return adv,drift
if __name__=="__main__":
    M=1.;a=100.;e=0.3;gr=6*np.pi*M/(a*(1-e**2))
    print(f"GR 1PN periastron advance 6 pi M/(a(1-e^2)) = {gr:.5f} rad/orbit  (M/a={M/a})",flush=True)
    first=True
    for q,vb in [(1e-4,0.),(0.25,0.),(1.,0.),(1.,0.3),(0.25,0.3)]:
        m1=M/(1+q);m2=M-m1
        for model in ('eih','modem'):
            adv,drift=run(model,m1,m2,a,e,vb,live=first);first=False
            print(f"q={q:<6} vboost={vb:<4} {model:5}: adv/orbit = {np.mean(adv):.5f} (spread {np.ptp(adv):.1e})  ratio to GR {np.mean(adv)/gr:.4f}   CM x-drift {drift:+.2e}",flush=True)
