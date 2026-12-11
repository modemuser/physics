"""run2239 modem_static.py: what a body must do, at the link level of the scattering walk S8 = J/4 - 1
(linear real amounts, eight links, BCC net in doubled coordinates, cube side 2, light 1 doubled unit a tick),
for the field to be a static 1/r; and the same with the field read as the running sum of the place total,
phi(t) = sum_{t' <= t} u(t') (the angle as an accumulated count, BOT-126).
Modes: 'steady' (constant injection s at the body), 'hold' (the body holds its place total at U0: it injects
s(t) = U0 - u_pre(t) each tick).  Compared with the static visit count G of CRY-826 on the body's own net
(sites with x = y = z mod 2): G = (1/(pi rho))(1 - (5/16) K_4/rho^2 + O(rho^-4)), rho = r/2 cube sides,
G(0) = Gamma(1/4)^4/(4 pi^3).  Also the link amounts (symmetric and antisymmetric parts) at a place."""
import numpy as np, json
from math import gamma, pi
N=96; T=40
G0=gamma(0.25)**4/(4*pi**3)
sig=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
neg=[sig.index((-s[0],-s[1],-s[2])) for s in sig]
c0=(N//2,N//2,N//2)
idx=np.arange(N)-N//2
X,Y,Z=np.meshgrid(idx,idx,idx,indexing='ij')
R=np.sqrt(X**2+Y**2+Z**2)
onnet=((X-Y)%2==0)&((Y-Z)%2==0)
def Gasym(x,y,z):
    r=np.sqrt(x*x+y*y+z*z); rho=r/2; K4=(x**4+y**4+z**4)/r**4-0.6
    return (1/(pi*rho))*(1-(5/16)*K4/rho**2)
PTS=[(4,0,0),(6,0,0),(8,0,0),(12,0,0),(16,0,0),(20,0,0),(24,0,0),(4,4,4),(6,6,6),(8,8,8),(8,8,0),(12,12,0),(10,4,2),(14,6,2)]
def run(mode,sigma=1.0,U0=1.0):
    a=np.zeros((8,N,N,N))
    phi=np.zeros((N,N,N)); slog=[]; ubody=[]; linkp=[]
    for t in range(T):
        u=a.sum(0)
        s=np.zeros((N,N,N))
        if mode=='steady': s[c0]=sigma
        elif mode=='ramp': s[c0]=sigma*(1.0 if t>=12 else np.sin(0.5*np.pi*t/12)**2)
        else: s[c0]=U0-u[c0]
        slog.append(float(s[c0])); ubody.append(float(u[c0]+s[c0]))
        phi+=u
        if t%10==9:
            p=(c0[0]+8,c0[1],c0[2])
            av=a[:,p[0],p[1],p[2]]
            sym=0.5*(av+av[neg]); anti=0.5*(av-av[neg])
            linkp.append(dict(t=t,sym_max=float(np.abs(sym).max()),anti_max=float(np.abs(anti).max())))
        out=np.stack([u/4-a[neg[j]]+s/8 for j in range(8)])
        a=np.stack([np.roll(out[j],shift=sig[j],axis=(0,1,2)) for j in range(8)])
    u=a.sum(0)
    return u,phi,slog,ubody,linkp
res={}
for mode in ('steady','ramp','hold'):
    u,phi,slog,ubody,linkp=run(mode)
    print(f'== mode {mode}')
    print('  injection s(t) at the body, every 5 ticks:',[round(x,4) for x in slog[::5]])
    print('  body place total after injection, every 5:',[round(x,4) for x in ubody[::5]])
    print('  link amounts at (8,0,0): ',linkp)
    rows=[]
    # strength: steady -> sigma; hold -> mean injection over the last 10 ticks
    q=1.0 if mode in ('steady','ramp') else float(np.mean(slog[-10:]))
    for p in PTS:
        x,y,z=p; v_u=float(u[c0[0]+x,c0[1]+y,c0[2]+z]); v_phi=float(phi[c0[0]+x,c0[1]+y,c0[2]+z])
        g=Gasym(x,y,z)
        rows.append(dict(p=p,r=float(np.sqrt(x*x+y*y+z*z)),u=v_u,phi=v_phi,phi_over_halfqG=v_phi/(0.5*q*g)))
        print(f'  site {p}: r={rows[-1]["r"]:.2f}  u(T)={v_u:+.3e}  phi(T)={v_phi:+.5f}  phi/((q/2) G_asym)={rows[-1]["phi_over_halfqG"]:.4f}')
    Cb=sum(slog); print(f'  phi at the body: {float(phi[c0]):.4f}; (q/2) G0 - C/2 with C = total injected = {0.5*q*G0-0.5*Cb:.4f}')
    # on-net shell means of r*u and r*phi
    sh={}
    for rr in (6,10,14,18,22,26,30,34):
        sel=onnet&(np.abs(R-rr)<0.75)
        sh[rr]=(float((R[sel]*u[sel]).mean()),float((R[sel]*phi[sel]).mean()))
    print('  on-net shell means (r*u, r*phi), r doubled:',{k:(round(v[0],5),round(v[1],5)) for k,v in sh.items()}, ' target r*phi = q/pi =',round(q/pi,5))
    res[mode]=dict(s=slog,ubody=ubody,linkp=linkp,rows=rows,shell=sh,q=q,phi_body=float(phi[c0]))
json.dump(res,open('<local-path>','w'),indent=1)
