# A2: two co-moving light packets (V* triplet band qm, same helicity) on a 96^3 periodic box; product field h_ab = A_a B_b at each tick
import sys, json, time
from lib25 import *
import os
L=96; SIG=float(os.environ.get('SIG','18')); dk=2*np.pi/L
TS=[0,40,100,200,400]
def kgrid_support(m0,rad=4.0/SIG):
    r=int(np.ceil(rad/dk)); out=[]
    for i in range(-r,r+1):
        for j in range(-r,r+1):
            for l in range(-r,r+1):
                q=dk*np.array([i,j,l])
                if q@q<rad**2: out.append((np.array(m0)+[i,j,l]))
    return np.array(out)
def packet_modes(m0,name='qm'):
    ms=kgrid_support(m0); ks=dk*ms; q=ks-dk*np.array(m0)
    amp=np.exp(-(q**2).sum(1)*SIG**2/2)
    e0,_,_=pol(dk*np.array(m0,float),name)
    E=[];TH=[]
    for k in ks:
        e,p,_=pol(k,name)
        ph=np.vdot(e0,e); e=e*np.conj(ph)/abs(ph)
        E.append(e); TH.append(p+np.pi)   # tick phase with the (-1)^t stripped = theta
    return ms,ks,amp,np.array(E),np.array(TH)
def field(modes,t,sv):
    ms,ks,amp,E,TH=modes
    ph=np.exp(1j*(TH+ks@sv)*t)*amp
    F=[]
    for a in range(3):
        g=np.zeros((L,L,L),complex)
        idx=tuple((ms%L).T)
        g[idx]=ph*E[:,a]
        F.append(np.fft.ifftn(g)*L**3)
    return np.array(F)
X=np.fft.fftshift(np.arange(L)-L//2)   # coordinates in fft order: 0..L/2-1, -L/2..-1
X=np.where(np.arange(L)<L//2,np.arange(L),np.arange(L)-L)
XX,YY,ZZ=np.meshgrid(X,X,X,indexing='ij'); R=np.stack([XX,YY,ZZ],-1).astype(float)
def moments(rho,n):
    w=rho/rho.sum(); c=np.tensordot(w,R,axes=([0,1,2],[0,1,2]))
    d=R-c; par=d@n; perp2=(d**2).sum(-1)-par**2
    return c,float(np.sqrt((w*par**2).sum())),float(np.sqrt((w*perp2).sum()/2))
def run(name,m1,m2,tag):
    t0=time.time()
    n=np.array(m1,float)/np.linalg.norm(m1)
    A=packet_modes(m1); B=packet_modes(m2)
    # comoving frame velocity: minus grad theta at the mean centre
    kc=dk*(np.array(m1)+np.array(m2))/2
    g=np.array([(th(kc+1e-5*np.eye(3)[a])-th(kc-1e-5*np.eye(3)[a]))/2e-5 for a in range(3)])
    sv=-g   # packets move at -grad theta
    S2=np.kron(sn(n),np.eye(3))+np.kron(np.eye(3),sn(n))
    rows=[]
    for t in TS:
        Af=field(A,t,sv); Bf=field(B,t,sv)
        h=np.einsum('a...,b...->ab...',Af,Bf); hs=(h+h.transpose(1,0,2,3,4))/2
        rh=(abs(hs)**2).sum((0,1)); rA=(abs(Af)**2).sum(0); rB=(abs(Bf)**2).sum(0)
        ch,sh_par,sh_perp=moments(rh,n); cA,sA_par,sA_perp=moments(rA,n); cB,sB_par,sB_perp=moments(rB,n)
        # helicity, trace, longitudinal weights of h
        hv=hs.reshape(9,L,L,L); hel=np.einsum('i...,ij,j...->...',hv.conj(),S2,hv).real.sum()/ (abs(hv)**2).sum()
        tr=np.sqrt((abs(np.einsum('aa...->...',hs))**2).sum()/(abs(hs)**2).sum())
        lon=np.sqrt((abs(np.einsum('a,ab...->b...',n,hs))**2).sum()/(abs(hs)**2).sum())
        rows.append(dict(t=t,cen_h=(ch+sv*t).tolist(),cen_A=(cA+sv*t).tolist(),cen_B=(cB+sv*t).tolist(),
            w_h=[sh_par,sh_perp],w_A=[sA_par,sA_perp],w_B=[sB_par,sB_perp],hel=float(hel),trace=float(tr),longit=float(lon),
            peak_h=float(np.sqrt(rh.max()))))
    # speeds from centroids (physical positions), relative to c n_u with u=-n (motion direction)
    u=-n; c=0.5
    def vel(key,i0=0,i1=-1):
        a=np.array(rows[i0][key]); b=np.array(rows[i1][key]); return (b-a)/(rows[i1]['t']-rows[i0]['t'])
    def avgv(P):
        ms,ks,amp,E,TH=P; w=amp**2*(abs(E)**2).sum(1)
        g=np.array([[(th(k+1e-5*np.eye(3)[a])-th(k-1e-5*np.eye(3)[a]))/2e-5 for a in range(3)] for k in ks])
        return float((-(w[:,None]*g).sum(0)/w.sum())@u/c)
    res=dict(vavg_A=avgv(A),vavg_B=avgv(B),name=name,m1=m1,m2=m2,tag=tag,sv=sv.tolist(),rows=rows,
        v_h_over_c=float(vel('cen_h')@u/c),v_A_over_c=float(vel('cen_A')@u/c),v_B_over_c=float(vel('cen_B')@u/c),
        v_h_perp=float(np.linalg.norm(vel('cen_h')-(vel('cen_h')@u)*u)/c),
        vg_theta_A=float(-np.array([(th(dk*np.array(m1)+1e-5*np.eye(3)[a])-th(dk*np.array(m1)-1e-5*np.eye(3)[a]))/2e-5 for a in range(3)])@u/c),
        vg_theta_B=float(-np.array([(th(dk*np.array(m2)+1e-5*np.eye(3)[a])-th(dk*np.array(m2)-1e-5*np.eye(3)[a]))/2e-5 for a in range(3)])@u/c),
        secs=time.time()-t0)
    json.dump(res,open(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/A2_%s_s%g.json'%(name,SIG),'w'),indent=1)
    print(name,tag,'sigma',SIG,'averaged-law v_A %.6f v_B %.6f'%(res['vavg_A'],res['vavg_B']),'v_h/c=%.6f v_A/c=%.6f v_B/c=%.6f  (band: %.6f %.6f)  perp %.1e  [%.0fs]'%(res['v_h_over_c'],res['v_A_over_c'],res['v_B_over_c'],res['vg_theta_A'],res['vg_theta_B'],res['v_h_perp'],res['secs']))
    for r in rows: print('  t=%3d w_h par/perp=%.2f/%.2f  w_A=%.2f/%.2f w_B=%.2f/%.2f  hel=%.5f trace=%.1e long=%.1e peak=%.3g'%(r['t'],*r['w_h'],*r['w_A'],*r['w_B'],r['hel'],r['trace'],r['longit'],r['peak_h']))
    return res
if __name__=='__main__':
    which=sys.argv[1]
    cfg={'zhi':((0,0,8),(0,0,12)),'111hi':((4,4,4),(6,6,6)),'z':((0,0,3),(0,0,6)),'110':((2,2,0),(4,4,0)),'111':((2,2,2),(4,4,4)),'zeq':((0,0,4),(0,0,4)),'111eq':((3,3,3),(3,3,3))}
    m1,m2=cfg[which]; run(which,m1,m2,'k1=%s k2=%s'%(m1,m2))
