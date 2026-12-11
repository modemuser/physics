import numpy as np, json
rng=np.random.default_rng(17281)
c=299792.458
# galactic->equatorial J2000 matrix (Hipparcos)
A=np.array([[-0.0548755604162154,-0.8734370902348850,-0.4838350155487132],
            [ 0.4941094278755837,-0.4448296299600112, 0.7469822444972189],
            [-0.8676661490190047,-0.1980763734312015, 0.4559837761750669]])
def gal(l,b):
    l,b=np.radians(l),np.radians(b); return np.array([np.cos(b)*np.cos(l),np.cos(b)*np.sin(l),np.sin(b)])
eq=A.T@gal(264.02,48.25) # equatorial unit vector (A maps eq->gal)
eps=np.radians(23.4392911)
Rx=np.array([[1,0,0],[0,np.cos(eps),np.sin(eps)],[0,-np.sin(eps),np.cos(eps)]])
ec=Rx@eq
lam=np.degrees(np.arctan2(ec[1],ec[0]))%360; bet=np.degrees(np.arcsin(ec[2]))
print('apex ecliptic lon=%.2f lat=%.2f'%(lam,bet))
V=369.82; sV=0.11; u=29.78
L=np.linspace(0,2*np.pi,100001)[:-1]   # Earth heliocentric longitude, uniform in time (circular orbit)
vel=u*np.stack([-np.sin(L),np.cos(L),0*L],1)
vE=V*ec+vel
sp=np.linalg.norm(vE,axis=1)
b2=(sp/c)**2
print('Earth speed vs CMB: min %.2f max %.2f mean(speed) %.2f ; sqrt(<v^2>)=%.2f'%(sp.min(),sp.max(),sp.mean(),np.sqrt((sp**2).mean())))
print('beta^2 min %.4e max %.4e mean %.4e ; half-range/mean %.3f'%(b2.min(),b2.max(),b2.mean(),(b2.max()-b2.min())/2/b2.mean()))
cosb=np.cos(np.radians(bet)); print('analytic: V+-u cos b = %.2f, %.2f'%(V-u*cosb,V+u*cosb))
short=7.8806e-7; ssd=1.7e-9
vneed=c*np.sqrt(2*short); print('speed needed for beta^2/2=shortfall: %.2f km/s'%vneed)
# fraction of year with speed within 1 km/s of needed
print('Earth speed within +-0.5km/s of needed: fraction of year %.3f'%np.mean(abs(sp-vneed)<0.5), ' (speed crosses it twice a year)')
speeds={'Sun vs CMB 369.82':V,'Earth mean (sqrt<v2>)':np.sqrt((sp**2).mean()),'Earth min':sp.min(),'Earth max':sp.max(),'Local Group 620':620.,'Galaxy rotation 230':230.,'Earth orbital 29.78':29.78}
laws={'1-b2/2':lambda b:b*b/2,'1-sqrt(1-b2)':lambda b:1-np.sqrt(1-b*b),'1-1/gamma (=same)':lambda b:1-np.sqrt(1-b*b),'1-b2':lambda b:b*b,'1-b':lambda b:b,'1-sqrt((1-b)/(1+b))':lambda b:1-np.sqrt((1-b)/(1+b))}
# note: sqrt(1-b2) and 1/gamma are identical; keep one distinct law list and say so
laws.pop('1-1/gamma (=same)')
rows=[];hits=[]
print('\nspeed, law: predicted shortfall, ratio to measured, sigma (a-assumption, err 1.7e-9) ; sigma (free-a, err 3.8e-5)')
for sn,v in speeds.items():
    b=v/c
    for ln,fn in laws.items():
        p=fn(b); r=p/short
        s1=(p-short)/ssd; s2=(p-short)/3.8e-5
        rows.append((sn,ln,p,r,s1,s2))
        if abs(r-1)<0.05: hits.append((sn,ln,r))
        print('%-24s %-22s %.3e  ratio %.4g  %9.1f sig  %8.3f sig'%(sn,ln,p,r,s1,s2))
print('combos',len(rows),'hits within 5%%:',hits)
print('within 2 sigma under free-a error (|p-short|<2*3.8e-5):',sum(abs(r[2]-short)<2*3.8e-5 for r in rows),'of',len(rows))
print('within 2 sigma under exact-form error (1.7e-9):',sum(abs(r[2]-short)<2*1.7e-9 for r in rows))
# speed uncertainty on Sun prediction
b=V/c; print('Sun beta=%.4e beta2/2=%.4e +- %.1e (from 0.11 km/s) ; shortfall %.4e ; ratio %.4f ; diff %.2e'%(b,b*b/2,b*b*sV/V,short,b*b/2/short,b*b/2-short))
# Monte Carlo: random log-uniform target in [1e-9,1e-3]; same combos
pred=np.array([r[2] for r in rows])
for lo,hi in [(-9,-3),(-12,-2)]:
    t=10**rng.uniform(lo,hi,400000)
    hit=(np.abs(pred[None,:]/t[:,None]-1)<0.05).any(1)
    print('prior 1e%d..1e%d: P(some combo within 5%%)=%.3f'%(lo,hi,hit.mean()))
# restrict to the quadratic laws only (b2/2, b2), plausibly physical, 6 speeds
quad=[r[2] for r in rows if r[1] in('1-b2/2','1-b2')]
t=10**rng.uniform(-9,-3,400000); print('only b2/2 and b2 laws (%d combos): %.3f'%(len(quad),(np.abs(np.array(quad)[None,:]/t[:,None]-1)<0.05).any(1).mean()))
# Earth-over-the-year: predicted shortfall envelope
print('Earth beta2/2 over year: %.4e to %.4e ; fractional modulation of delta: +-%.3e of 2/9 => d delta = +-%.2e'%(b2.min()/2,b2.max()/2,(b2.max()-b2.min())/4,(b2.max()-b2.min())/4*2/9))
dd=(b2.max()-b2.min())/4*2/9
dlnR=56.144*dd; print('modulation of ln(mu/e): +-%.2e (peak to peak %.2e); precision of mu/e 2.2e-8 -> ratio %.0f'%(dlnR,2*dlnR,dlnR/2.2e-8))
# sidereal / rotation: v_rot 0.46 km/s
vr=0.46; print('Earth rotation 0.46 km/s: modulation of beta2/2 about %.1e relative amplitude 2*V*vr cos/ V^2 = %.2e -> ln(mu/e) %.1e'%(0,vr/V,56.144*(2/9)*(V*vr/c**2)))
# sensitivity of mu/e vs a: how much does a need to differ from sqrt2 to give measured mu/e at delta=2/9
from scipy.optimize import brentq
f=lambda d,a,j:(1+a*np.cos(d+2*np.pi*j/3))**2
R=206.7682830
g=lambda a: f(2/9,a,2)/f(2/9,a,1)-R   # mu j=2 ,e j=1 (order from masses.py: e j=1, mu j=2, tau j=0)
a=brentq(g,1.40,1.43); print('a giving measured mu/e at delta=2/9: %.8f (sqrt2 %.8f) rel diff %.2e'%(a,np.sqrt(2),a/np.sqrt(2)-1))
