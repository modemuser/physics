import numpy as np, json
from scipy.optimize import brentq
R={}
ME,MMU,MTAU=0.51099895,105.6583755,1776.86   # MeV, remembered (guide)
GM=206.7682830; GT=16.8170   # mu/e, tau/mu (remembered)
def lam(d,r=1/np.sqrt(2)): return 1+2*r*np.cos(d+2*np.pi*np.arange(3)/3)
def masses(d,r=1/np.sqrt(2)): return np.sort(lam(d,r)**2)
def ratios(d):
    m=masses(d); return m[1]/m[0], m[2]/m[1]
def Q(m): m=np.asarray(m); return m.sum()/np.sqrt(m).sum()**2
# find delta with mu/e = GM, near 2/9
f=lambda d: ratios(d)[0]-GM
dfit=brentq(f,0.20,0.26,xtol=1e-15)
R['delta from mu/e = 206.768283 (guide)']=dfit
R['2/9']=2/9; R['dfit - 2/9']=dfit-2/9
R['tau/mu at dfit, at 2/9']=[ratios(dfit)[1],ratios(2/9)[1]]
R['mu/e at 2/9, rel diff to guide']=[ratios(2/9)[0],ratios(2/9)[0]/GM-1]
R['tau/mu remembered 16.8170(11): rel diff of dfit prediction']=ratios(dfit)[1]/GT-1
# sensitivity: d(mu/e)/d delta
h=1e-7; sens=(ratios(dfit+h)[0]-ratios(dfit-h)[0])/(2*h)
R['d(mu/e)/d delta']=sens
R['d delta for mu/e uncertainty 4.6e-6 (206.7682830(46))']=4.6e-6/sens
R['d delta for tau/mu uncertainty 0.0011']=0.0011/((ratios(dfit+h)[1]-ratios(dfit-h)[1])/(2*h))
# massless electron point
R['delta where lambda_1=0 (massless lightest)']=[brentq(lambda d: lam(d)[1],0.2,0.3),np.pi/12]
# candidates for delta
cands={}
def add(name,d): cands[name]=d
add('2/9 (guide, put as angle)',2/9)
for nm,rt in [('2/9',2/9),('1/4',1/4),('1/5',1/5),('1/3',1/3),('2/3',2/3),('12/60=1/5',12/60),('192/288=2/3',192/288),('8/520',8/520),('(sqrt2-1)/(sqrt2+1)',(np.sqrt(2)-1)/(np.sqrt(2)+1)),('sqrt2-1',np.sqrt(2)-1),('1/sqrt3',1/np.sqrt(3)),('1/3 (tan)',1/3),('1/sqrt(19.6)',1/np.sqrt(19.6)),('1',1.0),('sqrt3/9',np.sqrt(3)/9),('1/sqrt2',1/np.sqrt(2)),('2/9 as sin',2/9),('1/(2 sqrt3)',1/(2*np.sqrt(3))),('3/16',3/16),('1/4.427=tan(2/9)',np.tan(2/9))]:
    add('atan(%s)'%nm,np.arctan(rt)); add('atan(1/(%s))'%nm,np.arctan(1/rt))
add('asin(2/9)',np.arcsin(2/9)); add('2/27 (2/9 per tick over three thirds)',2/27); add('pi/12',np.pi/12); add('pi/9 (rotor sixth of a turn per tick = flux pi/3)',np.pi/9); add('pi/18',np.pi/18); add('pi/6',np.pi/6); add('pi/4',np.pi/4); add('pi/3',np.pi/3); add('1/4',0.25);add('3/16',3/16);add('8/81',8/81)
tab=[]
for k,d in cands.items():
    r=ratios(d); lm=lam(d)
    tab.append([k,float(d),float(r[0]),float(r[1]),float(r[0]/GM-1),float(Q(masses(d)))])
tab.sort(key=lambda x:abs(x[4]))
R['candidate table [name, delta, mu/e, tau/mu, mu/e rel dev from guide, Q]']=tab
# rational multiples of pi: p/q * pi with q<=60, delta in (0,pi/3): fraction within 1 percent of mu/e guide and within 20 percent
hits=[];tot=0
for q in range(1,61):
    for p in range(0,q+1):
        d=np.pi*p/q
        if not (0<d<=np.pi/3): continue
        tot+=1
        r=ratios(d)[0]
        if abs(r/GM-1)<0.05: hits.append([p,q,float(d),float(r)])
R['rational multiples p/q pi, q<=60 in (0,pi/3]: count, those within 5 percent of mu/e']=[tot,hits]
# scan, how dense are 5 percent windows: window width in delta around dfit
w5=brentq(lambda d: ratios(d)[0]/GM-1.05,0.2,0.26)-brentq(lambda d: ratios(d)[0]/GM-0.95,0.2,0.26)
R['delta window for mu/e within 5 percent (width)']=w5
# the same for 1 percent
R['delta window within 1 percent']=brentq(lambda d: ratios(d)[0]/GM-1.01,0.2,0.26)-brentq(lambda d: ratios(d)[0]/GM-0.99,0.2,0.26)
# two-coupling picture: event axis (cos d, sin d, 1)/sqrt2: s=cos d/sqrt2 symmetric hop, a=sin d/sqrt2 skew hop (E8's bracket), identity coefficient 1
R['s,a at dfit']=[np.cos(dfit)/np.sqrt(2),np.sin(dfit)/np.sqrt(2),np.tan(dfit)]
# modulus conflict: E8 skew of unit strength c added to s=1/sqrt2 symmetric: |b|^2=1/2+c^2 -> Q
for c in (0.1,0.2,0.5,1/np.sqrt(2),1.0):
    b2=0.5+c*c; d=np.arctan2(c,1/np.sqrt(2)); m=masses(d,np.sqrt(b2))
    R['E8 skew strength c=%.3f added to symmetric 1/sqrt2: delta, |b|^2, Q, ratios'%c]=[float(d),float(b2),float(Q(m)),float(m[1]/m[0]),float(m[2]/m[1])]
# E8 alone: pure skew, delta=pi/2: eigenvalues
R['delta=pi/2: lambda, masses (Q, one zero?)']=[lam(np.pi/2).tolist(),masses(np.pi/2).tolist(),float(Q(masses(np.pi/2)))]
R['flux 3*(pi/2) mod 2pi']=float(np.angle(np.exp(1j*3*np.pi/2)))
R['delta=pi/4 (equal strengths): lambda, ratios']=[lam(np.pi/4).tolist(),ratios(np.pi/4)]
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items():
    if k_.startswith('candidate'):
        print(k_)
        for x in v: print('  %-52s d=%.6f mu/e=%10.3f tau/mu=%8.3f dev=%+.3g Q=%.4f'%tuple(x))
    else: print(k_,':',json.dumps(v,default=str)[:400])
