import sys; sys.path.insert(0,'<local-path>')
from lib62 import *
import json
R_={}
rng=np.random.default_rng(62)
ks=[rng.uniform(-6,6,3) for _ in range(40)]
# (1) identities
e1=max(abs(np.cos(closed_VL(k)[2])-0.5*(np.cos(alpha_pm(k)[0])+np.cos(alpha_pm(k)[1]))) for k in ks)
R_['cos w_s = (cos a_+ + cos a_-)/2 : max dev']=float(e1)
e2=max(cmpset(phases(AL(k)),[alpha_pm(k)[0]]*2+[-alpha_pm(k)[0]]*2) for k in ks)
e3=max(cmpset(phases(AL(-k).conj().T),[alpha_pm(k)[1]]*2+[-alpha_pm(k)[1]]*2) for k in ks)
R_['forward block A(k) spectrum = +-alpha_- (ccc-sss) twice: dev']=float(e2)
R_['backward block A(-k)^dag spectrum = +-alpha_+ (ccc+sss): dev']=float(e3)
# the 2x2 form: A(k) = 1 (x) W(k)?  check A is left multiplication by quaternion: commutes with all R_a
e4=max(np.abs(AL(k)@R[a]-R[a]@AL(k)).max() for k in ks[:5] for a in range(3))
R_['A(k) commutes with right multiplications R_a (so A = 1_2 (x) 2x2 SU(2)): dev']=float(e4)
# (2) relation search: is any band of V_L a function of the published bands under a change of variables?
def pub_bands(k):
    ap,am=alpha_pm(k); return {'a-':ap,'a+':am}
def our(k):
    ws=np.arccos(np.prod(np.cos(k/2))); th=0.5*np.arccos(np.prod(np.cos(k))); return {'ws':ws,'th':th}
kmaps={'k':lambda k:k,'2k':lambda k:2*k,'k/2':lambda k:k/2,'k+pi(1,1,1)':lambda k:k+np.pi,'k+pi(1,1,0)':lambda k:k+np.pi*np.array([1,1,0]),'k+2pi(1,0,0)':lambda k:k+2*np.pi*np.array([1,0,0]),'-k':lambda k:-k,'k/sqrt3 (units)':lambda k:k/np.sqrt(3)*2,'k*sqrt3/2':lambda k:k*np.sqrt(3)/2}
fmaps={'w':lambda w:w,'2w':lambda w:2*w,'w/2':lambda w:w/2,'pi-w':lambda w:np.pi-w,'pi-2w':lambda w:np.pi-2*w,'pi/2-w':lambda w:np.pi/2-w}
found=[]
for ob in ('ws','th'):
    for kn,km in kmaps.items():
        for fn,fm in fmaps.items():
            for pb in ('a-','a+'):
                dev=max(abs(np.cos(our(k)[ob])-np.cos(fm(pub_bands(km(k))[pb]))) for k in ks)
                if dev<1e-9: found.append((ob,kn,fn,pb,dev))
R_['band equalities ours = f(published(g(k))) found (single bands)']=found
# sums / differences / products of the two published angles
combo={'a++a-':lambda ap,am:ap+am,'|a+-a-|':lambda ap,am:abs(ap-am),'(a++a-)/2':lambda ap,am:(ap+am)/2,'|a+-a-|/2':lambda ap,am:abs(ap-am)/2}
fnd2=[]
for ob in ('ws','th'):
    for cn,cf in combo.items():
        for kn in ('k','2k','k/2'):
            dev=max(abs(np.cos(our(k)[ob])-np.cos(cf(*pub_bands(kmaps[kn](k)).values()))) for k in ks)
            fnd2.append((ob,cn,kn,float(dev)))
R_['combos ours vs combos of published (best devs)']=sorted(fnd2,key=lambda t:t[3])[:4]
# the average: ours cos w_s is the average of two published cosines at the same k (exact). cos 2th vs published
x=[(np.cos(2*our(k)['th']),np.cos(alpha_pm(k)[0]),np.cos(alpha_pm(k)[1])) for k in ks[:6]]
R_['sample cos2th, cos a-, cos a+']=[[float(t) for t in r] for r in x]
# on lines
def on_line(d):
    out=[]
    for t in (0.3,0.9,1.7):
        k=t*np.array(d,float); o=our(k); p=pub_bands(k); out.append([float(o['ws']),float(o['th']),float(p['a-']),float(p['a+'])])
    return out
R_['axis (t,0,0): ws,th,a-,a+']=on_line((1,0,0)); R_['diag (t,t,t): ws,th,a-,a+']=on_line((1,1,1)); R_['(t,t,0): ws,th,a-,a+']=on_line((1,1,0))
# (3) handed variants (run 1653/1654): backward block = A(k) not reversed; the probe; compare spectra
def vb(k): return Vplain_back(k)
ph_back=[phases(vb(k)) for k in ks[:6]]
cands={'ccc-sss':lambda k:alpha_pm(k)[0],'ccc+sss':lambda k:alpha_pm(k)[1]}
def has(phs,w): return min(circ(p,w) for p in phs)
R_['V with backward block A(k) (not reversed): contains +-alpha_- ?']=[float(max(has(ph,alpha_pm(k)[0]),has(ph,-alpha_pm(k)[0]))) for ph,k in zip(ph_back,ks[:6])]
R_['V with backward block A(k) (not reversed): contains +-alpha_+ ?']=[float(max(has(ph,alpha_pm(k)[1]),has(ph,-alpha_pm(k)[1]))) for ph,k in zip(ph_back,ks[:6])]
R_['V_back phases at a random k']=[float(x) for x in ph_back[0]]
R_['published a-,a+ at that k']=[float(alpha_pm(ks[0])[0]),float(alpha_pm(ks[0])[1])]
# a tick built only from published blocks: Rev diag(A,A)  (without S8) etc.: spectra
def tickA_only(k): return blk(AL(k),AL(k))
R_['block diag(A,A): +-alpha_- twice x2: dev']=float(max(cmpset(phases(tickA_only(k)),[alpha_pm(k)[0]]*4+[-alpha_pm(k)[0]]*4) for k in ks[:6]))
# T2 reversal law: S8 U(-k) S8 = U(k)^-1 for V_L, V_back, V_R, net
def t2dev(Vf,k): return np.abs(S8@Vf(-k)@S8-np.linalg.inv(Vf(k))).max()
R_['reversal law T2 deviation (S8 U(-k) S8 vs U(k)^-1), V_L, V_R, V_back(A,A), net']=[float(max(t2dev(f,k) for k in ks[:6])) for f in (VL,VR,Vplain_back,Vnet)]
# T1-type: S8 U(k) S8 = U(k)^-1
def t1dev(Vf,k): return np.abs(S8@Vf(k)@S8-np.linalg.inv(Vf(k))).max()
R_['T1 deviation (momentum kept)']=[float(max(t1dev(f,k) for k in ks[:6])) for f in (VL,VR,Vplain_back,Vnet)]
# even in k?
def evendev(Vf,k): return cmpset(phases(Vf(k)),phases(Vf(-k)))
R_['spectrum even in k (dev) V_L, V_back']=[float(max(evendev(f,k) for k in ks[:10])) for f in (VL,Vplain_back)]
# V_back spectrum vs closed forms of V_L
R_['V_back spectrum equal to V_L spectrum? dev']=float(max(cmpset(phases(Vplain_back(k)),closed_VL(k)) for k in ks[:10]))
# (4) series: speeds
from scipy.optimize import curve_fit
def band_phase_ws(k): return np.arccos(np.prod(np.cos(k/2)))
def band_phase_th(k): return 0.5*np.arccos(np.prod(np.cos(k)))
def S4(n): return n[0]**2*n[1]**2+n[0]**2*n[2]**2+n[1]**2*n[2]**2
def radial_speed(f,n,kk,h=1e-5):
    return (f((kk+h)*n)-f((kk-h)*n))/(2*h)
out={}
for nm,f,c1 in (('w_s',band_phase_ws,0.125),('theta',band_phase_th,0.25)):
    rows=[]
    for n in ([1,0,0],[1,1,0],[1,1,1],[1,2,3],[0.3,0.5,0.8]):
        n=np.array(n,float); n/=np.linalg.norm(n)
        kk=np.array([0.02,0.04,0.08]); v=np.array([radial_speed(f,n,q) for q in kk])
        # v = 1/2 (1 - g k^2 S) ; fit g from smallest k
        g=(0.5-v[0])*2/(kk[0]**2*S4(n)) if S4(n)>0 else 0.0
        g2=(0.5-v[1])*2/(kk[1]**2*S4(n)) if S4(n)>0 else 0.0
        rows.append((list(map(float,n)),float(S4(n)),float(v[0]*2),float(g),float(g2)))
    out[nm]=rows
R_['radial speed over c=1/2: (n, S(n), v/c at k=.02, coefficient g with v/c = 1 - g S k^2 (k=.02), (k=.04))']=out
# odd term test: omega(k)-omega(-k) for the bands
R_['odd part of bands: max |w_s(k)-w_s(-k)|, |th(k)-th(-k)|']=[float(max(abs(band_phase_ws(k)-band_phase_ws(-k)) for k in ks)),float(max(abs(band_phase_th(k)-band_phase_th(-k)) for k in ks))]
# published odd term: alpha_pm(k) vs alpha_pm(-k): the odd part; small-k: (alpha_+ - alpha_-)/2 ~ sss/ sin
d=[]
for n in ([1,1,1],[1,1,0],[1,2,3]):
    n=np.array(n,float); n/=np.linalg.norm(n)
    for kk in (0.02,0.04):
        ap,am=alpha_pm(kk*n); d.append((list(map(float,n)),kk,float(ap),float(am),float((am-ap)/2/ (kk**3*n[0]*n[1]*n[2]/ (4*np.sqrt(1)) if True else 1))))
R_['published odd term (a+ - a-)/2 divided by k^3 nx ny nz/4 (expect ~ 1... see notes)']=d
json.dump(R_,open('<local-path>','w'),indent=1,default=float)
for k_,v_ in R_.items(): print(k_,':',v_)
