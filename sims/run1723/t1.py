# A: the family stack of runs 1698/1704 (lib23 = run 1704 partB top, unchanged) at nu = 2/9 (R1) and nu = 2/3 (R2)
import sys, json
sys.path.insert(0,'<local-path>')
from lib23 import *
guide={'mu/e':206.768,'tau/mu':16.817,'tau/e':3477.2}
out={}
# which gshifts per step on the orbit of copy 1, i.e. what the stack's flux sits on
print('gshift on the copy-1 orbit:',[gshift(e) for e in orb],'sum',sum(gshift(e) for e in orb))
def ratios(sv):
    return {'mu/e':sv[1]/sv[0],'tau/mu':sv[2]/sv[1],'tau/e':sv[2]/sv[0]}
def Q(sv):   # sqrt(m) = |lambda| = sqrt(sv)
    r=np.sqrt(sv); return float(sv.sum()/r.sum()**2)
for name,nu_ in (('R2 nu=2/3 (1704 as run)',2/3),('R1 nu=2/9',2/9),('R2-direct delta=2/9 = same as nu=2/3',2/3)):
    sv=fam_sv_K(-nu_); r=ratios(sv)
    # compare with abstract triangle M = 1+(P+P^-1)/sqrt2 with delta = nu/3 : lambda_j=1+sqrt2 cos(delta+2pi j/3)
    d=nu_/3; lam=np.sort(np.abs(1+np.sqrt(2)*np.cos(d+2*np.pi*np.arange(3)/3)))**2; lam=lam/lam[2]*sv[2]
    out[name]={'nu':nu_,'delta':d,'sv':sv.tolist(),'ratios':r,'dev_rel':{k:r[k]/guide[k]-1 for k in r},'Q(sv as mass)':Q(sv),'sv vs lambda^2 triangle max rel diff':float(np.max(np.abs(lam/sv-1)))}
    print(name,out[name])
# dispersion and isotropy, kappa=-nu (kind b), m=0.07 as run 1704
dirs={'s_1':np.array([1,1,1])/np.sqrt(3),'s_2':np.array([1,-1,-1])/np.sqrt(3),'x':np.array([1,0,0.]),'(1,-1,0)':np.array([1,-1,0])/np.sqrt(2),'z':np.array([0,0,1.])}
rng2=np.random.default_rng(1723)
RD=rng2.normal(size=(12,3)); RD/=np.linalg.norm(RD,axis=1)[:,None]
for nu_ in (2/3,2/9):
    B={}
    for dn,dv in dirs.items():
        row=[]
        for n in (0,1,2):
            f=lambda h: omega_of(dv*h,nu_,'b',n)
            h=0.01
            row.append((f(h)[0]-f(-h)[0])/(2*h)); 
        B[dn]=row
        print('nu',round(nu_,4),'d omega/dk',dn,np.round(row,5))
    C={}
    kk=0.1
    for n in (0,1,2):
        om0=omega_of(np.zeros(3),nu_,'b',n)
        dom=[omega_of(d*kk,nu_,'b',n)[0]-om0[0] for d in RD]
        C[n]={'omega0':om0[0],'sigma0':om0[1],'omega(k)-omega(0) mean,min,max':[float(np.mean(dom)),float(np.min(dom)),float(np.max(dom))]}
        print('nu',round(nu_,4),'branch',n,C[n])
    plain=[rest_band_track(d*kk,nu_)-nu_ for d in RD]
    pl=(max(plain)-min(plain))/abs(np.mean(plain)) if abs(np.mean(plain))>0 else None
    print('plain rest band spread',min(plain),max(plain),np.mean(plain),'rel',pl)
    # axis aniso of plain
    ax=[rest_band_track(np.array(v)*kk,nu_)-nu_ for v in ([1,0,0],list(np.array([1,1,1])/np.sqrt(3)),list(np.array([1,-1,0])/np.sqrt(2)))]
    # self consistency omega_rest vs nu
    sc=[]
    for n in (0,1,2):
        om,sg,_=omega_of(np.zeros(3),nu_,'b',n); sc.append({'sigma':sg,'omega_rest':om,'omega-nu':om-nu_})
    out[f'disp nu={nu_:.4f}']={'d_omega_dk':B,'C':C,'plain spread':[min(plain),max(plain),float(np.mean(plain))],'plain along x,111,110':ax,'selfcons':sc}
    print('plain ax',ax,'selfcons',sc)
json.dump(out,open('<local-path>','w'),indent=1,default=lambda o:o.tolist() if hasattr(o,'tolist') else str(o))
