from common import *
import json
rng=np.random.default_rng(5)
# triplet bases
def tvec(a,sign):
    v=Q(U0,np.eye(4)[a+1]); return np.r_[v,sign*v]/np.sqrt(2)
Tsym=[tvec(a,1) for a in range(3)]; Tanti=[tvec(a,-1) for a in range(3)]
# complement of range(Pminus): w, wp, Tanti(3)
comp=[w0,wp]+Tanti
dirs=[]
for _ in range(40):
    d=rng.normal(size=3); dirs.append(d/np.linalg.norm(d))
dirs+= [np.array(v)/np.linalg.norm(v) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,1,1)]]
def analyse(P4,label):
    Vf=lambda k: tickM(np.asarray(k,float),P4)
    r={}
    r['rank']=int(round(np.trace(P4)))
    r['orth']=float(max(abs(Vf(k)@Vf(k).T-I8).max() for k in KS))
    # reversal law: V(-k)=S' V(k)^T S' ?
    Sp=Rv@(I8-2*P4)
    r['rev_law']=float(max(abs(Vf(-np.asarray(k))-Sp@Vf(k).T@Sp).max() for k in KS))
    r['S_involution']=float(abs(Sp@Sp-I8).max())
    C=commutant(Vf,KS); r['commutant_dim']=len(C)
    # complex structure in commutant? solve J=sum c_i B_i, J^2=-1 by least squares from random starts
    hasJ=False
    if len(C)>=2:
        from scipy.optimize import least_squares
        Bs=[c/np.linalg.norm(c) for c in C]
        best=1e9
        for t in range(30):
            c0=rng.normal(size=len(Bs))
            f=lambda c:(sum(ci*B for ci,B in zip(c,Bs))@sum(ci*B for ci,B in zip(c,Bs))+I8).ravel()
            s=least_squares(f,c0); best=min(best,np.linalg.norm(s.fun))
        r['min_J2+1_resid']=float(best); hasJ=best<1e-8
    r['has_commuting_J']=bool(hasJ)
    # small-k speeds
    K=1e-3; sp=[];fr=[]
    for d in dirs:
        ph=phases(Vf(K*d))
        # phase distance from 0/pi -> speeds
        a=np.abs(ph); a=np.minimum(a,np.pi-a)  # mod pi folded? keep sign: use distance to {0,pi}
        sp.append(np.sort(a)/K)
    sp=np.array(sp); r['speed_spread_max']=float((sp.max(0)-sp.min(0)).max())
    r['speeds_dir_z']=np.round(sp[-3],4).tolist()
    r['speeds_dir_111']=np.round(sp[-1],4).tolist()
    r['n_frozen_dir111']=int((sp[-1]<1e-3).sum())
    # decoupled? tick commutes with block projection diag(1,0)?
    Pf=np.diag([1]*4+[0]*4).astype(float)
    r['blockcoupling']=float(max(np.linalg.norm(Vf(k)[:4,4:]) for k in KS))
    # generic-k check of bands vs C+-S
    k=np.array([0.7,-0.4,1.1]); Cc,Ss=CS(k)
    ph=phases(Vf(k)); r['phases_genk']=np.round(ph,4).tolist()
    r['refs']=dict(acosCpS=round(float(np.arccos(Cc+Ss)),4),acosCmS=round(float(np.arccos(Cc-Ss)),4),acosC=round(float(np.arccos(Cc)),4),
                   theta=round(float(0.5*np.arccos(np.prod(np.cos(k)))),4))
    return r
out={}
Pm=Pminus
def add(label,x):
    x=x/np.linalg.norm(x); P4=Pm+np.outer(x,x); out[label]=analyse(P4,label)
add('x=w (coin line) -> all-sym, S\'=-1',w0)
add("x=w' (antisym scalar) -> coin plane u(x)R^2",wp)
add('x=antisym triplet e_x',Tanti[0])
add('x=antisym triplet (1,1,1)/sqrt3',sum(Tanti)/np.sqrt(3))
add("x=(w'+T_anti_x)/sqrt2",(wp+Tanti[0])/np.sqrt(2))
add("x=cos(.6)w+sin(.6)w'",np.cos(.6)*w0+np.sin(.6)*wp)
add("x=cos(pi/4)w+sin(pi/4)w' ",w0+wp)
xr=sum(rng.normal()*c for c in comp); add('x=random in 5-dim complement',xr)
# the rank-3 reference
out['rank3 V*']=analyse(Pm,'V*')
# rank 2 complex
Pc=Pproj([w0,np.kron(np.eye(2),Rn((1,0,0)))@w0]); P2=0.5*(I8-Rv@(2*Pc-I8)); out['rank2 V_x']=analyse(P2,'V2')
json.dump(out,open('tA2_results.json','w'),indent=1)
for k,v in out.items():
    print('==',k)
    for a,b in v.items(): print('  ',a,b)
