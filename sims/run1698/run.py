import sys, io, contextlib, json, itertools
import numpy as np
from scipy.linalg import expm
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import T1,T2
    import lib as L57
    from t1 import AR
    import lib70 as L70
    sys.path.insert(0,'<local-path>')
    import lib94 as L94
from lib import Astar,Arev,Rev,S8,blk,ph,fl
from tower import e8
np.set_printoptions(precision=5,suppress=True,linewidth=170)
OUT={}
rng=np.random.default_rng(1698)
def VLn(k,nu): k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@ph(nu)@S8
def VRn(k,nu): k=np.asarray(k,float); return Rev@blk(AR(k),AR(-k).conj().T)@ph(nu)@S8
inv=np.linalg.inv
s1=np.array(fl[0])/2.0
def kap(k,nu): return float(np.dot(k,s1)-nu)

# ---------- A. what the walk's own relations do to (k, nu)
A={}
# A0: scalar walk translation phase on link 1 (by construction in the code)
from lib import D
k=rng.uniform(-2,2,3); nu=0.37
Nn=np.eye(8)  # check: D(k) ph(nu) diagonal entry on forward link 1 = exp(i(k.s1 - nu))? D is exp(+i k.t/2), ph(nu) forward exp(-i nu)
d=np.diag(D(k)@ph(nu))
A['scalar walk forward-link-1 phase minus exp(i(k.s1-nu))']=abs(d[0]-np.exp(1j*kap(k,nu)))
A['scalar walk backward-link-1 phase minus exp(-i(k.s1-nu))']=abs(d[4]-np.exp(-1j*kap(k,nu)))
# A1: T1, T2, S8 relations with all sign choices of (k,nu) and power
def best(Lfun_pair, target_fun):
    res={}
    for sk in (1,-1):
        for sn in (1,-1):
            for pw in (1,-1):
                e=0
                for _ in range(6):
                    k=rng.uniform(-2.5,2.5,3); nu=rng.uniform(-1,1)
                    lhs=Lfun_pair(k,nu); tgt=target_fun(sk*k,sn*nu)
                    tgt=tgt if pw==1 else inv(tgt)
                    e=max(e,np.abs(lhs-tgt).max())
                res[f'k->{sk:+d}k, nu->{sn:+d}nu, power {pw:+d}']=float(e)
    return res
A['T1 V_L(k,nu) T1^-1  vs  V_R(k*,nu*)^p']=best(lambda k,nu:T1@VLn(k,nu)@T1.T, VRn)
A['T2 V_L(k,nu) T2^-1  vs  V_R(k*,nu*)^p']=best(lambda k,nu:T2@VLn(k,nu)@T2.T, VRn)
A['S8 V_L(k,nu) S8  vs  V_L(k*,nu*)^p']=best(lambda k,nu:S8@VLn(k,nu)@S8, VLn)
A['S8 V_R(k,nu) S8  vs  V_R(k*,nu*)^p']=best(lambda k,nu:S8@VRn(k,nu)@S8, VRn)
for key in A:
    if isinstance(A[key],dict):
        print(key); [print('   ',a,f'{b:.2e}') for a,b in A[key].items() if b<1e-8]
OUT['A']=A
# which of these are exact
OUT['A_exact']={key:[a for a,b in v.items() if b<1e-8] for key,v in A.items() if isinstance(v,dict)}

# ---------- B. the stack labels
R=e8.ROOTS; TH=e8.THETA
P=L94.word_perm_matrix([7,8]).dot(L94.word_perm_matrix([7,8]))
def step(e): return L94.mat_apply(P,e)
def gshift(e): return int(e8.pair(step(e),TH))     # frame gained on the step from e (run 1694)
Mplus=[e for e in R if L94.trip(e) in L94.COPY.values()]
assert len(Mplus)==64
order=sorted(Mplus,key=lambda r:(list(L94.COPY.values()).index(L94.trip(r)),r))
idx={e:i for i,e in enumerate(order)}
neg=lambda e:tuple(-x for x in e)
copy_of={e:[c for c,t in L94.COPY.items() if t==L94.trip(e)][0] for e in order}
N=64
def Fmat(kappa,pitch=+1):
    F=np.zeros((N,N),complex)
    for e in order:
        F[idx[step(e)],idx[e]]=np.exp(1j*kappa*pitch*gshift(e))
    return F
def Mmat(F): return np.eye(N)+(F+F.conj().T)/np.sqrt(2)
gs=sorted(set((copy_of[e],gshift(e)) for e in order))
print('per-step frame shift by copy of the start:',gs)
OUT['B_shift_by_start_copy']=[list(x) for x in gs]
# permutation Phi from a map rho on labels: left e -> right label -rho(e)
def Phi_of(rho):
    Ph=np.zeros((N,N))
    for e in order: Ph[idx[rho(e)],idx[e]]=1
    return Ph
cyc={}  # orbit data: reflections about each of the copies 1,2,3 (copy 4 fixed, copy of start)
def make_refl(c0):
    # reflection of the 3-cycle fixing copy c0: copy c0+j -> c0-j (copies 1,2,3 as cyclic order), copy 4 fixed, member fixed
    def rho(e):
        c=copy_of[e]
        if c==4: return e
        j=(c-c0)%3
        if j==0: return e
        # P^j-th image of the base element of the orbit in copy c0; reflection: P^{-j} base
        # find base b in copy c0 of the orbit: apply P until copy c0
        b=e
        while copy_of[b]!=c0: b=step(b)
        # e = P^j b ; want P^{-j} b
        out=b
        for _ in range((-j)%3): out=step(out)
        return out
    return rho
ident=lambda e:e
RHO={'identity (same copy)':ident}
for c0 in (1,2,3): RHO[f'reflection fixing copy {c0}']=make_refl(c0)
# is the cycle P realised as c->c+1 with copy order 1,2,3?
print('orbit copies', [copy_of[step(e)] for e in order[:6]],[copy_of[e] for e in order[:6]])
# E8 Weyl test: does a mirror preserve M+ and reverse the cycle?
weyl={}
def refl_apply(k,e): 
    return L94.mat_apply(L94.refl8(k),e)
for word in ([6],[7],[8],[7,8,7],[6,7,6],[6,8],[5],[4],[1],[2],[3]):
    ok=True; img=set()
    M=L94.word_perm_matrix(word)
    for e in order:
        f=L94.mat_apply(M,e)
        img.add(f)
    pres=(img==set(order))
    weyl[str(word)]={'preserves M+':bool(pres)}
    if pres:
        # does it reverse the cycle:  w P w^-1 = P^-1 on M+
        rev=all(L94.mat_apply(M,step(e))==L94.mat_apply(np.array(np.linalg.matrix_power(np.array(P,dtype=float),2),dtype=int) if False else P,L94.mat_apply(P,L94.mat_apply(M,e))) for e in order)  # placeholder, replaced below
        # w P e == P^-1 w e  <=>  P w P e == w e ; P^3=1 so P^-1 = P^2
        rev=all(L94.mat_apply(P,L94.mat_apply(M,step(e)))==L94.mat_apply(M,e) for e in order)
        weyl[str(word)]['conjugates P to P^-1']=bool(rev)
        weyl[str(word)]['copy map']=sorted(set((copy_of[e],copy_of[L94.mat_apply(M,e)]) for e in order))
print('Weyl mirrors/words on M+:',weyl); OUT['B_weyl']=weyl

# ---------- C. involution table, dressed free tick (family step in the tick)
def build_dressed(k,nu,sR,pitchR,Phi,Kmeet=None):
    ka=kap(k,nu)
    FL=Fmat(ka,+1); FR=Fmat(sR*ka,pitchR)
    VL_=VLn(k,nu); VR_=VRn(k,nu)
    Z=np.zeros((8*N,8*N))
    U0=np.block([[np.kron(VL_,FL),Z],[Z,np.kron(VR_,FR)]])
    W=np.kron(T1,Phi)
    X=np.block([[Z,W.conj().T],[W,Z]])
    return U0,X,FL,FR
def inv_violation(k,nu,sR,pitchR,Phi):
    U0,X,FL,FR=build_dressed(k,nu,sR,pitchR,Phi)
    return float(np.abs(X@U0@X-inv(U0)).max())
def phi_violation(k,nu,sR,pitchR,Phi):   # the copy-level condition Phi F_L Phi^dag = F_R^-1
    ka=kap(k,nu); FL=Fmat(ka,+1); FR=Fmat(sR*ka,pitchR)
    return float(np.abs(Phi@FL@Phi.T-FR.conj().T).max())
rows=[]
k0=np.array([0.31,-0.52,0.77]); nu0=2/3-0.0  # kappa = k.s1 - nu with flux of order 2/3: nu chosen so that kappa = 2/3 exactly at k0
nu0=float(np.dot(k0,s1)-2/3)
print('kappa at test point',kap(k0,nu0))
tab=[]
for rn,rho in RHO.items():
    Phi=Phi_of(rho)
    for sR in (+1,-1):
        for pitchR in (-1,+1):
            iv=inv_violation(k0,nu0,sR,pitchR,Phi); pv=phi_violation(k0,nu0,sR,pitchR,Phi)
            # dressing-level K and its singular values: M_R Phi M_L^dag  (the 3 family copies of one member; take all 64 and report distinct values)
            ka=kap(k0,nu0); FL=Fmat(ka,+1); FR=Fmat(sR*ka,pitchR)
            K=Mmat(FR)@Phi@Mmat(FL).conj().T
            sv=np.linalg.svd(K,compute_uv=False)
            vals=sorted(set(np.round(sv,6)))
            tab.append({'Phi':rn,'kappa_R':f'{sR:+d} kappa','pitch_R':pitchR,'involution |X U0 X - U0^-1|':iv,'|Phi F_L Phi^+ - F_R^-1|':pv,'distinct singular values of K=M_R Phi M_L^+':[float(v) for v in vals]})
for t in tab: print(t['Phi'],t['kappa_R'],t['pitch_R'],f"inv {t['involution |X U0 X - U0^-1|']:.2e}",f"phi {t['|Phi F_L Phi^+ - F_R^-1|']:.2e}",t['distinct singular values of K=M_R Phi M_L^+'])
OUT['C_table']=tab
# scan in delta for the failure ~ sin delta
scan=[]
Phi=Phi_of(RHO['reflection fixing copy 1'])
for d in np.linspace(0,np.pi,7):
    nu_=float(np.dot(k0,s1)-d*3)
    scan.append([float(d),inv_violation(k0,nu_,+1,+1,Phi),inv_violation(k0,nu_,+1,-1,Phi)])
OUT['C_scan_delta_(delta, kappaR x pitch=+1 violation, =-1 violation)']=scan
print('scan',np.round(scan,4))

# ---------- D. mass law
def cmpset(p,q): return L57.cmpset(p,q)
def law_check(U0plain_blocks,Kmat,k,nu,m):
    # U = exp(-i m X_K) U0plain, X_K=swap(T1 (x) K); K general (singular values sigma)
    VL_=VLn(k,nu); VR_=VRn(k,nu)
    Z=np.zeros((8*N,8*N)); I=np.eye(N)
    U0=np.block([[np.kron(VL_,I),Z],[Z,np.kron(VR_,I)]])
    W=np.kron(T1,Kmat); X=np.block([[Z,W.conj().T],[W,Z]])
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
    ph_=np.angle(np.linalg.eigvals(U))
    sig=np.linalg.svd(Kmat,compute_uv=False)
    phV=np.angle(np.linalg.eigvals(VL_))
    pred=[]
    for s in sig:
        for p in phV:
            wv=np.arccos(np.clip(np.cos(m*s)*np.cos(p),-1,1)); pred+=[wv,-wv]
    # predicted multiset has 2*8*64 = 1024 entries
    return float(cmpset(ph_,np.array(pred))), U
Dres={}
m=0.07
for rn in ('identity (same copy)','reflection fixing copy 1'):
    Phi=Phi_of(RHO[rn])
    for sR,pitchR,lab in ((+1,-1,'stack: kappa_R=+kappa, pitch -1'),(-1,-1,'kappa_R=-kappa, pitch -1'),(+1,+1,'kappa_R=+kappa, pitch +1')):
        ka=kap(k0,nu0); FL=Fmat(ka,+1); FR=Fmat(sR*ka,pitchR)
        K=Mmat(FR)@Phi@Mmat(FL).conj().T
        dev,_=law_check(None,K,k0,nu0,m)
        Dres[f'{rn} | {lab}']={'cos law with sigma(K) dev':dev}
OUT['D_law_dressing_crossing']=Dres
print(json.dumps(Dres,indent=1))
# law with F in the tick (the involution case): cos w = cos m cos(phi) phi from U0
def law_in_tick(sR,pitchR,Phi,k,nu,m):
    U0,X,FL,FR=build_dressed(k,nu,sR,pitchR,Phi)
    U=expm(-1j*m*X)@U0 if False else None
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
    ph_=np.angle(np.linalg.eigvals(U)); ph0=np.angle(np.linalg.eigvals(U0))
    pred=[]
    for p in ph0:
        wv=np.arccos(np.clip(np.cos(m)*np.cos(p),-1,1)); pred+=[wv,-wv]
    # U0 eigenphases come in the structure; predicted multiset size 2*len(ph0)=2048 > 1024: compare by nearest instead
    pred=np.array(pred)
    d=max(np.min(np.abs(np.exp(1j*ph_[:,None])-np.exp(1j*pred[None,:])),axis=1))
    return float(d)
Law_tick={}
Phi=Phi_of(RHO['reflection fixing copy 1']); PhiI=Phi_of(RHO['identity (same copy)'])
for nm_,(sR,pitchR,P_) in {'refl, kR=+k, pitch -1':(+1,-1,Phi),'refl, kR=-k, pitch -1':(-1,-1,Phi),'identity, kR=+k, pitch -1':(+1,-1,PhiI)}.items():
    Law_tick[nm_]={'involution':inv_violation(k0,nu0,sR,pitchR,P_),'cos law (each band phi of U0 mapped to nearest predicted omega) dev':law_in_tick(sR,pitchR,P_,k0,nu0,m)}
OUT['D_law_with_family_step_in_the_tick']=Law_tick; print(Law_tick)

# ---------- E. the crossing on E8/E9 roots (task 3): copies and frames
H=L70.H; Hset=set(H)
pairs={}; frame_zero=True
cnt={}
for e1 in order:
    for e2 in order:
        h=tuple(a+b for a,b in zip(e1,e2))
        if h in Hset:
            c=(copy_of[e1],copy_of[e2]); cnt[c]=cnt.get(c,0)+1
OUT['E_crossing_copy_pairs(c1,c2): number of (e1,e2) with e1+e2 Higgs-shaped']={str(k):v for k,v in sorted(cnt.items())}
print('crossing copy pairs',sorted(cnt.items()))
# frame bookkeeping in E9 roots: embed E8 root in the 9-vector with frame coefficient 0; crossing e1 + f*delta -> -e2 + f*delta = e1 - h + f delta
OUT['E_h_in_E8_frame_coefficient']=0
# the stack inversion on the one-step helix: (e,f)->(-e,-f): pitch of -e is minus pitch of e
OUT['E_stack_inversion_flips_pitch']=bool(all(int(e8.pair(step(neg(e)),TH))==-gshift(e) for e in order))
print('stack inversion maps shift g(e) to g(-e) = -g(e):',OUT['E_stack_inversion_flips_pitch'])
# does the E8 Weyl element (if any) satisfy g(w e) pattern? skip

# ---------- F. task 4 k-dependence
def Kmat3(kappa,sR,pitchR,rho='identity (same copy)'):
    Phi=Phi_of(RHO[rho]); FL=Fmat(kappa,+1); FR=Fmat(sR*kappa,pitchR)
    return Mmat(FR)@Phi@Mmat(FL).conj().T
def sigma3(kappa,sR=+1,pitchR=-1,rho='reflection fixing copy 1'):
    sv=np.sort(np.linalg.svd(Kmat3(kappa,sR,pitchR,rho),compute_uv=False))
    # the 64 labels: 16 members x (3 family + copy 4): take the three of the family: lowest three distinct values excluding copy-4 value
    return sv
def fam_sv(kappa,rho='reflection fixing copy 1'):
    # restrict to one member's 3 copies: indices of the first member's orbit
    e0=[e for e in order if copy_of[e]==1][0]; orb=[e0,step(e0),step(step(e0))]; ii=[idx[e] for e in orb]
    K=Kmat3(kappa,+1,-1,rho)[np.ix_(ii,ii)]
    return np.sort(np.linalg.svd(K,compute_uv=False))
print('family sv at kappa=2/3 (reflection):',fam_sv(2/3))
OUT['F_family_sv_kappa_2/3_reflection']=fam_sv(2/3).tolist()
OUT['F_family_sv_kappa_2/3_identity']=fam_sv(2/3,'identity (same copy)').tolist()
# rest, k=0: kappa=-nu. dispersion of branch n at fixed (m, nu): omega_n(k) from cos w = cos(m sigma_n(kappa(k))) cos phi_j(k,nu); use the free-tick band with phi -> the pair (rest) band: phi_j(k,nu) from V_L(k,nu) phases
m=0.07; nu=2/3  # kappa(k=0) = -2/3, flux magnitude 2/3 (sign irrelevant: spectrum symmetric as a set)
def omega_branch(k,n,nu=nu,m=m):
    ka=kap(k,nu)
    sv=np.sort(fam_sv(ka))
    sig=sv[n]
    ph_=np.angle(np.linalg.eigvals(VLn(k,nu)))
    # rest band: eigenphase of V_nu(0) closest to +nu... at k=0 the pair-phases; take the phase continuously connected to the one nearest nu
    return sig,ph_
def band_track(dirvec,ks,n):
    # follow the V_L eigenphase that equals +nu at k=0 (the rest band); sort by closeness to previous
    out=[]; prev=None
    for t in ks:
        k=t*dirvec
        sig,ph_=omega_branch(k,n)
        if prev is None: j=np.argmin(np.abs(ph_-nu))
        else: j=np.argmin(np.abs(np.angle(np.exp(1j*(ph_-prev)))))
        prev=ph_[j]; out.append((float(t),float(sig),float(ph_[j]),float(np.arccos(np.cos(m*sig)*np.cos(ph_[j])))))
    return out
ks=np.linspace(-0.2,0.2,9)
dirs={'along s_1 (1,1,1)/sqrt3':np.array([1,1,1])/np.sqrt(3),'(1,-1,0)/sqrt2 (perp to s_1)':np.array([1,-1,0])/np.sqrt(2),'(1,-1,-1)/sqrt3 (along s_2)':np.array([1,-1,-1])/np.sqrt(3)}
disp={}
for dn,dv in dirs.items():
    disp[dn]={}
    for n in (0,1,2):
        tr=band_track(dv,ks,n)
        w=np.array([x[3] for x in tr]); t=np.array(ks)
        # linear coefficient by symmetric difference at |k|=0.05 and 0.1 index
        i0=len(ks)//2
        lin=(w[i0+1]-w[i0-1])/(ks[i0+1]-ks[i0-1])
        disp[dn][f'branch {n}']={'omega(0)':float(w[i0]),'d omega/dk at 0':float(lin),'sigma_n(0)':tr[i0][1],'omega(k) tuples':[x[3] for x in tr]}
OUT['F_dispersion']=disp
for dn in disp:
    for b in disp[dn]: print('F',dn,b,'omega(0)',round(disp[dn][b]['omega(0)'],5),'domega/dk',round(disp[dn][b]['d omega/dk at 0'],5))
# analytic comparison: d(m sigma_n)/dkappa * (s_1 . khat)
json.dump(OUT,open('<local-path>','w'),indent=1,default=lambda o:o.tolist() if hasattr(o,'tolist') else str(o))
