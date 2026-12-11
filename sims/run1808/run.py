from common import *
import json, time, itertools
T0=time.time()
out={}
m=0.3
def log(*a): print(*a,flush=True)
def desc(R):
    s=''
    for i in range(3):
        j=int(np.argmax(abs(R[i]))); s+=('+' if R[i,j]>0 else '-')+'xyz'[j]
    return s
def rorder(R):
    M=np.eye(3)
    for n in range(1,13):
        M=M@R
        if np.allclose(M,np.eye(3)): return n
def rclass(R):
    d=round(np.linalg.det(R)); o=rorder(R); return ('proper' if d==1 else 'improper',o)
def gram_null(pairs,n):
    I=np.eye(n); G=np.zeros((n*n,n*n),complex)
    for A,B in pairs:
        M=np.kron(A.T,I)-np.kron(I,B); G+=M.conj().T@M
    w,v=np.linalg.eigh(G); return w,v
def solve(fn,n,Q,R,typ,fn2=None):
    fn2=fn2 or fn; pairs=[]
    for x in Q:
        A=fn(x); B=fn2(R@x)
        if typ in('inv','cinv'): B=B.conj().T
        if typ in('csame','cinv'): A=A.conj()
        pairs.append((A,B))
    w,v=gram_null(pairs,n)
    k=int(np.sum(w<1e-11))
    U=[v[:,i].reshape(n,n,order='F') for i in range(k)]
    return U,w[0],w[k] if k<len(w) else None
def scan(fn,n,name,types=('same','inv','csame','cinv'),nq=6):
    Q=rnd_q(nq); res={}
    for typ in types:
        L=[]; 
        for iR,R in enumerate(OCT):
            U,w0,w1=solve(fn,n,Q,R,typ)
            if U: L.append((iR,desc(R),len(U)))
        res[typ]=L
    log(name,{t:len(v) for t,v in res.items()})
    return res
def classcount(L):
    c={}
    for iR,d,k in L:
        key=str(rclass(OCT[iR])); c[key]=c.get(key,0)+1
    return c
# ------------------------------------------------------------------ item 1
S1={}
r=scan(lambda x:V8(x),8,'massless V* (8x8, single order)')
S1['V8']={t:[d for _,d,_ in v] for t,v in r.items()}; S1['V8_classes']={t:classcount(v) for t,v in r.items()}
r=scan(lambda x:VR8(x),8,'massless V_R (8x8)')
S1['VR8']={t:[d for _,d,_ in v] for t,v in r.items()}
r=scan(lambda x:U0k(2*x),16,'massless pair diag(VL,VR)')
S1['pair0']={t:[(d,k) for _,d,k in v] for t,v in r.items()}
rW=scan(lambda x:W16(x,m),16,'massive pair m=0.3')
S1['pair_m0.3']={t:[(d,k) for _,d,k in v] for t,v in rW.items()}; S1['pair_m0.3_classes']={t:classcount(v) for t,v in rW.items()}
rW9=scan(lambda x:W16(x,0.9),16,'massive pair m=0.9',types=('same',))
S1['pair_m0.9_same']=[d for _,d,_ in rW9['same']]
# the eight third-turns, how badly broken (smallest Gram eigenvalue per unit norm of the best U: 0 would be a symmetry)
C3=[(i,R) for i,R in enumerate(OCT) if rorder(R)==3]
log('C3 elements',[desc(R) for _,R in C3])
Qb=rnd_q(6); b={}
for name,fn,n in [('V8',lambda x:V8(x),8),('pair',lambda x:W16(x,m),16)]:
    rows=[]
    for i,R in C3:
        best=[]
        for typ in ('same','inv','csame','cinv'):
            U,w0,w1=solve(fn,n,Qb,R,typ)
            pairs=[]
            w,v=gram_null([( (fn(x).conj() if typ in('csame','cinv') else fn(x)), (fn(R@x).conj().T if typ in('inv','cinv') else fn(R@x))) for x in Qb],n)
            best.append(float(w[0]))
        rows.append((desc(R),len(U),[float('%.3g'%x) for x in best]))
    b[name]=rows
    log(name,'third-turns: (R, #solutions last type, smallest Gram eigenvalue per type)',rows)
S1['C3_test']=b
# unitary matrices of the group, multiplication consistency, spinorial character, for the massive pair
Us={}
Qg=rnd_q(6)
for iR,d,k in rW['same']:
    U,_,_=solve(lambda x:W16(x,m),16,Qg,OCT[iR],'same'); u=polar_unitary(U[0]); Us[iR]=u
idxs=sorted(Us); worst=1.0
for a in idxs:
    for c in idxs:
        Rac=OCT[a]@OCT[c]; ic=[i for i,R in enumerate(OCT) if np.allclose(R,Rac)][0]
        worst=min(worst,abs(np.trace(Us[a]@Us[c]@Us[ic].conj().T))/16)
S1['projective_closure_min_overlap']=worst
log('U_R U_S ~ U_RS: smallest |tr|/16 =',worst)
# spinorial: C4 about y
iC4=[i for i in idxs if rorder(OCT[i])==4][0]
W0=W16(np.zeros(3),m)
Hh=(W0+W0.conj().T)/2+0.37*(W0-W0.conj().T)/2j
_,Vv=np.linalg.eigh(Hh); lam=np.einsum('ia,ij,ja->a',Vv.conj(),W0,Vv); Eang=np.angle(lam)
lvl=np.where(abs(Eang+m)<1e-6)[0]; S5=Vv[:,lvl]
JT2=sum(J@J for J in JT); j2=np.linalg.eigvalsh(S5.conj().T@JT2@S5)
Uc=Us[iC4]; Mr=S5.conj().T@Uc@S5
# fix phase by the spin-0 state (J2 eigenvalue 0)
ww,vv=np.linalg.eigh(S5.conj().T@JT2@S5); s0=vv[:,0]; ph=(s0.conj()@Mr@s0)
ev=np.linalg.eigvals(Mr/ph)
S1['C4y_eigs_on_+m_level_phase_fixed_by_spin0']=[float('%.4f'%a) for a in np.angle(ev)/np.pi]
log('C4 about',desc(OCT[iC4]),'eigenvalue phases/pi on the +m level (spin-0 state = 0):',np.round(np.angle(ev)/np.pi,4))
# which axis is special, orbits of the 4 body diagonals under the group
diags=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
Rs=[OCT[i] for i in idxs]
orb=set()
for R in Rs:
    for d in diags:
        e=R@d
        orb.add((tuple(d),tuple(e)))
lines=lambda v: [j for j,d in enumerate(diags) if np.allclose(v,d) or np.allclose(v,-d)][0]
perm_sets=set()
for R in Rs: perm_sets.add(tuple(lines(R@d) for d in diags))
S1['diag_line_perms_of_group']=[list(p) for p in sorted(perm_sets)]
S1['diag_orbit_transitive']=len({p[0] for p in perm_sets})==4
log('permutations of the four body-diagonal lines induced by the 16 elements:',sorted(perm_sets),' transitive:',S1['diag_orbit_transitive'])
# block structure of the pair's symmetry matrices: hand exchange, forward/backward exchange
blk=[]
for i in idxs:
    U=Us[i]; R=OCT[i]
    hand=float(np.linalg.norm(U[:8,8:])**2+np.linalg.norm(U[8:,:8])**2)/16
    fb=0.0
    for h0 in (0,8):
        fb+=np.linalg.norm(U[h0:h0+4,h0+4:h0+8])**2+np.linalg.norm(U[h0+4:h0+8,h0:h0+4])**2
    # is U monomial (signed permutation up to phase)?
    mono=float(np.max(np.abs(U),axis=1).min()); 
    blk.append((desc(R),str(rclass(R)),round(hand,3),round(fb/16,3),round(mono,3)))
S1['pair_U_block_structure (R, class, hand-exchange fraction, fwd/back-exchange fraction, min row max-entry)']=blk
for b_ in blk: log('  U',b_)
# ---- orders and palindromic step
def Fq(a,qa,G,frac=1.0): return np.cos(qa*frac)*np.eye(4)-np.sin(qa*frac)*G[a]
Zq=np.zeros((4,4))
def Vord(q,order,pal=False):
    if pal:
        a,b_,c=order
        A=Fq(a,q[a],Lq,.5)@Fq(b_,q[b_],Lq,.5)@Fq(c,q[c],Lq)@Fq(b_,q[b_],Lq,.5)@Fq(a,q[a],Lq,.5)
        Bm=A
    else:
        p=order
        A=Fq(p[2],q[p[2]],Lq)@Fq(p[1],q[p[1]],Lq)@Fq(p[0],q[p[0]],Lq)
        Bm=Fq(p[0],q[p[0]],Lq)@Fq(p[1],q[p[1]],Lq)@Fq(p[2],q[p[2]],Lq)
    return Rev@np.block([[A,Zq],[Zq,Bm]])@S8
q0=rnd_q(1)[0]; log('Vord(xyz) vs V8:',abs(Vord(q0,(0,1,2))-V8(q0)).max())
orders=list(itertools.permutations(range(3)))
S1['orders']={}
for pal in (False,True):
    for od in orders:
        r=scan(lambda x,od=od,pal=pal:Vord(x,od,pal),8,('palindromic ' if pal else 'single ')+str(od),types=('same',),nq=5)
        S1['orders'][('pal' if pal else 'single')+''.join('xyz'[i] for i in od)]={'same':[d for _,d,_ in r['same']]}
# third turn as a map between orders
Qo=rnd_q(5); cross={}
for pal in (False,True):
    src=(0,1,2)
    for i,R in C3:
        ok=[]
        for od in orders:
            U,w0,_=solve(lambda x:Vord(x,src,pal),8,Qo,R,'same',fn2=lambda x,od=od:Vord(x,od,pal))
            if U: ok.append(''.join('xyz'[j] for j in od))
        cross[('pal' if pal else 'single')+' R='+desc(R)]=ok
log('third-turn R maps the step of order xyz onto the step of order (list):');[log(' ',k,v) for k,v in cross.items()]
S1['third_turn_maps_xyz_to']=cross
out['item1']=S1
log('item 1 done %.0fs'%(time.time()-T0))
json.dump(out,open('<local-path>','w'),indent=1,default=str)

# ------------------------------------------------------------------ item 2: the doubling
S2={}
def comm_basis(fn,n,Q):
    w,v=gram_null([(fn(x),fn(x)) for x in Q],n)
    k=int(np.sum(w<1e-11)); return [v[:,i].reshape(n,n,order='F') for i in range(k)]
t6=np.linspace(0.17,1.1,6)
ax=[np.array([[a,0,0] for a in t6]),np.array([[0,a,0] for a in t6]),np.array([[0,0,a] for a in t6])]
sets={'all q (10 random)':rnd_q(10),'x-axis':ax[0],'y-axis':ax[1],'z-axis':ax[2],'x,y,z axes together':np.vstack(ax),
 'x and z axes':np.vstack([ax[0],ax[2]]),'body diagonal (1,1,1)':np.array([[a,a,a] for a in t6]),'body diagonal (1,1,-1)':np.array([[a,a,-a] for a in t6]),
 'plane z=0':rng.uniform(-1,1,(10,3))*np.array([1,1,0]),'plane y=0':rng.uniform(-1,1,(10,3))*np.array([1,0,1]),'plane x=y':np.array([[a,a,b] for a,b in rng.uniform(-1,1,(10,2))]),
 'rest':np.zeros((1,3)),'axes + rest':np.vstack(ax+[np.zeros((1,3))])}
cd={}
for k,Q in sets.items():
    cd[k]=(len(comm_basis(lambda x:W16(x,m),16,Q)),len(comm_basis(lambda x:U0k(2*x),16,Q)))
log('commutant dims (massive pair, massless pair):',cd)
S2['commutant_dims_massive_massless']=cd
S2['sanity_cos_m=0_all_q (CRY-819: 8)']=len(comm_basis(lambda x:W16(x,np.pi/2),16,rnd_q(10)))
log('cos m = 0 commutant (CRY-819 says 8):',S2['sanity_cos_m=0_all_q (CRY-819: 8)'])
# algebra on the axes
Nax=comm_basis(lambda x:W16(x,m),16,np.vstack(ax+[np.zeros((1,3))]))
Hs=[]
for X in Nax: Hs+=[(X+X.conj().T)/2,(X-X.conj().T)/2j]
basis=[]
for h in Hs:
    v=h.copy()
    for b in basis: v=v-np.trace(b.conj().T@v).real*b
    nv=np.sqrt(np.trace(v.conj().T@v).real)
    if nv>1e-5: basis.append(v/nv)
rv=rng.normal(size=len(basis)); hh=sum(c*b for c,b in zip(rv,basis))
ev,V=np.linalg.eigh(hh)
from collections import Counter
cnt=Counter(np.round(ev,3)); log('random element of the axes algebra, eigenvalue multiplicities:',dict(cnt))
lam8=[k for k,c in cnt.items() if c==8][0]
idx8=[i for i in range(16) if abs(ev[i]-lam8)>2e-3]
B8=V[:,idx8]; P8=B8@B8.conj().T
Ares=[B8.conj().T@b@B8 for b in basis]
Tl=[a-np.trace(a).real/8*np.eye(8) for a in Ares]
vecs=[]
for a in Tl:
    v=a.copy()
    for b in vecs: v=v-np.trace(b@v).real/8*b
    nv=np.sqrt(np.trace(v@v).real/8)
    if nv>1e-5: vecs.append(v/nv)
# Pauli triple on S8
T1_=vecs[0]/np.sqrt(np.trace(vecs[0]@vecs[0]).real/8)
v2=vecs[1]-np.trace(T1_@vecs[1]).real/8*T1_; T2_=v2/np.sqrt(np.trace(v2@v2).real/8)
T3_=-1j*T1_@T2_
log('Pauli triple on S8: T^2=1?',abs(T1_@T1_-np.eye(8)).max(),abs(T2_@T2_-np.eye(8)).max(),'anticomm',abs(T1_@T2_+T2_@T1_).max(),' T3 herm',abs(T3_-T3_.conj().T).max())
Xi=[B8@T@B8.conj().T for T in (T1_,T2_,T3_)]      # 16x16, zero on the other 8, square = P8
S2['axes_algebra']={'dim_complex':len(Nax),'center_dim':2,'blocks':'M_2(C) on an 8-dim subspace S8 (=C^4 x C^2) + C on the other 8','Xi_squared_equals_P8':float(max(abs(x@x-P8).max() for x in Xi))}
# is S8 the spin-1/2 octet at rest?
J2=sum(J@J for J in JT)
w2,v2_=np.linalg.eigh((J2+J2.conj().T)/2); Pspin=v2_[:,w2>0.5]@v2_[:,w2>0.5].conj().T
S2['S8_equals_spin_half_octet_at_rest']=float(abs(Pspin-P8).max()); log('S8 vs J^2=3/4 projector (the spin-1/2 sector of the 16):',S2['S8_equals_spin_half_octet_at_rest'], 'dim spin-1/2 sector',round(np.trace(Pspin).real))
S2['Xi_commutes_with_spin']=float(max(abs(x@J-J@x).max() for x in Xi for J in JT))
S2['Xi_invariant_under_S4perms (see below)']=None
# where does Xi commute with W?
def comm_res(q): return max(np.linalg.norm(x@W16(q,m)-W16(q,m)@x) for x in Xi)
S2['Xi_residual_at']={'rest':comm_res(np.zeros(3)),'x-axis 0.3':comm_res(np.array([.3,0,0])),'y-axis 0.3':comm_res(np.array([0,.3,0])),'z-axis 0.3':comm_res(np.array([0,0,.3])),
   'diag 0.2':comm_res(np.array([.2,.2,.2])),'plane xy (0.3,0.2,0)':comm_res(np.array([.3,.2,0])),'generic':comm_res(np.array([.3,.2,.1])),
   'Brillouin-edge axis q=(pi/2,0,0)':comm_res(np.array([np.pi/2,0,0])),'q=(pi,0,0)':comm_res(np.array([np.pi,0,0]))}
log('Xi commutator residual:',S2['Xi_residual_at'])
# scaling off axis
sc={}
for name,d in [('generic (1,2,3)',np.array([1,2,3.])),('near the x axis (1,.1,.05)',np.array([1,.1,.05])),('(1,1,1)',np.array([1,1,1.])),('(1,1,0)',np.array([1,1,0.]))]:
    d=d/np.linalg.norm(d); a=np.array([0.01,0.02,0.04,0.08,0.16]); r=np.array([comm_res(x*d) for x in a])
    sc[name]={'a':a.tolist(),'resid':r.tolist(),'slope':float(np.polyfit(np.log(a),np.log(r),1)[0])}
    log(' Xi residual vs |q|, dir',name,'slope',round(sc[name]['slope'],3),np.round(r,6))
S2['Xi_scaling']=sc
# is the sign of omega_w - omega_theta fixed?
Qr=rng.uniform(-np.pi,np.pi,(200000,3)); dd=om_w(Qr,m)-om_t(Qr,m)
S2['omega_w_minus_omega_theta_range_random_q_m0.3']=[float(dd.min()),float(dd.max())]
log('omega_w - omega_theta over 2e5 random q: min, max',dd.min(),dd.max())
# leading behaviour: (omega_w-omega_theta) E / e  -> 1/2 ?
rat=[]
for d in [np.array([1,1,0.]),np.array([1,1,1.]),np.array([1,2,3.])]:
    d=d/np.linalg.norm(d)
    for a in (0.02,0.05,0.1):
        q=a*d; e=sum(q[i]**2*q[j]**2 for i in range(3) for j in range(i+1,3)); E=np.sqrt(m**2+a*a)
        rat.append(float((om_w(q,m)-om_t(q,m))*2*E/e))
S2['split_times_2E_over_e (series: -> 1)']=rat; log('split*2E/e:',np.round(rat,4))
out['item2']=S2
json.dump(out,open('<local-path>','w'),indent=1,default=str)
log('item 2 first half done %.0fs'%(time.time()-T0))

# ---- little-group decomposition of the levels
def decomp(ops,n):
    if not ops: ops=[np.eye(n)]
    I=np.eye(n)
    M=np.vstack([np.kron(g.T,I)-np.kron(I,g) for g in ops])
    w,v=np.linalg.eigh(M.conj().T@M); k=int(np.sum(w<1e-10))
    C=[v[:,i].reshape(n,n,order='F') for i in range(k)]
    # centre of the commutant
    Mz=np.vstack([np.concatenate([ (c@d-d@c).flatten() for d in C]) for c in C]).T if k>1 else np.zeros((1,k))
    wz,vz=np.linalg.eigh(Mz.conj().T@Mz); kz=int(np.sum(wz<1e-10))
    Z=[sum(vz[i,j]*C[i] for i in range(k)) for j in range(kz)]
    h=sum(rng.normal()*(z+z.conj().T)/2 for z in Z)
    e,Vh=np.linalg.eigh(h); res=[]; used=np.zeros(n,bool)
    for i in range(n):
        if used[i]: continue
        grp=[j for j in range(n) if abs(e[j]-e[i])<1e-7]; used[grp]=True
        P=Vh[:,grp]@Vh[:,grp].conj().T
        B=np.array([(P@c@P).flatten() for c in C]); sv=np.linalg.svd(B,compute_uv=False); cdim=int(np.sum(sv>1e-7))
        mm=int(round(np.sqrt(cdim))); res.append({'irrep_dim':len(grp)//mm,'multiplicity':mm})
    return res
def levels_of(Wq,tol=1e-6):
    Hh=(Wq+Wq.conj().T)/2+0.37*(Wq-Wq.conj().T)/2j
    _,Vv=np.linalg.eigh(Hh); lam=np.einsum('ia,ij,ja->a',Vv.conj(),Wq,Vv); ang=np.angle(lam)
    o=np.argsort(ang); ang=ang[o]; Vv=Vv[:,o]; lv=[]; i=0
    while i<16:
        j=i
        while j+1<16 and abs(np.exp(1j*ang[j+1])-np.exp(1j*ang[i]))<tol: j+=1
        lv.append((ang[i],Vv[:,i:j+1])); i=j+1
    return lv
S2['little_group']={}
for name,q in [('rest',np.zeros(3)),('x-axis q=(0.3,0,0)',np.array([.3,0,0])),('y-axis q=(0,0.3,0)',np.array([0,.3,0])),('diagonal (0.2,0.2,0.2)',np.array([.2,.2,.2])),('generic (0.3,0.2,0.1)',np.array([.3,.2,.1]))]:
    stab=[Us[i] for i in idxs if np.allclose(OCT[i]@q,q)]
    rows=[]
    for ang,S in levels_of(W16(q,m)):
        ops=[S.conj().T@U@S for U in stab]
        for U in stab: assert abs(U@S-S@(S.conj().T@U@S)).max()<1e-9
        rows.append({'E':float(-ang),'dim':S.shape[1],'irreps':decomp(ops,S.shape[1])})
    S2['little_group'][name]={'order':len(stab),'levels':rows}
    log(name,'little group order',len(stab)); [log('   E=%.4f dim %d irreps %s'%(r['E'],r['dim'],r['irreps'])) for r in rows]
# ---- rest: S4 of link permutations, spin, product structure
perms=list(itertools.permutations(range(4)))
def P4(p):
    M=np.zeros((4,4))
    for i in range(4): M[p[i],i]=1
    return M
W0=W16(np.zeros(3),m); Pg={}
for a in perms:
    for b in perms:
        Pa=np.kron(np.eye(2),P4(a)); Pb=np.kron(np.eye(2),P4(b)); P=np.block([[Pa,np.zeros((8,8))],[np.zeros((8,8)),Pb]])
        if abs(P@W0-W0@P).max()<1e-12: Pg[a]=(P,b)
def cyc(a):
    seen=set(); c=[]
    for i in range(4):
        if i in seen: continue
        j=i;n=0
        while j not in seen: seen.add(j); j=a[j]; n+=1
        c.append(n)
    return tuple(sorted(c))
ctab={'trivial':{(1,1,1,1):1,(1,1,2):1,(1,3):1,(2,2):1,(4,):1},'sign':{(1,1,1,1):1,(1,1,2):-1,(1,3):1,(2,2):1,(4,):-1},'E (2-dim)':{(1,1,1,1):2,(1,1,2):0,(1,3):-1,(2,2):2,(4,):0},
 'standard 3':{(1,1,1,1):3,(1,1,2):1,(1,3):0,(2,2):-1,(4,):-1},'standard x sign':{(1,1,1,1):3,(1,1,2):-1,(1,3):0,(2,2):-1,(4,):1}}
csize={(1,1,1,1):1,(1,1,2):6,(1,3):8,(2,2):3,(4,):6}
S4res={'n_elements':len(Pg),'hands_perm_is_conjugation_of_left_perm':True}
S4res['levels']={}
Hh=(W0+W0.conj().T)/2+0.37*(W0-W0.conj().T)/2j
for ang,S in levels_of(W0):
    ch={}
    for a,(P,b) in Pg.items(): ch.setdefault(cyc(a),[]).append(np.trace(S.conj().T@P@S).real)
    chm={k:float(np.mean(v)) for k,v in ch.items()}
    dec={nm:round(sum(csize[c]*chm[c]*tab[c] for c in csize)/24,6) for nm,tab in ctab.items()}
    jj=np.linalg.eigvalsh(S.conj().T@J2@S)
    S4res['levels']['E=%.4f'%(-ang)]={'dim':S.shape[1],'S4_content':dec,'J2_eigs':[float('%.3f'%x) for x in jj]}
    log('rest E=%.4f dim %d  S4 content %s  J^2 %s'%(-ang,S.shape[1],{k:v for k,v in dec.items() if abs(v)>1e-6},np.round(jj,3)))
S2['rest_S4']=S4res
# product structure of the link permutation on the four spin-1/2 states at +m
lv=[(a,S) for a,S in levels_of(W0) if abs(a+m)<1e-6][0][1]
w_,v_=np.linalg.eigh(lv.conj().T@J2@lv); S4s=lv@v_[:,w_>0.5]       # 16x4
Jx,Jy,Jz=[S4s.conj().T@J@S4s for J in JT]
wz,vz=np.linalg.eigh((Jz+Jz.conj().T)/2); Ep=vz[:,wz>0]; Jm=Jx-1j*Jy; Em=Jm@Ep
log('J-spin-1/2 check: |Em| norms',np.round(np.linalg.norm(Em,axis=0),4),' Jz eigs',np.round(wz,3))
Bas=np.zeros((4,4),complex)       # columns indexed (s,k): s=0:+, s=1:-
for s_,E_ in enumerate((Ep,Em)):
    for k in range(2): Bas[:,2*s_+k]=E_[:,k]
assert abs(Bas.conj().T@Bas-np.eye(4)).max()<1e-9
prod={}
for a,(P,b) in Pg.items():
    M=Bas.conj().T@S4s.conj().T@P@S4s@Bas
    Rr=M.reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4)     # (s,s'),(k,k')
    sv=np.linalg.svd(Rr,compute_uv=False)
    u,s_,vh=np.linalg.svd(Rr); A=(u[:,0]*s_[0]).reshape(2,2); B=vh[0].reshape(2,2)
    prod.setdefault(cyc(a),[]).append((sv[1]/sv[0],A,B))
res={}
for c,lst in prod.items():
    r=max(x[0] for x in lst)
    # rotation angle of the spin part: normalise A to unit determinant
    angs=[];angB=[]
    for _,A,B in lst:
        dA=np.linalg.det(A); dB=np.linalg.det(B)
        angs.append(float(2*np.arccos(min(1,abs(np.trace(A/np.sqrt(dA))/2))))) if abs(dA)>1e-9 else angs.append(None)
        angB.append(float(2*np.arccos(min(1,abs(np.trace(B/np.sqrt(dB))/2))))) if abs(dB)>1e-9 else angB.append(None)
    res[str(c)]={'second/first_Schmidt_value_max':float(r),'spin_part_angle/pi':sorted(set(round(x/np.pi,3) for x in angs if x is not None)),'internal_part_angle/pi':sorted(set(round(x/np.pi,3) for x in angB if x is not None))}
    log(' S4 class',c,res[str(c)])
S2['S4_as_spin_x_internal']=res
# does the axes su(2) normalise under S4?  test: P Xi_a P^-1 in span(Xi) ?
Xs=[x.flatten() for x in Xi]; Mx=np.array(Xs).T
worst=0
for a,(P,b) in Pg.items():
    for x in Xi:
        y=(P@x@P.conj().T).flatten(); c=np.linalg.lstsq(Mx,y,rcond=None)[0]; worst=max(worst,np.linalg.norm(Mx@c-y))
S2['S4perm_maps_axes_su2_into_itself_residual']=float(worst); log('S4 normalises axes su(2): residual',worst)
S2['Xi_commutes_with_spin_resid']=float(max(abs(x@J-J@x).max() for x in Xi for J in JT)); log('Xi vs spin J commutator',S2['Xi_commutes_with_spin_resid'])
out['item2']=S2
json.dump(out,open('<local-path>','w'),indent=1,default=str)
log('item 2/3 done %.0fs'%(time.time()-T0))

# ---- extra: Kramers (antiunitary symmetry at fixed q), Xi against S4 on the +m level only
Qk=rnd_q(6); Uk,_,_=solve(lambda x:W16(x,m),16,Qk,np.eye(3),'cinv'); uk=polar_unitary(Uk[0])
th2=uk@uk.conj(); sgn=np.trace(th2).real/16
S2['antiunitary_Theta_at_fixed_q (U K, Theta W Theta^-1 = W^-1)']={'exists':len(Uk)==1,'Theta_squared':float(sgn),'resid_identity_times_sign':float(abs(th2-sgn*np.eye(16)).max())}
log('antiunitary Theta at fixed q: Theta^2 =',sgn)
Pm=lv  # +m level (16x5)
worst=0; 
Xr=[ (S4s.conj().T@x@S4s) for x in Xi]; Mx=np.array([x.flatten() for x in Xr]).T
for a,(P,b) in Pg.items():
    for x in Xr:
        Pr=S4s.conj().T@P@S4s; y=(Pr@x@Pr.conj().T).flatten(); c=np.linalg.lstsq(Mx,y,rcond=None)[0]; worst=max(worst,np.linalg.norm(Mx@c-y))
S2['S4_normalises_Xi_on_+m_level_resid']=float(worst); log('S4 normalises Xi restricted to the +m spin-1/2 states: resid',worst)
# for the A4 subgroup: rotation matrices acting on Xi
rots=[]
for a,(P,b) in Pg.items():
    if cyc(a)==(1,3):
        Pr=S4s.conj().T@P@S4s
        Rm=np.array([[np.trace(Xr[i]@Pr@Xr[j]@Pr.conj().T).real/4 for j in range(3)] for i in range(3)])
        rots.append((abs(np.linalg.det(Rm)-1)<1e-9, float(np.arccos(np.clip((np.trace(Rm)-1)/2,-1,1))/np.pi)))
S2['3cycles_on_Xi_as_rotation (det=1?, angle/pi)']=sorted(set(rots))
log('3-cycles act on the Xi triple as rotations:',sorted(set(rots)))
out['item2']=S2
json.dump(out,open('<local-path>','w'),indent=1,default=str)

# ---- exact label of the doublets: the operator Lambda(q) = (U0 + U0^T)/2
Lam=lambda q:(U0k(2*q)+U0k(2*q).T)/2
Qc=rnd_q(8)
S2['Lambda_commutes_with_W_all_q (resid)']=float(max(np.abs(Lam(x)@W16(x,m)-W16(x,m)@Lam(x)).max() for x in Qc))
q=np.array([.3,.2,.1]); lamv=np.round(np.linalg.eigvalsh(Lam(q)),6)
S2['Lambda_eigenvalues_generic_q']={'values':sorted(set(lamv.tolist())),'mult':[int(np.sum(lamv==v)) for v in sorted(set(lamv.tolist()))],
   'cos_w':float(np.prod(np.cos(q))),'cos_theta':float(np.cos(phi_t(q))),'W_levels_cos_omega/cos_m':[float(np.cos(a)/np.cos(m)) for a,_ in levels_of(W16(q,m))]}
log('Lambda commutes with W (resid)',S2['Lambda_commutes_with_W_all_q (resid)'],'  eig',S2['Lambda_eigenvalues_generic_q'])
# each doublet at generic q sits in one Lambda eigenspace; check
for ang,Sv in levels_of(W16(q,m)):
    lm=np.real(np.einsum('ia,ij,ja->a',Sv.conj(),Lam(q),Sv)); assert np.ptp(lm)<1e-9
out['item2']=S2

# ------------------------------------------------------------------ item 4: packets
S4p={}
sig=8.0; T=200
def speed(d,a,band):
    f=(lambda x:om_w(x,m)) if band=='w' else (lambda x:om_t(x,m))
    return np.linalg.norm(grad(f,a*d))
def pick_a(d,v):
    lo,hi=0.01,1.0
    for _ in range(60):
        mid=(lo+hi)/2
        if speed(d,mid,'w')<v: lo=mid
        else: hi=mid
    return (lo+hi)/2
e_vec=rng.normal(size=16)+1j*rng.normal(size=16)
def wrapN(x,N): return (x+N/2)%N-N/2
def circ_centre(pts,arr,N):
    """circular-mean position of the real-space density, computed from the momentum-space wave function:
       sum_x rho e^{2 pi i x_a/N} = sum_n psi*_{n+e_a} . psi_n"""
    key={tuple(p):i for i,p in enumerate(pts)}; c=[]
    nrm=np.sum(np.abs(arr)**2)
    for a in range(3):
        S=0
        for i,p in enumerate(pts):
            p2=list(p); p2[a]+=1; j=key.get(tuple(p2))
            if j is not None: S+=np.vdot(arr[j],arr[i])
        c.append(np.angle(S/nrm)*N/(2*np.pi))
    return np.array(c)
def packet_case(d,v,N,check_W=False,rad=0.62,equal=False):
    d=np.asarray(d,float); d=d/np.linalg.norm(d); a=pick_a(d,v); q0=a*d; h=2*np.pi/N
    rngn=int(np.ceil((a+rad)/h))+1
    r=np.arange(-rngn,rngn+1)
    I,J,K=np.meshgrid(r,r,r,indexing='ij'); pts=np.stack([I.ravel(),J.ravel(),K.ravel()],1)
    qs=h*pts; pts=pts[np.linalg.norm(qs-q0,axis=1)<rad]; qs=h*pts
    Wb=U_b(qs,m); ph,Vv=eig_b(Wb)
    ow=om_w(qs,m); ot=om_t(qs,m); gap=np.abs(ow-ot)
    g=np.exp(-sig**2*np.sum((qs-q0)**2,axis=1))
    ph0,V0=eig_b(U_b(q0.reshape(1,3),m)); res={}
    for band,om,fn in (('w',ow,lambda x:om_w(x,m)),('theta',ot,lambda x:om_t(x,m))):
        om0=fn(q0,m) if False else fn(q0)
        sel0=np.abs(np.exp(1j*ph0[0])-np.exp(-1j*om0))<1e-7
        ref=V0[0][:,sel0]@(V0[0][:,sel0].conj().T@e_vec)
        # projector at every q onto the two eigenvectors with phase -omega_b(q)
        dif=np.abs(np.exp(1j*ph)-np.exp(-1j*om)[:,None])<1e-7        # (M,16)
        assert np.all(dif[gap>=1e-7].sum(axis=1)==2)
        coef=np.einsum('mia,i->ma',Vv.conj(),ref)*dif                 # component of ref on the selected eigenvectors at q
        psi=np.einsum('mia,ma->mi',Vv,coef); psi[gap<1e-7]=0
        if equal:
            nq=np.linalg.norm(psi,axis=1); ok=nq>1e-6; psi[ok]/=nq[ok,None]; psi[~ok]=0
        psi=psi*g[:,None]
        psi/=np.sqrt(np.sum(np.abs(psi)**2)); wgt=np.sum(np.abs(psi)**2,axis=1)
        vbar=np.sum(wgt[:,None]*grad(fn,qs),axis=0)
        pt=psi*np.exp(-1j*om*T)[:,None]
        if check_W:
            sub=np.arange(0,len(qs),max(1,len(qs)//40)); err=max(np.linalg.norm(np.linalg.matrix_power(Wb[n],T)@psi[n]-pt[n]) for n in sub)
        else: err=None
        res[band]={'vbar':vbar,'c0':circ_centre(pts,psi,N),'cT':circ_centre(pts,pt,N),'W^T_vs_band_phase_err':err,'dropped':float(np.sum(wgt[gap<1e-7]))}
    return a,q0,res,len(qs)
cases=[('generic (1,2,3)',(1,2,3),0.3),('generic (1,2,3)',(1,2,3),0.5),('generic (1,2,3)',(1,2,3),0.75),('body diagonal (1,1,1)',(1,1,1),0.5),('plane diagonal (1,1,0)',(1,1,0),0.5),('cube axis x (control)',(1,0,0),0.5)]
S4p['cases']=[]
for equal in (False,True):
  for N in (64,256):
    for name,d,v in cases:
        a,q0,res,npts=packet_case(d,v,N,check_W=(N==64),rad=0.62 if N==64 else 0.5,equal=equal)
        dw=wrapN(res['w']['cT']-res['w']['c0'],N); dt=wrapN(res['theta']['cT']-res['theta']['c0'],N)
        pred=T*(res['w']['vbar']-res['theta']['vbar']); meas=wrapN(dw-dt,N)
        row={'equal_weight_packets':equal,'N':N,'case':name,'dir':list(d),'group_speed_target':v,'|q0|':float(a),'support_points':npts,
         'pred_separation(w-theta) [grid units]':pred.tolist(),'meas_separation':meas.tolist(),'|pred|':float(np.linalg.norm(pred)),'|meas|':float(np.linalg.norm(meas)),
         'w displacement meas':dw.tolist(),'w displacement pred T*vbar':(T*res['w']['vbar']).tolist(),'theta displacement meas':dt.tolist(),
         'W^T vs band phase error':[res['w']['W^T_vs_band_phase_err'],res['theta']['W^T_vs_band_phase_err']],'weight_dropped_at_degenerate_points':[res['w']['dropped'],res['theta']['dropped']]}
        S4p['cases'].append(row)
        log('equal' if equal else 'projected','N=%d'%N,name,'v=',v,'|q0|=%.3f'%a,'pred sep',np.round(pred,3),'|%.3f|'%np.linalg.norm(pred),' meas',np.round(meas,3),'|%.3f|'%np.linalg.norm(meas),' W^T err',row['W^T vs band phase error'])
out['item4']=S4p
json.dump(out,open('<local-path>','w'),indent=1,default=str)
log('done %.0fs'%(time.time()-T0))
