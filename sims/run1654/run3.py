from lib54 import *
rng=np.random.default_rng(11)
OUT={}
def Vst(k): return Rev@blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))@S8
Unet=lambda k: Rev@D(np.asarray(k))@S8
def comm_dim(Ufun,nk,real=False):
    ks=[rng.uniform(-2.5,2.5,3) for _ in range(nk)]
    Us=[Ufun(k) for k in ks]
    if real:   # real 8x8 X with X U = U X : unknown real 64
        rows=[]
        for U in Us:
            M=np.kron(U.T,np.eye(8))-np.kron(np.eye(8),U)
            rows.append(np.vstack([M.real,M.imag]) if np.iscomplexobj(M) else M)
        M=np.vstack(rows)
    else:
        M=np.vstack([np.kron(U.T,np.eye(8))-np.kron(np.eye(8),U) for U in Us])
    s=np.linalg.svd(M,compute_uv=False); return int((s<1e-8).sum()), (64-len(s))
for nm,U in (('V*',Vst),('net',Unet),('probe',tick(lambda k: prod_order(k,(0,1,2)),lambda k: prod_order(k,(0,1,2),-1)))):
    print(nm,'complex joint commutant dim (1,2,6 k):',[comm_dim(U,n)[0] for n in (1,2,6)],' real (6 k):',comm_dim(U,6,real=True)[0] if nm!='net' else '-')
    OUT['commutant_'+nm]=[comm_dim(U,n)[0] for n in (1,2,6)]
# Does Vstar commute with specific right/left turns, any combination? commutator norms
for nm,Xs in (('L_a x 1',[np.kron(np.eye(2),L[a]) for a in range(3)]),('R_a x 1',[np.kron(np.eye(2),R[a]) for a in range(3)]),('L_a x tau_z',[np.kron(np.diag([1,-1]),L[a]) for a in range(3)]),('R_a x tau_z',[np.kron(np.diag([1,-1]),R[a]) for a in range(3)])):
    k=rng.uniform(-2,2,3); print(nm,[round(float(abs(X@Vst(k)-Vst(k)@X).max()),3) for X in Xs])
# the extra symmetry operators: S8 (T2), and what else: anticommutant-type: all X with X U(k) = U(k)^dag X? (T1) and = U(-k)X (inv)
ks=[rng.uniform(-2.5,2.5,3) for _ in range(5)]
for mode in ('inv','invT','T1','T2','Tanti','real','Kint','Kint_rev'):
    print('V*',mode,inter(Vst,mode,ks))
    OUT['V*_'+mode]=inter(Vst,mode,ks)[:1]
# the invariant subspace structure: eigenvectors degenerate at k=0 : spaces
# verify the net move identity: exp(i k E_a/2) = cos+ i sin E ; E_a = exp(pi/2 (L - R))
for a in range(3):
    print('E_a == exp(pi/2 (L_a - R_a))',abs(expm(np.pi/2*(L[a]-R[a]))-Ea[a]).max(), ' E_a commutes with L_a,R_a',abs(Ea[a]@L[a]-L[a]@Ea[a]).max(),abs(Ea[a]@R[a]-R[a]@Ea[a]).max())
# family: generator p iE - q L - r R ; backward rule 'mirror' B(k)=A(-k) and 'T2' B(k)=A(-k)^dag
def Fg(a,k,p,q,r): return expm(0.5*k*(p*1j*Ea[a]-q*L[a]-r*R[a]))
def Afun(k,p,q,r,order=(0,1,2)):
    M=np.eye(4,dtype=complex)
    for a in order: M=Fg(a,k[a],p,q,r)@M
    return M
fam=[]
def run_family(label,p,q,r):
    res={}
    for rule in ('mirror','T2'):
        if rule=='mirror': Bb=lambda k: Afun(-np.asarray(k),p,q,r)
        else: Bb=lambda k: Afun(-np.asarray(k),p,q,r).conj().T
        U=tick(lambda k: Afun(np.asarray(k),p,q,r),Bb)
        a=analyse(U,rng,full=False); res[rule]={x:a[x] for x in ('pair','even','n_linear','n_flat','six_at_c','iso_spread')}
    return res
print('--- beta family: generator cos(b) iE_a - sin(b) L_a')
for b in np.linspace(0,np.pi/2,7):
    res=run_family('b',np.cos(b),np.sin(b),0); print(round(b,3),res); OUT['beta_%.3f'%b]=res
print('--- products: generator p iE - q L - r R, p in {0,1}, q,r in {-1,0,1}')
for p in (0,1):
    for q in (-1,0,1):
        for r in (-1,0,1):
            if p==0 and q==0 and r==0: continue
            res=run_family('x',p,q,r)
            print((p,q,r),'mirror',res['mirror']['pair'],res['mirror']['n_linear'],res['mirror']['n_flat'],res['mirror']['six_at_c'],'| T2',res['T2']['pair'],res['T2']['n_linear'],res['T2']['n_flat'],res['T2']['six_at_c'],res['T2']['iso_spread'])
            OUT['pqr_%d_%d_%d'%(p,q,r)]=res
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
