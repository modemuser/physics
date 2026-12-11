from lib90 import *
out={}
Rev2=np.kron(Rev,Rev)
def Vblk(k):  # V* without Rev and S8: blk(A,B)
    return blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))
def moving_slopes(ph,K):
    # phases near 0 mod pi are frozen/slow; report distinct |phase|/K of moving ones (|phase| between 0.2K and 0.8K ... c=K/2)
    a=np.abs(fold(ph)); a=np.minimum(a,np.pi-a)  # modulo pi
    return a/K
def classify(ph,K):
    a=np.abs(ph); res={}
    # speeds: s=|folded phase mod... | / K ; keep raw phases in (-pi,pi]
    sp=np.abs(ph)/K
    return sp
S8=np.ones((8,8))/4-np.eye(8)
S64=np.ones((64,64))/32-np.eye(64)
Sb,Ab=sym_basis(8)
cands={}
def hist(sp,tol=0.02):
    # histogram of |phase|/K and of (pi-|phase|)/K, small ones
    d={}
    for s in sp:
        key=round(s/ tol)*tol
        d[round(key,3)]=d.get(round(key,3),0)+1
    return d
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('123',[1,2,3])]:
    n=u_unit(n)
    for K in [0.05,0.2]:
        k=K*n/2
        r={}
        # A rigid net pair
        Un=Unet(k); Ar=np.kron(Un,Un)
        # B pair net q=64 with mean hop: D2 = D(k) x D(k)
        D2=np.kron(D(k),D(k))
        B64=Rev2@D2@S64
        # exact check cos omega = cos^2 omega_s(K/2)  (net links)
        ph=np.angle(np.linalg.eigvals(B64)); mv=ph[np.argmax(np.abs(ph)*(np.abs(ph)<2.5))]
        r['net_pair64_moving_phase']=float(max(abs(ph)[abs(ph)<2.5])); r['net_pair64_theory']=float(np.arccos(np.cos(omnet(k))**2))
        r['net_rigid_moving']=float(2*omnet(k))
        # sym restriction of S64 (reflection about uniform vector) and flat q=36
        U=Rev2@D2
        Bs=Sb.T@(U@S64)@Sb   # Sym-> Sym, 36x36 (Rev2,D2,S64 preserve Sym)
        u36=np.ones(36)/6; Sflat=2*np.outer(u36,u36)-np.eye(36)
        Bsf=(Sb.T@U@Sb)@Sflat
        Ba=Ab.T@(U@S64)@Ab   # Alt: S64 = -1 there
        # Alt with q=28 flat reflection
        u28=np.ones(28)/np.sqrt(28); Sa=2*np.outer(u28,u28)-np.eye(28); Baf=(Ab.T@U@Ab)@Sa
        for nm,M in [('sym36_restrict64',Bs),('sym36_flat',Bsf),('alt28_restrict64',Ba),('alt28_flat',Baf)]:
            ph=np.angle(np.linalg.eigvals(M)); mov=sorted(set(np.round(np.abs(ph[(np.abs(ph)>0.2*K)&(np.abs(ph)<2.5)])/K,4)))
            r[nm+'_moving_speeds_phase_over_K']=mov[:8]
        # V*-turn pair rules: Rev2 blk x blk with S64 / sym / S8xS8
        T2=np.kron(Vblk(k),Vblk(k))
        for nm,S in [('Vstar_pair_S64',S64),('Vstar_rigid_S8xS8',np.kron(S8,S8))]:
            M=Rev2@T2@S
            ph=np.angle(np.linalg.eigvals(M))
            sp=np.abs(ph)/K
            mv=ph[(np.abs(ph)>0.1*K)&(np.abs(ph)<np.pi-0.1*K)]
            # classify speeds in units of K (c = 0.5)
            r[nm+'_phase_over_K_histogram']=hist(np.abs(mv)/K,0.05)
            r[nm+'_n_at_c']=int(np.sum(np.abs(np.abs(mv)/K-0.5)<0.02))
        # Vstar pair with S64 restricted to Sym and Alt
        for nm,Bm in [('sym',Sb),('alt',Ab)]:
            M=Bm.T@(Rev2@T2@S64)@Bm
            ph=np.angle(np.linalg.eigvals(M)); mv=ph[(np.abs(ph)>0.1*K)&(np.abs(ph)<np.pi-0.1*K)]
            r['Vstar_pair_S64_'+nm+'_hist']=hist(np.abs(mv)/K,0.05); r['Vstar_pair_S64_'+nm+'_n_at_c']=int(np.sum(np.abs(np.abs(mv)/K-0.5)<0.02))
        out['%s_K%g'%(name,K)]=r
        print(name,K,json.dumps(r,default=float)[:1500])
json.dump(out,open('res1.json','w'),indent=1,default=float)
