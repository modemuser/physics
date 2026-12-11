from lib54 import *
rng=np.random.default_rng(7)
OUT={}
def Vst(k): return Rev@blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))@S8
# net
Unet=lambda k: Rev@D(np.asarray(k))@S8
r=analyse(Unet,rng); print('NET',r); OUT['net']=r
# T2 identity with X=S8
k=rng.uniform(-3,3,3)
print('S8 U(-k) S8 = U(k)^dag for V*:',abs(S8@Vst(-k)@S8-Vst(k).conj().T).max())
print('net: S8 U(k) S8 = U(k)^dag:',abs(S8@Unet(k)@S8-Unet(k).conj().T).max(),' T2 for net:',abs(S8@Unet(-k)@S8-Unet(k).conj().T).max())
# spectra of 021+,102+ vs V*
cl=lambda k: np.sort([0,np.pi,omnet(k),-omnet(k),*(lambda th:[th,-th,np.pi-th,-(np.pi-th)])(0.5*np.arccos(np.prod(np.cos(k))))])
for o in [(2,1,0),(0,2,1),(1,0,2)]:
    mx=0
    for _ in range(100):
        k=rng.uniform(-3,3,3)
        U=tick(lambda k: prod_order(k,(0,1,2)),lambda k: prod_order(k,o))(k)
        mx=max(mx,cmpset(phases(U),cl(k)))
    print('backward order',o,'spectrum vs V* closed form max dev',mx)
    OUT['spec_dev_%d%d%d'%o]=mx
# all six forward orders with the reversed-order same-k backward (B=A(-k)^dag), L and R
for G,gn in ((L,'L'),(R,'R')):
    for o in ORD:
        for s in (1,-1):
            Ufun=tick(lambda k,o=o,s=s,G=G: prod_order(k,o,s,G),lambda k,o=o,s=s,G=G: prod_order(k,o[::-1],s,G))
            r=analyse(Ufun,rng,full=False)
            print(gn,'fwd',o,'s',s,'(bwd reversed same k):',{k:r[k] for k in ('pair','even','n_linear','n_flat','six_at_c')})
            OUT['rev_%s_%d%d%d_%d'%(gn,*o,s)]={k:r[k] for k in ('pair','even','n_linear','n_flat','six_at_c')}
# backward = A_f(-k)^dagger for general forward moves: structural identity
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
