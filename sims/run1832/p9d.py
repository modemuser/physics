exec(open('p9.py').read().split("out={}")[0])
rng=np.random.default_rng(2)
BASm=np.array(BAS)           # 6 x 5 x 10
def stats(complex_,N=20000,fam=(0,1,2,3,4,5)):
    mx=np.zeros(4); arg=[None]*4; Ms=[]
    for t in range(N):
        p=rng.normal(size=6)+(1j*rng.normal(size=6) if complex_ else 0)
        M=np.tensordot(p,BASm,axes=1); s=np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
        r=s[:-1]/np.maximum(s[1:],1e-300)
        for i in range(4):
            if r[i]>mx[i]: mx[i]=r[i]
    return mx
print('real  amplitudes+D, max neighbour ratios s0/s1,s1/s2,s2/s3,s3/s4:',stats(False))
print('complex amplitudes+D, max neighbour ratios:',stats(True))
# top/ (second distinct) in the real case
best=0
for t in range(20000):
    p=rng.normal(size=6); M=np.tensordot(p,BASm,axes=1); s=np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
    best=max(best,s[0]/s[2])
print('real: max (top pair)/(second pair)',best)
