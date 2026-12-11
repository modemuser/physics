import numpy as np
exec(open('c1.py').read().split("h=30")[0])
guide={"Z/W":91.1876/80.377,"t/H":172.5/125.25,"H/Z":125.25/91.1876,"t/W":172.5/80.377,"t/Z":172.5/91.1876,"H/W":125.25/80.377,"tau/mu":16.817,"mu/e":206.768,"tau/e":3477.2}
cands={"principal 2pi/30":2*np.pi/30*np.ones(8),"principal 2pi/24":2*np.pi/24*np.ones(8),"principal pi/30":np.pi/30*np.ones(8)}
for i in range(8):
    x=np.zeros(8); x[i]=2*np.pi/30; cands["coweight %d"%(i+1)]=x
def hits(x,tol=0.01):
    m,mf,th=mus(x); v=np.r_[m,mf]; h=[]
    for i in range(9):
        for j in range(9):
            if v[i]>v[j] and v[j]>1e-9:
                r=v[i]/v[j]
                for n,g in guide.items():
                    if abs(r/g-1)<tol: h.append((n,i,j,round(r,4)))
    return h
tot=0
for n,x in cands.items():
    h=hits(x); tot+=len(h); print(n,len(h),h)
print("total hits over 11 fixed candidates (tol 1%):",tot)
rng=np.random.default_rng(7); null=[]
for _ in range(300):
    x=rng.uniform(0.02,0.6,8)*rng.choice([0.2,1],8); null.append(len(hits(x)))
print("null: random xi (300), mean hits per xi %.3f, so expected over 11 candidates %.2f"%(np.mean(null),11*np.mean(null)))
# largest guide ratio reachable? max over random xi of orbit mu ratios
mx=0
for _ in range(2000):
    x=rng.uniform(0.0,1.5,8); m,mf,th=mus(x); mx=max(mx,m.max()/max(m.min(),1e-9))
print("max orbit mu ratio found over 2000 random xi in [0,1.5]^8: %.1f (lepton needs 206.8, 3477)"%mx)
