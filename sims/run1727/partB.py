import json, numpy as np, math
V=json.load(open('../run1722/vp660.json'))
ks=list(range(8,121)); vp={k:int(V[str(k)]) for k in ks}
MU=206.768283; TA=3477.2
def scan(mu,ta,w,kmin=8):
    hits=[]
    K=[k for k in ks if k>=kmin]
    for k1 in K:
        a=[k for k in K if k>k1 and abs(vp[k]/vp[k1]/mu-1)<w]
        b=[k for k in K if k>k1 and abs(vp[k]/vp[k1]/ta-1)<w]
        for k2 in a:
            for k3 in b:
                if k3>k2: hits.append((k1,k2,k3,vp[k2]/vp[k1]/mu-1,vp[k3]/vp[k1]/ta-1))
    return hits
print("n values",len(ks),"triples C(113,3)=",math.comb(113,3),"k>=9:",math.comb(112,3))
for w in (0.001,0.005,0.01):
    h=scan(MU,TA,w); print(f"w={w}: {len(h)} triples (k from 8)")
    h2=sorted(h,key=lambda t:max(abs(t[3]),abs(t[4])))
    for t in h2[:12]: print("   ",t[:3],f"mid {t[3]:+.5f} end {t[4]:+.5f}")
    if w==0.005 or w==0.01:
        print("   with k1>=9:",len(scan(MU,TA,w,9)))
# (11,20,28) own
print("(11,20,28):",vp[20]/vp[11]/MU-1,vp[28]/vp[11]/TA-1)
# null grid
g=np.exp(np.linspace(math.log(0.7),math.log(1.4),21))
res={}
for w in (0.001,0.005,0.01):
    cnt=[]
    for s1 in g:
        for s2 in g: cnt.append(len(scan(MU*s1,TA*s2,w)))
    cnt=np.array(cnt); res[w]=cnt
    print(f"null w={w}: mean {cnt.mean():.2f} median {np.median(cnt)} max {cnt.max()} frac>0 {np.mean(cnt>0):.3f}; actual at guide {len(scan(MU,TA,w))}; frac of null >= actual {np.mean(cnt>=len(scan(MU,TA,w))):.3f}")
# residue-class family
R=[k for k in ks if k%15 in (11,5,13)]
fam=[]
for k1 in [k for k in R if k%15==11]:
  for k2 in [k for k in R if k%15==5]:
    for k3 in [k for k in R if k%15==13]:
      if k1<k2<k3: fam.append((k1,k2,k3,vp[k2]/vp[k1]/MU-1,vp[k3]/vp[k1]/TA-1))
fam.sort(key=lambda t:max(abs(t[3]),abs(t[4])))
print("residue family count",len(fam))
for t in fam[:12]: print("  ",t[:3],f"mid {t[3]:+.5f} end {t[4]:+.5f}")
# strict one day on: 11+15j,20+15j',28+15j''
print("one day on:", [(t[:3],round(t[3],4),round(t[4],4)) for t in fam if t[0]<=26 and t[1]<=35 and t[2]<=43][:10])
