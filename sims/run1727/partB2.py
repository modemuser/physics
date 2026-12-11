import json, numpy as np, math
V=json.load(open('../run1722/vp660.json'))
ks=list(range(8,121)); lv=np.array([math.log(int(V[str(k)])) for k in ks])
MU=206.768283; TA=3477.2
D=lv[None,:]-lv[:,None]   # D[i,j]=ln(V_j/V_i)
iu=np.triu(np.ones_like(D,bool),1)
def count(mu,ta,wm,we):
    A=(np.abs(D-math.log(mu))<wm)&iu   # i<j  mid candidates
    B=(np.abs(D-math.log(ta))<we)&iu
    # triples i<j<l with A[i,j] and B[i,l]
    c=0
    for i in range(len(ks)):
        js=np.where(A[i])[0]; ls=np.where(B[i])[0]
        c+=sum(1 for j in js for l in ls if l>j)
    return c
wm,we=0.00506,0.000116
g=np.exp(np.linspace(math.log(0.7),math.log(1.4),41))
c=np.array([count(MU*a,TA*b,wm,we) for a in g for b in g])
print("joint window (mid<=5.05e-3, end<=1.15e-4) actual:",count(MU,TA,wm,we)," null grid 41x41 mean",c.mean(),"frac>0",np.mean(c>0),"frac with >=1:",np.mean(c>=1))
# same restricted to k<=30
ks30=[i for i,k in enumerate(ks) if k<=30]
def count30(mu,ta):
    n=0
    for i in ks30:
        for j in ks30:
            if j>i and abs(D[i,j]-math.log(mu))<wm:
                for l in ks30:
                    if l>j and abs(D[i,l]-math.log(ta))<we: n+=1
    return n
c30=np.array([count30(MU*a,TA*b) for a in g for b in g]); print("k<=30 null mean",c30.mean(),"frac>0",np.mean(c30>0))
