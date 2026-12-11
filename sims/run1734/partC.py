import sys; sys.path.insert(0,"<local-path>")
from common import *
out=[]
def Vlinks(js):
    G=zeros(8,8)
    for j in js: G+=rho[j%30]*rho[j%30].T
    return (Cm*G).det()
bad=0; n=0
base={k:Vlinks(range(k)) for k in range(8,31)}
for k in range(8,31):
    for a in range(0,k):
        b=k-1-a
        v=Vlinks(range(-a,b+1)); n+=1
        if v!=base[k]: bad+=1
out.append(f"C1: windows -a..b, all a (a+b+1=k), k=8..30: {n} windows, mismatches with Vp_k: {bad}; Vp_11,20,28 = {base[11]},{base[20]},{base[28]}")
# zigzag order
z=[0]+[ (s if t%2==1 else 30-s) for t in range(1,30) for s in [ (t+1)//2 ] ]
out.append("zigzag order first 20: "+str(z[:20])+" last 5: "+str(z[25:]))
def mult(links):
    m=[0]*15
    for j in links: m[j%15]+=1
    return m
for k in (11,20,28):
    i=mult(range(k)); ii=mult(z[:k])
    out.append(f"k={k}: reading (i) window 0..k-1: multiplicities by line 0..14 {i}; reading (ii) zigzag first k of E38 = {sorted(z[:k])}: {ii}; Vp zigzag set = {Vlinks(z[:k])}")
print("\n".join(out)); open("<local-path>","w").write("\n".join(out))
