import sys; sys.path.insert(0,'.')
from lib import *
import json
Ks=(11,20,28)
TB=[MAT[CI==a].sum(0)/16 for a in range(4)]
H=ORB.sum(1)
res={}
def koide_mid(a,b):
    from scipy.optimize import brentq
    Q=lambda x:(a+x+b)/(math.sqrt(a)+math.sqrt(x)+math.sqrt(b))**2-2/3
    try: return brentq(Q,a*1.0001,b*0.9999)
    except Exception: return float('nan')
def report(name,v):
    # v: dict k->value
    a,b,c=v[11],v[20],v[28]
    if a<=0 or b<=0 or c<=0: print(f"{name:28s} values {a:.6g} {b:.6g} {c:.6g}  (nonpositive)"); res[name]=(a,b,c); return
    km=koide_mid(a,c)
    print(f"{name:28s} V11={a:.6g} V20={b:.6g} V28={c:.6g} | mid {b/a:.5g} ({b/a/MU-1:+.4f}) end {c/a:.5g} ({c/a/TA-1:+.4f}) | Koide mid {km:.6g} ratio {km/a:.5g}; V20 vs Koide mid {b/km-1:+.5f}")
    res[name]=(a,b,c,b/a,c/a,b/km-1)
def weighted(w):
    return {k:vol(ORB[:k],w[:k]) for k in Ks}
report("unit weights",weighted(np.ones(30)))
# (i)
a=ORB@C@ORB[0]
report("w=|height|",weighted(np.abs(H).astype(float)))
report("w=|a_j|",weighted(np.abs(a).astype(float)))
report("w=2+a_j",weighted((2+a).astype(float)))
for m in (1,7,11,13,17,19,23,29):
    for nm,f in (("cos",np.cos),("sin",np.sin)):
        w=1+f(2*np.pi*np.arange(30)*m/30)
        report(f"w=1+{nm}(2pi j {m}/30)",weighted(w))
# (ii)
for A in range(4):
    p=ORB@C@TB[A]
    report(f"copy{A+1} w=p^2",weighted(p**2)); report(f"copy{A+1} w=|p|",weighted(np.abs(p)))
    S=MAT[CI==A]; w=((S@C@ORB.T)**2).sum(0).astype(float)
    report(f"copy{A+1} w=frame sum",weighted(w))
# (iii) bases counts by deletion identity (exact)
def V_of(idx): 
    idx=list(idx); return vol_exact(ORB[idx]) if len(idx)>=8 else 0
def count_containing(window,S):
    S=list(S); tot=0
    for r in range(len(S)+1):
        for sub in itertools.combinations(S,r):
            tot+=(-1)**r*V_of([j for j in window if j not in sub])
    return tot
def count_avoid(window,S): return V_of([j for j in window if j not in S])
cnt={}
for k in Ks:
    w0=list(range(k)); w1=[29]+list(range(k-1))
    cnt[k]=(count_containing(w0,[0,1]),count_avoid(w0,[0,1]),count_containing(w1,[29,0,1]),count_avoid(w1,[29,0,1]))
for i,nm in enumerate(("window0 containing {0,1}","window0 avoiding {0,1}","window-1 containing {29,0,1}","window-1 avoiding {29,0,1}")):
    report("bases: "+nm,{k:float(cnt[k][i]) for k in Ks})
# (iv) positive links only
pos=[j for j in range(30) if H[j]>0]
report("positive links only",{k:float(V_of([j for j in range(k) if H[j]>0])) for k in Ks})
print("positive-link counts per k:",{k:len([j for j in range(k) if H[j]>0]) for k in Ks})
json.dump({k:[float(x) for x in v] for k,v in res.items()},open("partC.json","w"))
