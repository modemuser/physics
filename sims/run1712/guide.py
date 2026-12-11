import json, math, itertools
from fractions import Fraction as Fr
B=json.load(open("partB.json"))
G=[("m_mu/m_e",206.768),("m_tau/m_e",3477.2),("m_tau/m_mu",16.817)]
TOL=0.02; TOLQ=0.01
def triples():
    for name in ("9S","13S","18S","25S","38S","38W"):
        for k in ("all16","quarks12","leptons4"):
            yield name,"B1 detS "+k,[Fr(B[name]["%d.%s"%(c,k)]["detS"]) for c in range(3)]
            yield name,"B3 pdet "+k,[Fr(B[name]["%d.%s"%(c,k)]["pdet"]) for c in range(3)]
        for m in ("u","d","u^c","d^c","nu","e","e^c","nu^c"):
            yield name,"B4 member "+m,[Fr(B[name]["%d.m.%s"%(c,m)]["det"]) for c in range(3)]
ntrip=0; ndeg=0; nratio=0; hits=[]; allr=[]; qhits=[]; nq=0; maxratio=[]
for name,var,v in triples():
    for ex in (1,0.5):
        ntrip+=1
        if any(x<=0 for x in v): ndeg+=1; continue
        vv=sorted(float(x)**ex for x in v)
        if vv[2]/vv[0]<1+1e-9: ndeg+=1; continue
        rs=[("max/min",vv[2]/vv[0]),("max/mid",vv[2]/vv[1]),("mid/min",vv[1]/vv[0])]
        maxratio.append((vv[2]/vv[0],name,var,ex))
        for lab,r in rs:
            if r<1+1e-9: continue
            nratio+=1
            for gn,g in G:
                if abs(r/g-1)<=TOL: hits.append((name,var,ex,lab,r,gn,g))
        Q=sum(vv)/sum(math.sqrt(x) for x in vv)**2; nq+=1
        if abs(Q-2/3)<=TOLQ: qhits.append((name,var,ex,Q))
        allr.append(( name,var,ex,vv[2]/vv[0],Q))
print("triples",ntrip,"degenerate/zero",ndeg,"nondegenerate",ntrip-ndeg,"ratios compared",nratio)
p=2*TOL/math.log(5000)
print("chance per (ratio,guide) %.4f ; expected chance hits %.2f"%(p, nratio*3*p))
print("Q: compared",nq,"hits",len(qhits)," chance per triple approx",0.02/ (1-1/3), "-> expected",nq*0.02/(0.667))
print("HITS:")
for h in hits: print(h)
print("Q HITS:", qhits)
maxratio.sort(reverse=True)
print("largest max/min spreads:"); 
for m in maxratio[:12]: print(m)
print("fraction of nondeg triples with spread>10:",sum(1 for m in maxratio if m[0]>10),"/",len(maxratio),"; >100:",sum(1 for m in maxratio if m[0]>100))
print("Q range", min(a[4] for a in allr), max(a[4] for a in allr))
for a in allr:
    if abs(a[4]-2/3)<0.05: print("near Q",a)
