import sys; sys.path.insert(0,"<local-path>")
from l12 import *
import itertools
A=json.load(open("partA.json")); B=json.load(open("partB.json"))
E61=json.load(open("<local-path>"))
Cinv=Cm8.inv()
def pdv(rs,F):
    Rm=sp.Matrix([list(r) for r in rs]); return pdet(F*(Rm.T*Rm))
vol={}   # vol[rung][set] = [pdet copies 0..3], rank
for n in ("9S","13S","18S","25S","38S","38W"): 
    vol[n]={s:[Fr_ for Fr_ in [sp.Rational(B[n]["%d.%s"%(c,s)]["pdet"]) for c in range(4)]] for s in ("all16","quarks12","leptons4")}
for n in ("S8","S18","S10"):
    F=sp.Matrix(8,8,lambda i,j: sp.Rational(E61[n][i][j]))
    vol["E61_"+n]={}
    for s in ("all16","quarks12","leptons4"):
        vals=[]
        for c in range(4):
            R16=[r for r in MATTER if ci(r)==c]; rs=R16 if s=="all16" else ([r for r in R16 if isq(r)] if s=="quarks12" else [r for r in R16 if not isq(r)])
            vals.append(pdv(rs,F)[1])
        vol["E61_"+n][s]=vals
    print(n,{s:[float(v) for v in vol["E61_"+n][s]] for s in vol["E61_"+n]})
five=["9S","13S","18S","25S","38S"]
pairs=list(itertools.combinations(five,2))+[("E61_S8","E61_S18")]
G=[("m_mu/m_e",206.768),("m_tau/m_e",3477.2),("m_tau/m_mu",16.817)]
ntrip=nd=nr=0; hits=[]; qh=[]; spreads=[]
for a,b in pairs:
    for s in ("all16","quarks12","leptons4"):
        for op in ("product","ratio"):
            for ex in (1,0.5):
                v=[ (float(vol[a][s][c]*vol[b][s][c]) if op=="product" else float(vol[a][s][c]/vol[b][s][c])) **ex for c in range(3)]
                ntrip+=1
                vv=sorted(v)
                if vv[0]<=0 or vv[2]/vv[0]<1+1e-9: nd+=1; continue
                spreads.append((vv[2]/vv[0],a,b,s,op,ex,[round(x,5) for x in v]))
                for lab,r in (("max/min",vv[2]/vv[0]),("max/mid",vv[2]/vv[1]),("mid/min",vv[1]/vv[0])):
                    if r<1+1e-9: continue
                    nr+=1
                    for gn,gv in G:
                        if abs(r/gv-1)<=0.02: hits.append((a,b,s,op,ex,lab,r,gn))
                Q=sum(vv)/sum(math.sqrt(x) for x in vv)**2
                if abs(Q-2/3)<=0.01: qh.append((a,b,s,op,ex,Q))
print("triples",ntrip,"degenerate",nd,"nondeg",ntrip-nd,"ratios",nr,"expected chance hits %.2f"%(nr*3*0.0047))
print("HITS",hits); print("Q hits",qh)
spreads.sort(reverse=True)
for s in spreads[:10]: print(s)
print(">10:",sum(1 for s in spreads if s[0]>10),">100:",sum(1 for s in spreads if s[0]>100),"of",len(spreads))
# the highlighted pairs, all 4 copies
for a,b in (("18S","25S"),("13S","25S"),("E61_S8","E61_S18")):
    for s in ("all16","quarks12","leptons4"):
        print(a,b,s,"product copies1-4:",["%.5g"%float(vol[a][s][c]*vol[b][s][c]) for c in range(4)],"ratio a/b:",["%.5g"%float(vol[a][s][c]/vol[b][s][c]) for c in range(4)])
