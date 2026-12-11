from lib35 import *
orb=orbA(); lines=orb[:15]
MAT=[r for r in RO if COPY.get(r) in LAB]
copyof=lambda r: LAB.index(COPY[r])+1
E=[tuple(1 if i==j else 0 for i in range(8)) for j in range(8)]
def supp(nodes): return [r for r in ROOTS if all(r[i]==0 for i in range(8) if (i+1) not in nodes)]
col=supp({1,3}); wk=supp({2}); cw=col+wk
# pairing profiles between split subsystems at 11, 20, 28 and colour/weak
SPL={11:lines[11:],20:lines[:5],28:lines[13:]}
for k,S in SPL.items():
    ins=roots_in_span(S); orth=roots_orth(S)
    for nm,Z in (("S",ins),("S-perp",orth)):
        for nn,N in (("colour A2",col),("weak A1",wk),("colour+weak",cw)):
            prof=Counter(ipn(a,b) for a in N for b in Z)
            print("k=%d %-6s vs %-12s pairing profile %s"%(k,nm,nn,dict(sorted(prof.items()))))
# complement of colour+weak vs S at 20
oc=set(roots_orth(cw)); ins20=set(roots_in_span(SPL[20])); orth20=set(roots_orth(SPL[20]))
print("k=20: |S cap orth(colour+weak)| =",len(ins20&oc)," |S-perp cap colour+weak| =",len(orth20&set(cw)))
# shifted windows: for each r in {4,5,2} (X-type windows of r consecutive lines starting at s) count copies
print("\nSHIFT SCAN: window of r consecutive lines starting at line s (s=0..14), r=2 (A2|E6), 4 (A4|A4), 5 (A5|A2A1); per copy (in S, in S-perp)")
res={}
for r in (2,4,5):
    for s in range(15):
        S=[lines[(s+j)%15] for j in range(r)]
        ins=set(roots_in_span(S)); orth=set(roots_orth(S))
        row=[]
        for a in (1,2,3,4):
            rs=[x for x in MAT if copyof(x)==a]
            row.append((sum(x in ins for x in rs),sum(x in orth for x in rs)))
        res[(r,s)]=row
        print("r=%d s=%2d:"%(r,s)," ".join("c%d(S%d,P%d)"%(a+1,row[a][0],row[a][1]) for a in range(4)))
# which (r,s) distinguish copies 1,2,3 pairwise (different (inS,inP) patterns)
print("\nshifts where copies 1,2,3 have pairwise different (inS,inP):")
for (r,s),row in res.items():
    if len({row[0],row[1],row[2]})==3: print("  r=%d s=%d"%(r,s),row)
print("shifts where copies 2 and 3 differ:",[(r,s) for (r,s),row in res.items() if row[1]!=row[2]])
json.dump({"%d_%d"%k:v for k,v in res.items()},open("partE.json","w"))
