from lib35 import *
orb=orbB(); lines=orb[:15]
SPLITS={11:("Y",11),20:("X",5),28:("Y",13)}
def vecs_of(k):
    nm,r=SPLITS[k]; return lines[:r] if nm=="X" else lines[r:]
NAMEOF={}
# member / copy labels for the 64 matter roots
MAT=[r for r in RO if COPY.get(r) in LAB]
assert len(MAT)==64
copyof=lambda r: LAB.index(COPY[r])+1
mem=lambda r: MEMBER(r)
res={}
for k in (11,20,28):
    S=vecs_of(k)
    ins=roots_in_span(S); orth=roots_orth(S)
    ci=[Comp(c) for c in components(ins)]; co=[Comp(c) for c in components(orth)]
    allc=ci+co
    insS=set(ins); orS=set(orth)
    cls={}
    for r in ROOTS:
        if r in insS: cls[r]=("S",)+tuple(("adj",) for _ in [0])
        elif r in orS: cls[r]=("P",)
        else:
            key=[]
            for c in allc:
                lab=c.label(r); dom=c.dominant(lab)
                key.append((c.type,dom,c.dim(dom)))
            cls[r]=("M",tuple(key))
    # irreps: group mixed by dominant tuple; note labels by conjugation: group by key
    groups=Counter(cls[r] for r in ROOTS)
    print("=== k=%d  S=%s (%d roots) comps %s | S-perp=%s (%d) comps %s"%(k,systype(ins),len(ins),[c.type for c in ci],systype(orth),len(orth),[c.type for c in co]))
    # name classes by dimension tuple & conj pairing
    names={}
    mixed=[g for g in groups if g[0]=="M"]
    # signature of class: tuple of dims over comps with nontrivial dim>1
    def sig(g): return tuple(d for (_,_,d) in g[1])
    # dominant-weight orbit count: roots in class
    print(" roots in S: %d, in S-perp: %d, mixed: %d"%(len(ins),len(orth),sum(groups[g] for g in mixed)))
    # pair conj: class of -r
    byname=defaultdict(list)
    for r in ROOTS:
        if cls[r][0]=="M":
            nr=tuple(-x for x in r); byname[cls[r]].append(r)
    for g in sorted(mixed,key=lambda g:(-groups[g],str(g))):
        # conj class
        r0=byname[g][0]; cg=cls[tuple(-x for x in r0)]
        print("  class dims %s labels %s : %d roots   (conj class dims %s)"%(sig(g),[x[1] for x in g[1]],groups[g],sig(cg)))
    # check mixed irreps: root count equals dim of irrep (dims product) (no zero weights expected)
    for g in mixed:
        d=1
        for x in g[1]: d*=x[2]
        assert d>=groups[g], (g,d)
        if d!=groups[g]: print("   NOTE dim %d != roots %d for %s"%(d,groups[g],g))
    # matter table
    tab=defaultdict(lambda:defaultdict(list))
    cid={}
    for i,g in enumerate(sorted(mixed,key=lambda g:(-groups[g],str(g)))): cid[g]=i
    def cname(r):
        c=cls[r]
        if c[0]=="S": return "S"
        if c[0]=="P": return "P"
        return "M%d(%s)"%(cid[c],"x".join(str(d) for d in sig(c)))
    print(" matter roots by copy x class:")
    M=defaultdict(Counter)
    for r in MAT: M[copyof(r)][cname(r)]+=1
    for a in (1,2,3,4): print("  copy %d:"%a,dict(M[a]))
    print(" member by copy -> class:")
    for a in (1,2,3,4):
        print("  copy %d: "%a+"; ".join("%s:%s"%(mem(r),cname(r)) for r in sorted([x for x in MAT if copyof(x)==a],key=lambda r:mem(r))))
    res[k]=dict(M={a:dict(M[a]) for a in M})
json.dump(res,open("partB_convB.json","w"),indent=1,default=str)
