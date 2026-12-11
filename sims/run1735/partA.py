from lib35 import *
out={}
def split_data(vecs):
    ins=roots_in_span(vecs); orth=roots_orth(vecs)
    return ins,orth
rows=[]
for conv,orb in (("A",orbA()),("B",orbB())):
    # sanity: 30-orbit, rho_{k+15}=-rho_k
    assert all(orb[k+15]==tuple(-x for x in orb[k]) for k in range(15))
    assert all(v in RIDX for v in orb)
    lines=orb[:15]
    cache={}
    for k in range(8,31):
        r=k%15; n=k//15
        X=lines[:r]; Y=lines[r:]
        res={"k":k,"r":r,"n":n}
        for nm,vecs in (("X",X),("Y",Y)):
            key=(nm,r)
            if key not in cache:
                rk=rank(vecs)
                ins=roots_in_span(vecs); orth=roots_orth(vecs)
                rkorth=rank(orth) if orth else 0
                rkins=rank(ins) if ins else 0
                union=ins+orth
                rku=rank(union) if union else 0
                cache[key]=dict(nlines=len(vecs),rank=rk,span_roots=len(ins),span_type=systype(ins),orth_roots=len(orth),orth_type=systype(orth),rk_orth=rkorth,rk_union=rku,total=len(ins)+len(orth))
            res[nm]=cache[key]
        rows.append((conv,res))
json.dump([(c,r) for c,r in rows],open("partA.json","w"),indent=1)
for conv in "AB":
    print("== convention",conv)
    print("k  r n | X=lines0..r-1: nl rk spanroots type | orth type (roots) rk_union | Y=lines r..14: nl rk type | orth type (roots) rk_union")
    for c,r in rows:
        if c!=conv: continue
        X,Y=r["X"],r["Y"]
        f=lambda D:"%d rk%d [%s %d] | [%s %d] union_rk %d max=%s"%(D["nlines"],D["rank"],D["span_type"],D["span_roots"],D["orth_type"],D["orth_roots"],D["rk_union"],"YES" if (D["rk_union"]==8 and D["nlines"]>0 and D["orth_roots"]>0 and D["span_roots"]>0) else "no")
        print("k=%2d r=%2d n=%d  X: %s   ||  Y: %s"%(r["k"],r["r"],r["n"],f(X),f(Y)))
