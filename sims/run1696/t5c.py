import itertools, numpy as np, json
G=list(itertools.permutations(range(4)))
def fix(p): return sum(1 for i in range(4) if p[i]==i)
def comp(p,q): return tuple(p[q[i]] for i in range(4))
def ctype(p):
    seen=set(); c=[]
    for i in range(4):
        if i in seen: continue
        l=0;j=i
        while j not in seen: seen.add(j); j=p[j]; l+=1
        c.append(l)
    return tuple(sorted(c))
# irreps characters by class: (1111),(211),(22),(31),(4)
cls=[(1,1,1,1),(1,1,2),(2,2),(1,3),(4,)]
tab={'A1':[1,1,1,1,1],'A2':[1,-1,1,1,-1],'E':[2,0,2,-1,0],'T1':[3,1,-1,0,-1],'T2':[3,-1,-1,0,1]}
size={cls[0]:1,cls[1]:6,cls[2]:3,cls[3]:8,cls[4]:6}
def decomp(chi):
    out={}
    for nm,t in tab.items():
        v=sum(size[c]*chi[c]*t[i] for i,c in enumerate(cls))/24; out[nm]=round(v,6)
    return out
def charfun(f): 
    d={}
    for p in G: d[ctype(p)]=f(p)
    return d
perm=charfun(fix)
sym2=charfun(lambda p:(fix(p)**2+fix(comp(p,p)))/2)
lam2=charfun(lambda p:(fix(p)**2-fix(comp(p,p)))/2)
sym2tl={c:sym2[c]-1 for c in sym2}
R={'perm rep (4 links)':decomp(perm),'Lambda^2 (Im rho: v_L + v_R, 6)':decomp(lam2),'Sym^2 (Re rho, 10)':decomp(sym2),'Sym^2 minus trace (t_ab and the pair/diagonal parts, 9)':decomp(sym2tl)}
# six pair labels (pairs of links) = permutation rep on 2-subsets
pairs=list(itertools.combinations(range(4),2))
def fixp(p): return sum(1 for (i,j) in pairs if tuple(sorted((p[i],p[j])))==(i,j))
R['six pair labels (run 1677 pair counts; also Re rho_ij off-diagonal)']=decomp(charfun(fixp))
for k,v in R.items(): print(k,v)
json.dump(R,open('res5c.json','w'),indent=1)
