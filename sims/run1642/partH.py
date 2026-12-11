import numpy as np, sympy as sp, itertools, json
from math import log
x=sp.symbols('x')
def edges(N):
    E=[(1,3),(2,4)]+[(i,i+1) for i in range(3,N)]
    return E
def comp_type(nodes,E):
    nodes=set(nodes); adj={n:[m for a,b in E for (p,m) in ((a,b),(b,a)) if p==n and m in nodes] for n in nodes}
    seen=set(); types=[]
    for n in nodes:
        if n in seen: continue
        comp=[];st=[n]
        while st:
            u=st.pop()
            if u in seen: continue
            seen.add(u); comp.append(u); st+=adj[u]
        k=len(comp); deg=[len(adj[u]) for u in comp]
        if max(deg+[0])<=2: types.append(('A',k)); continue
        if max(deg)>3 or deg.count(3)>1: return None
        b=[u for u in comp if len(adj[u])==3][0]
        arms=[]
        for s in adj[b]:
            L=1;prev=b;cur=s
            while True:
                nxt=[v for v in adj[cur] if v!=prev]
                if not nxt: break
                prev,cur=cur,nxt[0]; L+=1
            arms.append(L)
        arms=sorted(arms)
        if arms[0]==1 and arms[1]==1: types.append(('D',k))
        elif arms==[1,2,2]: types.append(('E',6))
        elif arms==[1,2,3]: types.append(('E',7))
        elif arms==[1,2,4]: types.append(('E',8))
        else: return None
    return types
DEG={('E',6):[2,5,6,8,9,12],('E',7):[2,6,8,10,12,14,18],('E',8):[2,8,12,14,18,20,24,30]}
def degrees(t):
    if t[0]=='A': return list(range(2,t[1]+2))
    if t[0]=='D': return list(range(2,2*t[1]-1,2))+[t[1]]
    return DEG[t]
def Wpoly(types,y):
    r=1
    for t in types:
        for d in degrees(t): r*=sum(y**i for i in range(d))
    return r
def series(N,L):
    E=edges(N); g=0
    for k in range(N+1):
        for T in itertools.combinations(range(1,N+1),k):
            ty=comp_type(T,E) if T else []
            if ty is None: continue
            g+=sp.Integer(-1)**k/sp.sympify(Wpoly(ty,1/x))
    g=sp.cancel(sp.together(g))
    num,den=sp.fraction(g)       # W(x)=1/g = den/num
    num=sp.Poly(num,x); den=sp.Poly(den,x)
    # series coefficients of den/num
    a=[int(c) for c in reversed(den.all_coeffs())]; b=[int(c) for c in reversed(num.all_coeffs())]
    assert b[0]!=0
    c=[]
    for n in range(L+1):
        s=(a[n] if n<len(a) else 0)-sum(b[k]*c[n-k] for k in range(1,min(n,len(b)-1)+1))
        assert s%b[0]==0; c.append(s//b[0])
    roots=list(np.roots([float(c) for c in sp.Poly(num,x).all_coeffs()]))
    pos=sorted([r.real for r in roots if abs(r.imag)<1e-9 and r.real>1e-9])
    return c,pos,sp.factor(num)
OUT={}
for N,L in ((8,40),(9,60),(10,400),(11,400),(12,400)):
    c,pos,numf=series(N,L)
    gr=1/pos[0] if pos else None
    ratios=[c[i+1]/c[i] for i in range(len(c)-1)]
    print("W(E%d): total at L=40: %d; smallest positive zero of denominator %s -> growth rate %s"%(N,sum(c[:41]),pos[:2],gr))
    print("  counts L=0..12:",c[:13]); 
    if N>=10:
        print("  ratio c(L+1)/c(L) at L=20,50,100,200,300,399:",[round(ratios[i],5) for i in (20,50,100,200,300,399)])
        loc=[log(c[2*L0]/c[L0])/log(2) for L0 in (10,25,50,100,199)]
        print("  local power exponent d ln c/d ln L at L=10,25,50,100,200 (between L and 2L):",[round(v,2) for v in loc])
    OUT['E%d'%N]={'counts':[int(v) for v in c[:61]],'growth_rate':gr,'ratios_tail':ratios[-5:]}
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
