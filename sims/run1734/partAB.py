import sys; sys.path.insert(0,"<local-path>")
from common import *
from collections import defaultdict
RV=[Matrix(v) for v in ROOTS]
def roots_in_span(vs):
    M=Matrix.hstack(*vs); rk=M.rank()
    return [i for i,v in enumerate(RV) if Matrix.hstack(M,v).rank()==rk], rk
def rootsys_name(idx):
    # components by connectedness of the nonorthogonal graph on the roots, with counts
    n=len(idx)
    if n==0: return []
    # identify by size & rank of components
    rs=[RV[i] for i in idx]
    seen=set(); comps=[]
    for i in range(n):
        if i in seen: continue
        st=[i]; seen.add(i); comp=[i]
        while st:
            a=st.pop()
            for b in range(n):
                if b not in seen and ip(rs[a],rs[b])!=0:
                    seen.add(b); st.append(b); comp.append(b)
        comps.append(comp)
    out=[]
    for comp in comps:
        M=Matrix.hstack(*[rs[i] for i in comp]); rk=M.rank(); out.append((rk,len(comp)))
    return sorted(out)
def ident(rk,nr):
    tab={(1,2):"A1",(2,6):"A2",(3,12):"A3",(3,6):"A1^3?",(4,20):"A4",(4,24):"D4",(5,30):"A5",(5,40):"D5",(6,72):"E6",(6,42):"A6",(7,126):"E7",(7,84):"D7",(8,240):"E8",(2,4):"A1xA1",(4,12):"A2xA2?/A3+A1", (4,14):"A3xA1+?",(3,8):"A2xA1",(4,8):"A1^4",(4,10):"A2xA1xA1? "}
    return tab.get((rk,nr),f"rank{rk}/{nr}roots")
def anatomy(r,out):
    T=Tr(r)
    out.append(f"\n=== class r={r}: T_r = {T.tolist()}")
    ev=T.eigenvects()
    out.append("charpoly "+str(sp.factor(T.charpoly().as_expr())))
    links=[rho[j] for j in range(r)]
    idx,rk=roots_in_span(links)
    out.append(f"first {r} links: rank {rk}, roots in real span {len(idx)}: {[ident(a,b) for a,b in rootsys_name(idx)]}; Gram det of links under C = {Matrix(r,r,lambda i,j:ip(rho[i],rho[j])).det() if rk==r else 'rank-deficient'}")
    Ai=Aop.inv()
    for val,mult,vecs in sorted(ev,key=lambda t:t[0]):
        ws=[sum((x[j]*rho[j] for j in range(r)),zeros(8,1)) for x in vecs]
        us=[Ai*w for w in ws]
        M=Matrix.hstack(*ws); 
        idxw,rkw=roots_in_span(ws)
        names=[ident(a,b) for a,b in rootsys_name(idxw)]
        out.append(f" mu={val} (side lambda={Rational(val,15)}) mult {mult}: x-vectors {[list(x.T) for x in vecs]}")
        out.append(f"    w=sum x rho: {[list(w.T) for w in ws]} norms C: {[ip(w,w) for w in ws]}; rank {rkw}; E8 roots in the eigenspace span: {len(idxw)} -> {names}")
        out.append(f"    u=A^-1 w: {[list(u.T) for u in us]} rank {Matrix.hstack(*us).rank()}")
        # is any x-vector (integer) giving w a root?
    # zero / unit spaces by orthogonality
    # zero space: vectors orthogonal to links 0..r-1 under C
    if r<8: pass
out=[]
for r in (5,11,13): anatomy(r,out)
# the zero space for r=5: complement of the A5
K=Matrix([list((rho[j].T*Cm)) for j in range(5)]).nullspace()
idk,rkk=roots_in_span(K)
out.append(f"\nC-orthogonal complement of links 0..4: dim {len(K)}, roots in it {len(idk)}: {[ident(a,b) for a,b in rootsys_name(idk)]}")
# unit space r=11: A-orthogonal complement of lines 11..14: vectors u with <rho_j,u>=0 j=11..14 -> u in W (C-orthogonal)
for r in (11,13):
    K=Matrix([list((rho[j].T*Cm)) for j in range(r,15)]).nullspace()
    idk,rkk=roots_in_span(K)
    out.append(f"r={r}: C-orth complement of lines {r}..14 (the unit-side space u): dim {len(K)}, roots {len(idk)}: {[ident(a,b) for a,b in rootsys_name(idk)]}")
    idl,rl=roots_in_span([rho[j] for j in range(r,15)])
    out.append(f"   the lines {r}..14 themselves span rank {rl}, roots {len(idl)}: {[ident(a,b) for a,b in rootsys_name(idl)]}")
print("\n".join(out))
open("<local-path>","w").write("\n".join(out))
