# Run 2193: hydrogen's SO(4) = SU(2)_L x SU(2)_R inside E8. Which (j1, j2) multiplets does the adjoint 248 hold?
import itertools, collections
from fractions import Fraction as F
roots=[]
for i,j in itertools.combinations(range(8),2):
    for si in (1,-1):
        for sj in (1,-1):
            v=[0]*8; v[i]=si; v[j]=sj; roots.append(tuple(F(x) for x in v))
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: roots.append(tuple(F(x,2) for x in s))
assert len(roots)==240
def peel(cnt):
    cnt=collections.Counter(cnt); out=collections.Counter()
    while +cnt:
        top=max(k for k,v in cnt.items() if v>0)       # highest (mL, mR)
        jl,jr=top; n=cnt[top]
        out[(jl,jr)]+=n
        ml=jl
        while ml>=-jl:
            mr=jr
            while mr>=-jr: cnt[(ml,mr)]-=n; mr-=1
            ml-=1
        assert all(v>=0 for v in cnt.values())
    return out
def decompose(a,b):
    # SU(2)_L x SU(2)_R of so(4) on the planes whose Cartan coordinates are a, b: mL=(r_a+r_b)/2, mR=(r_a-r_b)/2
    w=[((r[a]+r[b])/2,(r[a]-r[b])/2) for r in roots]+[(F(0),F(0))]*8
    return peel(w)
out=decompose(0,1)
print("adjoint 248 under the four's SU(2)_L x SU(2)_R (coords 1,2):")
for (jl,jr),n in sorted(out.items(),key=lambda x:(-x[0][0]-x[0][1])):
    print(f"  (j1,j2)=({jl},{jr})  dim {(2*jl+1)*(2*jr+1)}  x{n}" + ("   <- hydrogen level n=%d"%(2*jl+1) if jl==jr else ""))
print("check total dim:",sum((2*a+1)*(2*b+1)*n for (a,b),n in out.items()))
