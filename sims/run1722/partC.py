from base import *
import importlib.util as _u, itertools
_s=_u.spec_from_file_location("lib1705","<local-path>"); L=_u.module_from_spec(_s); _s.loader.exec_module(L)
COPY=L.COPY; LAB=L.LAB; RO=L.RO
from collections import Counter
Vp={int(a):int(b) for a,b in json.load(open("vp660.json")).items()}
for k in range(1,8):
    X=ORB[:k]; Vp[k]=int(sp.Matrix((X@Cc@X.T).tolist()).det())
feat={}
# C1 heights
ht=[int(ORB[k].sum()) for k in range(30)]
feat["height_k (rho_k)"]=ht
feat["partial height sum"]=list(np.cumsum(ht))
# C2 a_k
a=[int(ORB[0]@Cc@ORB[k]) for k in range(30)]
feat["a_k=<theta,rho_k>"]=a
feat["partial sums of a_k"]=list(np.cumsum(a))
# C3 pairings
cop={c:[np.array(r) for r in RO if COPY.get(r)==LAB[c]] for c in range(4)}
tb={c:sum(cop[c])/16 for c in range(4)}
print("copies sizes",[len(cop[c]) for c in range(4)])
for c in range(4):
    p=[Fr(*(tb[c]@Cc@ORB[k]).as_integer_ratio()) if False else float(tb[c]@Cc@ORB[k]) for k in range(30)]
    feat["p_copy%d(k)"%(c+1)]=p
    feat["partial sum p_copy%d"%(c+1)]=list(np.cumsum(p))
    print("copy",c+1,"p at 10,19,27:",[p[j] for j in (10,19,27)],"at 11,20,28 (28->",p[28],"):",[p[j] for j in (11,20,28)])
# C4 reflection closure of first k links; C5 roots in Q-span
rootset={tuple(r) for r in ROOTS}
def refl_vec(v,r):  # s_r(v) = v - <v,r> r   (r a root, <r,r>=2)
    return v-(v@Cc@r)*r
clos={}
def closure(gens):
    S={tuple(g) for g in gens}|{tuple(-g) for g in gens}
    changed=True
    gl=[np.array(g) for g in gens]
    S=set(S)
    while changed:
        changed=False
        for s in list(S):
            sv=np.array(s)
            for g in gl:
                t=tuple(refl_vec(sv,g))
                if t not in S: S.add(t); changed=True
    return S
sizes=[]; spanroots=[]
for k in range(1,31):
    cl=closure(list(ORB[:k])); sizes.append(len(cl))
    X=ORB[:k].astype(float); rk=np.linalg.matrix_rank(X)
    if k<=8:
        n=sum(1 for r in ROOTS if np.linalg.matrix_rank(np.vstack([X,r.astype(float)]))==rk)
    else: n=240
    spanroots.append(n)
print("C4 size of reflection closure of first k links (k=1..30):",sizes)
print("C5a roots in Q-span of the first k links (k=1..8, then 240):",spanroots[:10])
feat["closure size"]=sizes; feat["roots in Q-span"]=spanroots
# C5b roots as {0,+-1} combos of first k links, k=1..14
reach={tuple([0]*8)}
cnts=[]
for k in range(1,15):
    v=ORB[k-1]; new=set()
    arr=np.array(list(reach),dtype=np.int64)
    for s in (-1,0,1):
        sh=arr+s*v
        new.update(map(tuple,sh.tolist()))
    reach=new
    c=sum(1 for t in reach if t in rootset)
    cnts.append(c); print("k",k,"reachable vectors",len(reach),"roots among them",c,flush=True)
feat["roots as {0,+-1} combos (k<=14)"]=cnts
print("a_k:",a)
print("heights:",ht)
# C6/C7 minors: from A1
A1=json.load(open("A1.json"))
feat["nonzero minors (=Vp)"]=[Vp[k] for k in range(1,31)]
feat["number of bases fraction of C(k,8)"]=[Vp[k]/math.comb(k,8) if k>=8 else 0 for k in range(1,31)]
# print table
print("\nfeature change-sets (k where value differs from k-1):")
def chg(v): return [k for k in range(2,len(v)+1) if abs(float(v[k-1])-float(v[k-2]))>1e-12]
out={}
for name,v in feat.items():
    cs=chg(v); out[name]=cs
    sig=all(x in cs for x in (11,20,28)); sig2=all(x in cs for x in (10,19,27))
    print("%-36s changes at %d of 29 steps; contains 11,20,28: %s ; 10,19,27: %s"%(name,len(cs),sig,sig2))
# which features have a value change specifically; those with sparse change sets
for name,v in feat.items():
    if len(out[name])<25: print(name,"->",out[name])
# C8 distances
print("C8: windows end positions (last link) 10,19,27 ; triple {29,0,1}; antipode {14,15,16}")
print("dist of 10,19,27 to 29 (cyclic):",[(29-j)%30 for j in (10,19,27)],"to 0:",[(j-0)%30 for j in (10,19,27)],"to 15:",[(15-j)%30 for j in (10,19,27)])
print("and 11,20,28 to 0 (as position):",[(j-0)%30 for j in (11,20,28)], "to 15:",[(j-15)%30 for j in (11,20,28)])
# first k where reflection closure is A1,A2,A4,D5,E6,E7,E8 sized
want={2:"A1",6:"A2",20:"A4",40:"D5",72:"E6",126:"E7",240:"E8"}
for sz,nm in want.items():
    ks=[k for k in range(1,31) if sizes[k-1]==sz]; print(nm,sz,"first k:",ks[:1],"all k:",ks)
json.dump({k:[float(x) for x in v] for k,v in feat.items()},open("featC.json","w"))
