import sys; sys.path.insert(0,'<local-path>')
from lib import *
from collections import Counter
RES={}
A6=[5,6,7,8,9,10]
def orbit(v,gens):
    v=tuple(int(t) for t in v); S={v}; fr=[v]
    while fr:
        nx=[]
        for x in fr:
            for k in gens:
                y=tuple(int(t) for t in refl12(k,x))
                if y not in S: S.add(y); nx.append(y)
        fr=nx
    return S
def lab(v): return tuple(int((G12@np.array(v))[k]) for k in A6)
# Dynkin labels of the 16 (link, copy) for a fixed member and orbit sizes
rows=[]
for i in range(4):
    for c in range(4):
        e=[r for r in Mp if copy_of[r]==c and mem_of[r]==0][0]
        v=nv[i]+emb(e); L=lab(v); O=orbit(v,A6)
        rows.append((i+1,c+1,L,len(O)))
        print('link',i+1,'copy',c+1,'A6 labels',L,'orbit size',len(O))
RES['A6_labels_and_orbit']=[(a,b,list(c),d) for a,b,c,d in rows]
# pure E8 roots (no link): labels for copies
for c in range(4):
    e=[r for r in Mp if copy_of[r]==c and mem_of[r]==0][0]
    v=emb(e); print('pure copy',c+1,lab(v),len(orbit(v,A6)))
# Orbit of n1+copy1 under A6: list (link content, class)
def cl(c,e):
    return (c, cls_e8(e))
def cls_e8(ee):
    if ee in copy_of: return 'M+c%d'%(copy_of[ee]+1)
    if neg(ee) in copy_of: return 'M-c%d'%(copy_of[neg(ee)]+1)
    return 'oth'
e=[r for r in Mp if copy_of[r]==0 and mem_of[r]==0][0]
O=orbit(nv[0]+emb(e),A6)
cnt=Counter()
for w in O:
    c,ee=decomp(w); cnt[(c,cls_e8(tuple(ee)))]+=1
print(len(O)); 
for k,v in sorted(cnt.items()): print(k,v)
RES['orbit_n1_copy1']={str(k):v for k,v in cnt.items()}
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
