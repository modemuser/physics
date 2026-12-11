import sys; sys.path.insert(0,'<local-path>')
from lib import *
from collections import Counter
RES={}
A6=[5,6,7,8,9,10]
def cls_e8(ee):
    if ee in copy_of: return 'M+c%d'%(copy_of[ee]+1)
    if neg(ee) in copy_of: return 'M-c%d'%(copy_of[neg(ee)]+1)
    return 'oth%d'%osz[ee] if ee in osz else 'notroot'
def name(w):
    c,ee=decomp(w); return (c,cls_e8(tuple(ee)))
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
e=[r for r in Mp if copy_of[r]==0 and mem_of[r]==0][0]
O=orbit(emb(e),A6)
print('orbit of pure copy1 (member 0) under S7:')
rows=sorted(name(w) for w in O)
for r in rows: print('  ',r)
RES['orbit7_pure_c1']=[str(r) for r in rows]
# is member kept? other members: same structure?
# 7-cycle: Coxeter element
def cox(v,order):
    for k in order: v=refl12(k,v)
    return v
for order in ([5,6,7,8,9,10],[10,9,8,7,6,5]):
    v=emb(e); seq=[name(v)]
    for _ in range(7):
        v=cox(v,order); seq.append(name(v))
    print('Coxeter',order,seq)
    RES['coxeter_orbit_'+str(order)]=[str(s) for s in seq]
# family-only elements: 3-cycle P = s7 s8 ; (2 3 4) cycle  s8 salpha etc, acting on pure roots of copies 1..4 and on n1+copies
for nmz,order in [('P=s7s8',[5,6]),('P^-1=s8s7',[6,5]),('C234=s8 salpha',[6,7]),('C234^-1',[7,6]),('4cycle s7 s8 salpha',[5,6,7])]:
    out=[]
    for c in range(4):
        ee=[r for r in Mp if copy_of[r]==c and mem_of[r]==0][0]
        for tag,base in (('pure',np.zeros(12,dtype=np.int64)),('n1',nv[0]),('n2',nv[1])):
            v=base+emb(ee); w=cox(v,order); out.append((tag,c+1,'->',name(w)))
    print(nmz); 
    for o in out: print('   ',o)
    RES['fam_'+nmz]=[str(o) for o in out]
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
