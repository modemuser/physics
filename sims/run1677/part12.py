# parts 1-2: Gram matrix as metric, gauge, dictionary, T_d decomposition
import sympy as sp, itertools, json, numpy as np
R=sp.Rational
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=[sp.Matrix([R(e,2) for e in v]) for v in eps]
pairs=list(itertools.combinations(range(4),2))
htt=sp.Symbol('htt'); hta=sp.symbols('htx hty htz')
hs=sp.symbols('hxx hyy hzz hyz hzx hxy')
hxx,hyy,hzz,hyz,hzx,hxy=hs
H=sp.Matrix([[hxx,hxy,hzx],[hxy,hyy,hyz],[hzx,hyz,hzz]])
ht=sp.Matrix(hta)
def dG(i,j):
    return sp.expand(htt+ (ht.T*(s[i]+s[j]))[0]+ (s[i].T*H*s[j])[0])
out={}
# null conditions
conds=[dG(i,i) for i in range(4)]
sol=sp.solve(conds,[htt]+list(hta),dict=True)[0]
out['null_gauge_solution']={str(k):str(sp.simplify(v)) for k,v in sol.items()}
print(sol)
dGp={p:sp.expand(dG(*p).subs(sol)) for p in pairs}
for p in pairs: print(p,dGp[p])
M=sp.Matrix([[sp.diff(dGp[p],h) for h in hs] for p in pairs])
print('M(A)=',M, 'det',M.det())
out['A_matrix']=str(M.tolist()); out['A_det']=str(M.det())
Minv=M.inv(); print('inverse',Minv)
out['A_inverse_rows(h_ab in terms of dG_ij)']={str(h):str(sp.expand(sum(Minv[r,c]*sp.Symbol('dG%d%d'%(pairs[c][0]+1,pairs[c][1]+1)) for c in range(6)))) for r,h in enumerate(hs)}
print(out['A_inverse_rows(h_ab in terms of dG_ij)'])
# gauge B: h_tt=h_ta=0, spatial dot products
def dGB(i,j): return sp.expand((s[i].T*H*s[j])[0])
MB=sp.Matrix([[sp.diff(dGB(*p),h) for h in hs] for p in pairs])
print('M(B)',MB,'det',MB.det())
out['B_matrix']=str(MB.tolist()); out['B_det']=str(MB.det())
out['B_inverse']={str(h):str(sp.expand(sum(MB.inv()[r,c]*sp.Symbol('P%d%d'%(pairs[c][0]+1,pairs[c][1]+1)) for c in range(6)))) for r,h in enumerate(hs)}
print(out['B_inverse'])
# diagonal in B: g(s_i,s_i) = -sum_j g(s_i,s_j)
chk=[sp.simplify(dGB(i,i)+sum(dGB(i,j) for j in range(4) if j!=i)) for i in range(4)]
print('sum_j g(s_i,s_j)=0 ?',chk); out['B_rowsum_zero']=[str(c) for c in chk]
# opposite-pair sums
for a,(p,q) in enumerate([((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]):
    print('axis pair',p,q,'sum_A',sp.simplify(dGp[p]+dGp[q]),'diff_A',sp.simplify(dGp[q]-dGp[p]),'| sum_B',sp.simplify(dGB(*p)+dGB(*q)),'diff_B',sp.simplify(dGB(*q)-dGB(*p)), ' s_i+s_j',list(s[p[0]]+s[p[1]]))
# scalar ruler: all six equal -d
d=sp.Symbol('d')
solA=sp.solve([dGp[p]+d for p in pairs],hs,dict=True)[0]; print('uniform pair count (A):',solA, 'htt',sp.simplify(sol[htt].subs(solA)))
# T_d decomposition: S4 perms on the six pairs, characters
from sympy.combinatorics import Permutation
perms=list(itertools.permutations(range(4)))
def sign(p): return Permutation(list(p)).signature()
def pairrep(p):
    Mx=np.zeros((6,6))
    for c,(i,j) in enumerate(pairs):
        a,b=sorted((p[i],p[j])); Mx[pairs.index((a,b)),c]=1
    return Mx
chi=lambda p: np.trace(pairrep(p))
# S4 classes: identity, transposition(6), double transp(3), 3-cycle(8), 4-cycle(6)
def cls(p):
    cyc=Permutation(list(p)).cycle_structure
    return tuple(sorted(cyc.items()))
classes={}
for p in perms: classes.setdefault(cls(p),[]).append(p)
# T_d irreps characters on classes ordered [e, 8C3, 3C2, 6S4, 6sd]: map S4 classes: id; 3-cycle; (2,2); 4-cycle->S4; transposition->sd
def cname(p):
    c=dict(Permutation(list(p)).cycle_structure)
    if c.get(1)==4: return 'e'
    if c.get(3)==1: return 'C3'
    if c.get(2)==2: return 'C2'
    if c.get(4)==1: return 'S4'
    return 'sd'
table={'A1':{'e':1,'C3':1,'C2':1,'S4':1,'sd':1},'A2':{'e':1,'C3':1,'C2':1,'S4':-1,'sd':-1},'E':{'e':2,'C3':-1,'C2':2,'S4':0,'sd':0},'T1':{'e':3,'C3':0,'C2':-1,'S4':1,'sd':-1},'T2':{'e':3,'C3':0,'C2':-1,'S4':-1,'sd':1}}
def decomp(repf,dim_check=None):
    res={}
    for n,t in table.items():
        res[n]=sum(t[cname(p)]*repf(p) for p in perms)/24
    return {k:round(v,6) for k,v in res.items() if abs(v)>1e-9}
print('pairs rep:',decomp(chi)); out['Td_pairs']=decomp(chi)
# link rep (forward 4), and 8 link ends (forward+backward): permutation of tetrahedron vertices plus (x) negation? 8 cube vertices: T_d acts on +s_i and -s_i separately
def linkrep(p): return sum(1 for i in range(4) if p[i]==i)
print('four forward links:',decomp(linkrep)); out['Td_links4']=decomp(linkrep)
print('eight link ends (two tetra):',decomp(lambda p:2*linkrep(p))); out['Td_links8']=decomp(lambda p:2*linkrep(p))
# projectors on pairs: A1, E, T2 and the h_ab content (gauge B variables)
P=lambda name: sum(table[name][cname(p)]*pairrep(p) for p in perms)*table[name]['e']/24
for n in ['A1','E','T2']:
    Pn=P(n); print(n,'rank',np.linalg.matrix_rank(Pn), 'trace',np.trace(Pn))
# image of each projector in terms of h (gauge B): vectors dGB(pair) = MB h ; find h for basis of image
MBn=np.array(MB.tolist(),float)
for n in ['A1','E','T2']:
    Pn=P(n); U,Sv,Vt=np.linalg.svd(Pn); r=np.linalg.matrix_rank(Pn)
    img=U[:,:r]; hh=np.linalg.solve(MBn,img)  # columns h_ab
    # reduce
    hh=sp.Matrix(np.round(hh,6)).T.rref()[0][:r,:]
    print(n,'h-content rows (hxx,hyy,hzz,hyz,hzx,hxy):',np.array(hh.tolist(),float).round(4).tolist())
    out['dict_B_'+n]=np.array(hh.tolist(),float).round(4).tolist()
json.dump(out,open('<local-path>','w'),indent=1)
