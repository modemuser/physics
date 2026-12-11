import sys; sys.path.insert(0,'<local-path>')
from sixlib import *
import pickle, itertools
from collections import Counter
NAME=pickle.load(open('<local-path>','rb'))
XS=[x(v) for v in UP]; XI={xx:i for i,xx in enumerate(XS)}
def colour(xv): return tuple(xv[i]-sum(xv[:3])/3 for i in range(3))
def hand(xv): return 'L' if (xv[3]-xv[4])!=0 else 'R'      # C2
def kept_space(pairs, conj=True):
    """linear forms w in Q^5 with w.x(v)+w.x(Pv)=0 (conj) or w.x(v)-w.x(Pv)=0 (naive), for all pairs"""
    rows=[]
    for a,b in pairs:
        rows.append([a[i]+(b[i] if conj else -b[i]) for i in range(5)])
    M=sp.Matrix(rows)
    return M.nullspace()
def describe(basis):
    # is colour (H3,H8), Q, B-L, Y, T3, T3R in the span?
    B=sp.Matrix.hstack(*basis) if basis else sp.zeros(5,0)
    def inspan(w):
        if B.shape[1]==0: return all(a==0 for a in w)
        return sp.Matrix.hstack(B,sp.Matrix(w)).rank()==B.rank()
    H3=[1,-1,0,0,0]; H8=[1,1,-2,0,0]
    return dict(dim=len(basis),colour=inspan(H3) and inspan(H8),Q=inspan(Qw),BL=inspan(BLw),Y=inspan(Yw),T3=inspan(T3w),T3R=inspan(T3Rw))
# massPair
P=lambda xv: tuple([-a for a in xv[:4]]+[xv[4]])
pairs=[(xx,P(xx)) for xx in XS]
for conj in (True,False):
    ks=kept_space(pairs,conj); print("massPair, conj=",conj,describe(ks)); 
    print("   basis:",[list(map(str,b)) for b in ks])
# --- all of W(D5) acting on the sixteen: x -> sign-flipped (even number) permutation of x
print("== W(D5) (1920 elements) as maps Up->Up")
good=[]; allg=0
for perm in itertools.permutations(range(5)):
    for F in itertools.product([1,-1],repeat=5):
        if F.count(-1)%2: continue
        allg+=1
        g=lambda xv: tuple(F[i]*xv[perm[i]] for i in range(5))
        img=[g(xx) for xx in XS]
        assert all(i in XI for i in img)
        colopp=all(all(a+b==0 for a,b in zip(colour(xx),colour(g(xx)))) for xx in XS)
        if colopp:
            good.append((perm,F,[(xx,g(xx)) for xx in XS]))
print("elements:",allg," with colour(gv)=-colour(v) for all v:",len(good))
res=Counter()
for perm,F,pp in good:
    handflip=all(hand(a)!=hand(b) for a,b in pp)
    ks=kept_space(pp,True); d=describe(ks)
    Qc=all(q(Qw,a)+q(Qw,b)==0 for a,b in pp)
    res[(handflip,Qc,d['dim'],d['colour'],d['Q'],d['BL'],d['Y'],d['T3'],d['T3R'])]+=1
for k,c in sorted(res.items(),key=str): print("hand-flip,Q-kept,dim,colour,Q,BL,Y,T3,T3R in kept:",k,"elements:",c)
# the full set of maps Up->Up (not only Weyl): bijections preserving colour-opposite and Q-conj, with C2 hand flip
print("== every map P: Up->Up (any bijection) with colour opposite and q_Q(v)+q_Q(Pv)=0")
opts=[]
for xx in XS:
    o=[yy for yy in XS if all(a+b==0 for a,b in zip(colour(xx),colour(yy))) and q(Qw,xx)+q(Qw,yy)==0]
    opts.append(o)
print("allowed partners per v:",[ (NAME[UP[i]],len(o),sorted({NAME[UP[XI[y]]] for y in o})) for i,o in enumerate(opts)][:16])
# count bijections: product structure
import math
def count_bij(opts_idx):
    # simple backtracking
    n=len(opts_idx); cnt=0
    def rec(i,used):
        nonlocal cnt
        if i==n: cnt+=1; return
        for j in opts_idx[i]:
            if j not in used: rec(i+1,used|{j})
    rec(0,frozenset()); return cnt
oi=[[XI[y] for y in o] for o in opts]
print("number of such bijections:",count_bij(oi))
oi2=[[XI[y] for y in o if hand(xx)!=hand(y)] for xx,o in zip(XS,opts)]
print("... with the C2 hand flip required:",count_bij(oi2))
# generic: relax Q: only colour-opposite + hand flip
oi3=[[XI[y] for y in XS if all(a+b==0 for a,b in zip(colour(xx),colour(y))) and hand(xx)!=hand(y)] for xx in XS]
print("colour-opposite + hand flip only (no Q): number of bijections:",count_bij(oi3))
