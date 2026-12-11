from common import *
import pickle, itertools, sympy
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
cls,=pickle.load(open(os.path.join(HERE,'cls.pkl'),'rb'))
pc=lambda v:bin(v).count('1')
def pd(c): return {int(o):abs(S[c][o])**2 for o in np.nonzero(abs(S[c])>1e-9)[0]}
ov={}
for a in range(16):
    for b in range(16):
        pa,pb=pd(cls[a][0]),pd(cls[b][0]); ov[(a,b)]=round(sum(pa[o]*pb[o] for o in pa if o in pb),6)
pairs=[(a,b) for a in range(16) for b in range(a+1,16) if ov[(a,b)]>0]
print('pairs of keys whose renders share an output:',len(pairs),' differences a xor b:',Counter(a^b for a,b in pairs))
# 1. Matches: coordinate matches (120) = which chi is dropped (5) x assignment of the 4 keys to the other 4 chi (24); linear 20160
# the latch key is key 2 (slots 2 and 6): the one direction the box tells apart
# weights of the five chi (put in): w5 = (-1,-1,-1,3,0): the weak chi is index 3, the parity fill is the dropped one
w5=[-1,-1,-1,3,0]
coord=[(drop,perm) for drop in range(5) for perm in itertools.permutations([c for c in range(5) if c!=drop])]
print('coordinate matches',len(coord))
latch_key=2
sel=[(d,p) for d,p in coord if p[latch_key]==3]        # latch key matched to the weak chi (index 3)
print('coordinate matches with the latch key on the weak chi:',len(sel))
# a match: key vector kappa in F2^4 -> subset of five: sum of chi in the assigned positions for kappa bits, plus the dropped chi if the parity is odd
def kind(match,kappa):
    d,p=match; s=[p[k] for k in range(4) if (kappa>>k)&1]
    if len(s)%2: s=s+[d]
    return tuple(sorted(s))
def charge(s): return sum(w5[a] for a in s)
# charge conserved by the box for the weights on keys (-1,-1,-1 on three colour keys, 3 on weak), put in: which matches keep charge for these key weights
def keeps(match,kw):
    return all(charge(kind(match,k))==sum(((k>>j)&1)*kw[j] for j in range(4)) for k in range(16))
for weak in range(4):
    kw=[-1]*4; kw[weak]=3
    ms=[m for m in coord if keeps(m,kw)]
    print('weights put in on the keys (three colour keys -1, key',weak,'weak = 3): coordinate matches keeping charge:',len(ms),' of which the weak key is on the weak chi:',sum(1 for d,p in ms if p[weak]==3))
kw=[-1]*4; kw[latch_key]=3
ms=[m for m in coord if keeps(m,kw)]
print('weak key = the latch key (box-picked; weights still put in):',len(ms))
print('keep charge for some choice of weak key:',len({m for w in range(4) for m in coord if keeps(m,[3 if j==w else -1 for j in range(4)])}))
print('linear matches',20160,' sending the latch key direction to a chosen nonzero kind-direction:',20160//15)
import sympy
moves=[]
for k in range(4):
    v=[0]*9; v[k]=-1; v[4+k]=1; v[8]=1; moves.append(v)
ns=sympy.Matrix(moves).nullspace()
print('one-way box (my reading): conserved linear counts, weights on f0..f3,b0..b3,W: dimension',len(ns))
for v in ns: print('   ',list(v.T))
