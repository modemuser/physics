from common import *
from collections import Counter
# E8 inner products between source and target roots at containing / non-containing positions
cnt = {}
def tab(S, T, S_obj, name):
    c = Counter()
    for t in T:
        for s in S:
            a = LAB[t]['tlp'][1] if LAB[t]['tlp'][0]=='1' else None
            if name=='lepton' or name=='down':
                # target ebar at object a (lepton) ; source pair
                if name=='lepton':
                    a = LAB[t]['tlp'][1]; pr = set(LAB[s]['tlp'][1])
                else:
                    a = LAB[s]['tlp'][1]; pr = set(LAB[t]['tlp'][1])
                kind = 'contains' if a in pr else 'not_contains'
            else:
                kind = 'diag' if LAB[s]['tlp'][1]==LAB[t]['tlp'][1] else 'offdiag'
            c[(kind, ipr(s,t))] += 1
    return {str(k): v for k, v in sorted(c.items())}
cnt['lepton (L Q=-1 -> ebar): <x,t>'] = tab(Se, Te, None, 'lepton')
cnt['down (Q Q=-1/3 -> dbar)'] = tab(Sd, Td, None, 'down')
cnt['up (Q Q=2/3 -> ubar)'] = tab(Su, Tu, None, 'up')
for k,v in cnt.items(): print(k, v)
# note: target is a root t with source s; difference t - s: E8 root if <s,t>=1 (norm 2), norm 4 if <s,t>=0, norm 6 if -1
# are the targets kinds 'ebar' the conjugate/mirror of e^c? what are charges: e.g. Q of ebar
print('Q of ebar', {str(LAB[i]['Q']) for i in Te}, 'Q of L(-1)', {str(LAB[i]['Q']) for i in Se})
print('Q of ubar', {str(LAB[i]['Q']) for i in Tu}, 'Q of Q(2/3)', {str(LAB[i]['Q']) for i in Su})
print('Q of dbar', {str(LAB[i]['Q']) for i in Td}, 'Q of Q(-1/3)', {str(LAB[i]['Q']) for i in Sd})
# charge of difference t - s in E8 sense: Y' = f/6 : f of difference
print('f of t, s lepton', {LAB[i]['f'] for i in Te}, {LAB[i]['f'] for i in Se})
# containing-position: the root t - s : its force labels (use root coordinates -> label by classify via lookups: only if norm 2)
# E12-type: for <x,t>=0: lambda=t-x norm 4. How many distinct lambda vectors, and is lambda = sum of two orthogonal roots (how many ways)?
lam = {}
for t in Te:
    for s in Se:
        if ipr(s,t)==0:
            v = tuple(a-b for a,b in zip(RT[t],RT[s])); lam[(t,s)] = v
print('number of containing pairs with <x,t>=0 (lepton):', len(lam))
# number of E8 root pairs (r1,r2) orthogonal with r1+r2 = lam  (ways to write lam as sum of two orthogonal roots) -- E12 roots (lam, w) w norm -2
def ways(v):
    n=0
    for r in lh.ROOTS:
        r2 = tuple(a-b for a,b in zip(v,r))
        if r2 in lh.ROOT_SET and lh.ip(r,r2)==0: n+=1
    return n//2
w = Counter(ways(v) for v in lam.values())
print('ways to write lam as sum of two orthogonal roots (unordered):', dict(w))
# is lam in the lattice span: nature: lam norm 4 vectors in E8: all 2160 in one Weyl orbit; any such lam allows E12 root (lam, w) for w of norm -2 in the 4D complement (A2+U): infinite
json.dump({k:v for k,v in cnt.items()}, open('p3.json','w'), indent=1)
