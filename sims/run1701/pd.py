import sys, json, itertools, math
sys.path.insert(0,'<local-path>')
from lib import *
import numpy as np
from collections import Counter, defaultdict
R = {}
SM = standard_model.build()
COPY_OF = SM['COPY']; MEMBER_OF = SM['member']; LAB = standard_model.LAB; MEMBERS = standard_model.MEMBERS
ROOTS = e8.ROOTS
S = sp.Matrix.hstack(*[coords(T*Bm[:, j]) for j in range(4)])
Tsym = S + S.inv()     # (T+T^-1) on coords
Pm = {}
def frs(x): return str(x)
info = {}
for r in ROOTS:
    v = embed(r)
    c = coords(v)                       # coords of projection
    n2 = (c.T*Gram*c)[0, 0]
    q_ = (c.T*Gram*Tsym*c)[0, 0]        # <Pv,(T+T^-1)Pv>
    info[r] = (n2, q_)
def cls(r):
    cp = COPY_OF.get(r)
    if cp in LAB: return ('matter', LAB.index(cp)+1)
    if cp is not None and tuple(-x for x in cp) in LAB: return ('mirror', LAB.index(tuple(-x for x in cp))+1)
    return ('force', 0)
groups = defaultdict(list)
for r in ROOTS:
    groups[cls(r)].append(r)
print({k: len(v) for k, v in groups.items()})
tab = {}
for k in sorted(groups):
    vals = [info[r][0] for r in groups[k]]
    tab[str(k)] = dict(n=len(vals), mean=str(sum(vals)/len(vals)), dist={str(a): b for a, b in sorted(Counter(vals).items())})
    print(k, len(vals), 'mean', sum(vals)/len(vals), sorted(Counter(vals).items()))
R['class_table'] = tab
tot = sum(v[0] for v in info.values())
R['mean_over_240'] = str(tot/240)
print('mean over 240', tot/240, ' trace check: 240*4/ (8)?')
# member table per copy (matter copies 1..4): exact mean and list of values
mem = {}
for ci in range(1, 5):
    for m in MEMBERS:
        rs = [r for r in groups[('matter', ci)] if MEMBER_OF(r) == m]
        vals = [info[r][0] for r in rs]
        mem[(ci, m)] = vals
        print('copy', ci, m, len(rs), sorted(vals), 'mean', sum(vals)/len(vals))
R['member_table'] = {'%d,%s' % k: dict(n=len(v), values=[str(x) for x in sorted(v)], mean=str(sum(v)/len(v))) for k, v in mem.items()}
# mirror copy = negatives, same values
for ci in range(1, 5):
    a = sorted(info[r][0] for r in groups[('mirror', ci)]); b = sorted(info[r][0] for r in groups[('matter', ci)])
    assert a == b
# quark vs lepton means per copy
ql = {}
for ci in range(1, 5):
    qv = [x for m in ['u', 'd', 'u^c', 'd^c'] for x in mem[(ci, m)]]
    lv = [x for m in ['nu', 'e', 'e^c', 'nu^c'] for x in mem[(ci, m)]]
    ql[ci] = (sum(qv)/len(qv), sum(lv)/len(lv), len(qv), len(lv))
    print('copy', ci, 'quark mean', ql[ci][0], 'lepton mean', ql[ci][1], len(qv), len(lv))
R['quark_lepton_mean'] = {str(k): [str(ql[k][0]), str(ql[k][1])] for k in ql}
# the up/down, nu/e means per copy
ud = {}
for ci in range(1, 5):
    row = {}
    for m in MEMBERS:
        row[m] = str(sum(mem[(ci, m)])/len(mem[(ci, m)]))
    ud[ci] = row
R['member_means'] = ud
# effective T cosine: <Pv,TPv>/|Pv|^2 = q/(2 n2)
effc = {}
for k in sorted(groups):
    vs = [(info[r][0], info[r][1]) for r in groups[k] if info[r][0] != 0]
    n2s = sum(a for a, b in vs); qs = sum(b for a, b in vs)
    effc[str(k)] = dict(weighted_cos=str(qs/(2*n2s)), cos_float=float(qs/(2*n2s)), per_root=sorted({str(b/(2*a)) for a, b in vs}))
    print(k, 'weighted T-cos', qs/(2*n2s), float(qs/(2*n2s)))
R['T_cos'] = effc
# per member in copy: T-cos
tcm = {}
for ci in range(1, 4):
    for m in MEMBERS:
        rs = [r for r in groups[('matter', ci)] if MEMBER_OF(r) == m and info[r][0] != 0]
        if not rs: continue
        n2s = sum(info[r][0] for r in rs); qs = sum(info[r][1] for r in rs)
        tcm['%d,%s' % (ci, m)] = str(qs/(2*n2s))
R['T_cos_member'] = tcm
print(tcm)
# plane weights: w_plus - w_minus = q/(sqrt3) ... print distribution of the exact cos per root for copy 1..4
for ci in range(1, 5):
    d = Counter()
    for r in groups[('matter', ci)]:
        n2, q_ = info[r]
        d[(str(n2), str(q_/(2*n2)) if n2 != 0 else 'zero')] += 1
    print('copy', ci, sorted(d.items()))
    R.setdefault('copy_n2_cos', {})[str(ci)] = {'%s|%s' % k: v for k, v in sorted(d.items())}
# P V and s8 V : principal angles between V and w(V) for w in the family S3 = <s7, s8> (Weyl of A2(7,8)), and for s_8
def principal(Wm):   # Wm: 18x18 isometry
    BV = Bm
    BW = Wm*Bm
    # cos of principal angles = singular values of Q_V^T C Q_W with orthonormal bases (Gram-orthonormalised)
    Gv = BV.T*C*BV
    Gw = BW.T*C*BW
    X = BV.T*C*BW
    Mx = Gv.inv()*X*Gw.inv()*X.T      # eigenvalues = cos^2
    ev = sorted([sp.nsimplify(e) for e in Mx.eigenvals(multiple=True)], key=lambda z: float(z))
    return ev
s7, s8 = mirror(6), mirror(7)
for name, Wm in [('s8', s8), ('s7 s8', s7*s8), ('s8 s7', s8*s7), ('s7', s7)]:
    ev = principal(Wm)
    print('cos^2 of principal angles V vs', name, 'V:', ev)
    R.setdefault('principal_cos2', {})[name] = [str(e) for e in ev]
# does P=(s7 s8)^2 preserve V? does the pair of families S3 preserve V?
P = (s7*s8)**2
R['V_invariant_under_P'] = bool(all(sp.Matrix.hstack(Bm, P*Bm[:, i]).rank() == 4 for i in range(4)))
R['V_invariant_under_s7'] = bool(all(sp.Matrix.hstack(Bm, s7*Bm[:, i]).rank() == 4 for i in range(4)))
R['V_invariant_under_s8'] = bool(all(sp.Matrix.hstack(Bm, s8*Bm[:, i]).rank() == 4 for i in range(4)))
print('invariant under P, s7, s8:', R['V_invariant_under_P'], R['V_invariant_under_s7'], R['V_invariant_under_s8'])
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)
