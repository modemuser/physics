import sys, json, itertools, math
sys.path.insert(0,'<local-path>')
import numpy as np
from lib import *
R = {}
P = np.roll(np.eye(3), 1, axis=0)
def Mfam(delta):
    u = np.exp(1j*delta); return np.eye(3) + (u*P + np.conj(u)*P.T)/np.sqrt(2)
def sv(K, delta):
    M = Mfam(delta); return sorted(np.linalg.svd(M@K@M, compute_uv=False))
out = {}
w = {'41': 41/104, '47': 47/104, '51': 51/104}
for perm in set(itertools.permutations(['41', '47', '51'])):
    K = np.diag([w[x] for x in perm])
    for dn, d in [('2/9', 2/9), ('0', 0.0)]:
        s = sv(K, d)
        out['%s | delta=%s' % ('/'.join(perm), dn)] = dict(sv=[float(x) for x in s], ratios=[float(s[2]/s[1]), float(s[1]/s[0]) if s[0] > 1e-12 else None])
        print(perm, dn, np.array(s).round(5), s[2]/s[1], s[1]/s[0] if s[0] > 1e-12 else None)
R['three_distinct_family_weights'] = out
# Q_W gram on the M part of V (walk's form, q=10): bilinear a.a' - (2/q) T T'
As = sp.Matrix.hstack(*[sp.Matrix(split(Bm[:, i])[1]) for i in range(4)])
Tt = sp.Matrix([[sum(As[:, i]) for i in range(4)]])
GW = As.T*As - sp.Rational(2, q)*Tt.T*Tt
GE = As.T*As - Tt.T*Tt
print('Q_E gram', GE, [float(x) for x in np.linalg.eigvalsh(np.array(GE.tolist(), dtype=float))])
print('Q_W gram', GW, [float(x) for x in np.linalg.eigvalsh(np.array(GW.tolist(), dtype=float))])
R['QE_gram_Mpart'] = GE.tolist(); R['QW_gram_Mpart'] = GW.tolist()
R['QE_eigs'] = [float(x) for x in np.linalg.eigvalsh(np.array(GE.tolist(), dtype=float))]
R['QW_eigs'] = [float(x) for x in np.linalg.eigvalsh(np.array(GW.tolist(), dtype=float))]
# link-projection norms: five equal pairs
lp = [str(proj_sq(n_vec(k))) for k in range(1, 11)]
R['link_projection_sq'] = lp; print(lp)
# G and F act on V as swap pairs; check F,G preserve V and the dihedral
S = lambda M: sp.Matrix.hstack(*[coords(M*Bm[:, j]) for j in range(4)])
for nm, M in [('F', F), ('G', G)]:
    Sm = S(M); assert Bm*Sm == M*Bm
    print(nm, Sm.tolist(), (Sm*Sm).tolist() == sp.eye(4).tolist())
R['F_on_V'] = S(F).tolist(); R['G_on_V'] = S(G).tolist()
# F and G are reflections of V: eigenvalues (+1,+1,-1,-1)? 
print('F eig', S(F).eigenvals(), 'G eig', S(G).eigenvals())
R['F_eigs'] = str(S(F).eigenvals()); R['G_eigs'] = str(S(G).eigenvals())
# F,G restricted: det
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)
