# T4: the mass meeting moved to each seam inside the tick; rest quasi-energies at the 8 omega=0 classes.
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from physics.walk import F, L, R, Rev, S8, K_swap, pair_tick, mass_tick
Z8 = np.zeros((8, 8)); Z4 = np.zeros((4, 4))
def b2(a, b, n=4): Z = np.zeros((n, n)); return np.block([[a, Z], [Z, b]])
def stages(k, G):
    return [b2(F(0, k[0], G), F(2, k[2], G)), b2(F(1, k[1], G), F(1, k[1], G)), b2(F(2, k[2], G), F(0, k[0], G))]
def factors(k):
    sL, sR = stages(k, L), stages(k, R)
    H = [b2(sL[j], sR[j], 8) for j in range(3)]
    return [b2(Rev, Rev, 8), H[2], H[1], H[0], b2(S8, S8, 8)]   # product in this order = pair_tick
K = K_swap()
def Mm(m): return np.cos(m)*np.eye(16) - np.sin(m)*K
seams = ['front (core: M Rev H3 H2 H1 S)', 'Rev|H3', 'H3|H2', 'H2|H1', 'H1|S']
def step(k, m, seam, m2=None, seam2=None):
    f = factors(np.asarray(k, float)); P = np.eye(16)
    ins = {seam: m}
    if seam2 is not None: ins[seam2] = ins.get(seam2, 0) + 0 if False else m2
    out = np.eye(16)
    for i, X in enumerate(f):
        if i in ins: out = out @ Mm(ins[i])
        out = out @ X
    return out
# sanity
k = np.array([0.3, -0.7, 1.1])
print('factor product == pair_tick:', np.abs(step(k, 0, 0) - pair_tick(k)).max(), '; seam 0 == core mass_tick:', np.abs(step(k, 0.2, 0) - mass_tick(k, 0.2)).max())
classes = [(0,0,0),(0,0,2),(0,1,1),(0,1,3),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]
res = {}
m = 0.2
for s in range(5):
    row = []
    for c in classes:
        W = step(np.pi*np.array(c, float), m, s)
        w = np.abs(np.angle(np.linalg.eigvals(W)))
        row.append(float(np.sort(w)[0]))
    # orthogonality and the generic-k law
    kk = np.array([0.4, 0.9, -0.3]); W = step(kk, m, s)
    orth = np.abs(W.T@W - np.eye(16)).max()
    law = np.abs(np.sort(np.cos(np.angle(np.linalg.eigvals(W)))) - np.sort(np.cos(m)*np.cos(np.angle(np.linalg.eigvals(pair_tick(kk)))))).max()
    res[seams[s]] = dict(min_abs_omega_per_class=row, orth=orth, law_dev_generic_k=law)
    print(f"seam {seams[s]:32s} smallest |omega| per class: {np.round(row, 9)}  orth {orth:.1e}  law dev {law:.2e}")
# two meetings: angles (mu, nu) at two different seams; masses at the origin and corners
two = {}
for (s1, s2) in [(0, 2), (0, 3), (1, 3), (0, 1), (0, 4), (2, 3)]:
    for (mu, nu) in [(0.1, 0.1), (0.1, -0.1), (0.3, -0.2)]:
        f = factors
        def W2(k):
            fs = factors(np.asarray(k, float)); out = np.eye(16)
            for i, X in enumerate(fs):
                if i == s1: out = out @ Mm(mu)
                if i == s2: out = out @ Mm(nu)
                out = out @ X
            return out
        row = [float(np.min(np.abs(np.angle(np.linalg.eigvals(W2(np.pi*np.array(c, float))))))) for c in classes]
        two[f"{seams[s1]} + {seams[s2]}, mu={mu}, nu={nu}"] = row
        print(f"two meetings {s1},{s2} mu={mu} nu={nu}: {np.round(row, 6)}")
# the effective rest mass along a line from the origin to the corner (0, pi, pi) and to (pi, pi, 0), inner seam 3 (H2|H1)
line = {}
for tgt in [(0,1,1), (1,1,0), (0,0,2), (1,0,1)]:
    vals = []
    for t in np.linspace(0, 1, 11):
        kk = t*np.pi*np.array(tgt, float)
        # rest mass at k: smallest |omega| of W minus the massless one's smallest |phi|, reported both
        w = np.sort(np.abs(np.angle(np.linalg.eigvals(step(kk, 0.2, 3)))))
        u = np.sort(np.abs(np.angle(np.linalg.eigvals(pair_tick(kk)))))
        vals.append((round(float(t), 2), float(w[0]), float(u[0])))
    line[str(tgt)] = vals
    print('line to', tgt, [(a, round(b, 5), round(c, 5)) for a, b, c in vals])
# reversal law S U(-k) S = U(k)^-1 with S = diag(S8, S8) for the inner seam step (CRY-613 law)
S16 = b2(S8, S8, 8)
for sidx in range(5):
    kk = np.array([0.4, 0.9, -0.3]); W = step(kk, 0.2, sidx); Wm = step(-kk, 0.2, sidx)
    print('seam', seams[sidx], 'reversal-law dev', np.abs(S16@Wm@S16 - np.linalg.inv(W)).max(), ' spectrum(-k) vs inverse:', np.abs(np.sort(np.angle(np.linalg.eigvals(Wm))) - np.sort(-np.angle(np.linalg.eigvals(W)))).max())
json.dump(dict(one=res, two=two, line=line), open('<local-path>', 'w'), indent=1, default=float)
