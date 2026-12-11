"""Run 1778, part A(i) continued (added after the first round; said in lab_notes): which single, natural
breakings of the three alike give which first-order angle ratios.  A one-sector perturbation X of
M0 = 1 + (A/2)(uP + conj(u)P^-1).  First order: |V_ij| = |X_F(i,j)| / |sigma_j - sigma_i| in the mass basis.
Exact facts used: conjugating X by P multiplies X_F(m,n) by a phase only, so which copy or edge is singled
out does not change any first-order |V|.
"""
import sys, json
import mpmath as mp
mp.mp.dps = 30
def say(*a): print(*a); sys.stdout.flush()
I3 = mp.eye(3); P = mp.matrix(3, 3)
for i in range(3): P[(i + 1) % 3, i] = 1
def M0(A, d):
    u = mp.expjpi(d/mp.pi); return I3 + (A/2)*(u*P + mp.conj(u)*P.T)
def dag(M): return M.transpose_conj()
def basis(M):
    E, U = mp.eighe(M); idx = sorted(range(3), key=lambda k: abs(E[k]))
    Us = mp.matrix(3, 3)
    for c, k in enumerate(idx):
        for r in range(3): Us[r, c] = U[r, k]
    return Us, [E[k] for k in idx]
def first_order(M, X):
    U, s = basis(M); Xf = dag(U)*X*U
    v = {}
    for (i, j, nm) in [(0, 1, 'us'), (1, 2, 'cb'), (0, 2, 'ub')]:
        v[nm] = abs(Xf[i, j])/abs(s[j] - s[i])
    return v
def E(i, j):
    m = mp.matrix(3, 3); m[i, j] = 1; return m
out = {}
for lab, (A, d) in {'Koide (sqrt2, 2/9)': (mp.sqrt(2), mp.mpf(2)/9), 'down fit (sqrt2.39, 0.110)': (mp.sqrt(2.39), mp.mpf('0.110')),
                    'up fit (sqrt3.09, 0.0745)': (mp.sqrt(3.09), mp.mpf('0.0745'))}.items():
    M = M0(A, d); u = mp.expjpi(d/mp.pi)
    say(f"\n[{lab}] exact first-order ratios for a copy-diagonal X: V_cb/V_us = sin d/sin(d+2pi/3) =",
        float(mp.sin(d)/mp.sin(d + 2*mp.pi/3)), ", V_ub/V_us = sin d/sin(d+pi/3) =", float(mp.sin(d)/mp.sin(d + mp.pi/3)))
    shapes = {
        'one copy diagonal E_11': E(0, 0),
        'real hop copies 1-2': E(0, 1) + E(1, 0),
        'imag hop copies 1-2': mp.j*E(0, 1) - mp.j*E(1, 0),
        'one event: share (theta) of edge 1-2': None,
        'one event: phase of edge 1-2': None,
        'fourth copy via carriers, unequal: w = (1,0,0) rank one': E(0, 0),
    }
    # the event on edge (a,b) as in CRY-664/731: H = cos t (E_aa - E_bb) + sin t (conj(u) E_ab + u E_ba)
    t = mp.asin(A/2)   # the hop share of the sector: A = 2 sin t (CRY-725)
    def H(a, b, t, ph):   # CRY-664: the involution on the pair, the identity on the third copy
        uu = mp.expjpi(ph/mp.pi); c = 3 - a - b
        return mp.cos(t)*(E(a, a) - E(b, b)) + mp.sin(t)*(mp.conj(uu)*E(a, b) + uu*E(b, a)) + E(c, c)
    # orientation of edges (0,1),(1,2),(2,0) with u on (b,a): check sum equals M
    S = H(0, 1, t, d) + H(1, 2, t, d) + H(2, 0, t, d)
    chk = mp.mnorm(S - M, 1)
    if chk > 1e-20:
        def H(a, b, t, ph):
            uu = mp.expjpi(ph/mp.pi); c = 3 - a - b
            return mp.cos(t)*(E(a, a) - E(b, b)) + mp.sin(t)*(uu*E(a, b) + mp.conj(uu)*E(b, a)) + E(c, c)
        S = H(0, 1, t, d) + H(1, 2, t, d) + H(2, 0, t, d); chk = mp.mnorm(S - M, 1)
    say("  check: sum of the three events equals M0 (to)", float(chk), "(with I3 added?)")
    S2 = I3 + (S - (H(0,1,t,d)*0))  # not used
    h = mp.mpf('1e-12')
    shapes['one event: share (theta) of edge 1-2'] = (H(0, 1, t + h, d) - H(0, 1, t - h, d))/(2*h)
    shapes['one event: phase of edge 1-2'] = (H(0, 1, t, d + h) - H(0, 1, t, d - h))/(2*h)
    out[lab] = {}
    for nm, X in shapes.items():
        v = first_order(M, X)
        say(f"  {nm:52s}: |V_us|, |V_cb|, |V_ub| per unit size = {float(v['us']):.4f}, {float(v['cb']):.4f}, {float(v['ub']):.4f};"
            f" V_cb/V_us = {float(v['cb']/v['us']) if v['us'] > 1e-20 else float('inf'):.4f}, V_ub/V_us = {float(v['ub']/v['us']) if v['us'] > 1e-20 else float('inf'):.4f}")
        out[lab][nm] = dict(us=float(v['us']), cb=float(v['cb']), ub=float(v['ub']))
    # a complex hop on one edge with free phase phi: where does V_ub vanish?
    best = []
    for k in range(3600):
        phi = 2*mp.pi*k/3600
        X = mp.expjpi(phi/mp.pi)*E(0, 1) + mp.expjpi(-phi/mp.pi)*E(1, 0)
        v = first_order(M, X)
        best.append((float(v['ub']/v['us']), float(phi), float(v['cb']/v['us'])))
    best.sort()
    say("  hop 1-2 with phase phi: V_ub -> 0 at phi =", [round(b[1], 4) for b in best[:2]], "(rad);"
        " there V_cb/V_us =", round(best[0][2], 4), "; phi - d =", round(best[0][1] - float(d), 4),
        "; phi in units of pi:", round(best[0][1]/float(mp.pi), 4))
    # the phase that gives the guide ratio V_ub/V_us = 0.0164
    tgt = [b for b in best if abs(b[0] - 0.0164) < 0.002]
    say("  phases giving V_ub/V_us near 0.0164:", [(round(b[1], 4), round(b[2], 4)) for b in tgt[:6]])
    out[lab]['hop_zero_ub'] = best[:2]
say("\nguide (from memory): V_cb/V_us = 0.182, V_ub/V_us = 0.0164")
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
