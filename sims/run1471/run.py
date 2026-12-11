"""Run 1471: the three mirrors on the body's walk, in places."""
import json, itertools
import numpy as np
from lib import *
rng = np.random.default_rng(1471); L = (6, 6, 6); out = {}
a = rng.uniform(-1.2, 1.2, L); th = rng.uniform(-np.pi, np.pi, (3,) + L); V = rng.uniform(-1, 1, L)
states = [rnd(rng, L) for _ in range(3)]
# sanity: stepinv undoes step; plane wave gives weyl(p)
out['sanity_inverse'] = max(dist(stepinv(1, a, step(1, a, P, th, V), th, V), P) for P in states)
# ---- T1
e = {}
e['Gam U Gam U = 1 (turn field, link phases)'] = max(dist(step(1, a, Gam(a, step(1, a, Gam(a, P), th)), th), P) for P in states)
e['same, reversed order'] = max(dist(step(-1, a, Gam(a, step(-1, a, Gam(a, P), th)), th), P) for P in states)
def withV(sign):
    r = 0
    for P in states:
        f = np.exp(-1j*V)[..., None]; Q = (f*P[0], f*P[1])              # e^{-iV}
        Q = Gam(a, step(1, a, Gam(a, Q), th, V))
        g = np.exp(1j*V)[..., None]; Q = (g*Q[0], g*Q[1])
        Q = step(1, a, Q, th, sign*V)
        r = max(r, dist(Q, P))
    return r
e['with potential V, against the walk with -V'] = withV(-1)
e['with potential V, against the walk with +V (control)'] = withV(+1)
e['plain swap X U X U = 1 (control: the swap without the flip)'] = max(dist(step(1, a, Xs(step(1, a, Xs(P), th)), th), P) for P in states)
out['T1'] = e; print('T1', e)
# ---- T2
def push(th): return np.stack([-np.roll(inv_place(th[k]), -1, k) for k in range(3)])      # theta'_k(m) = -theta_k(-m - e_k)
e = {}
for sl, sv in itertools.product((1, -1), (1, -1)):
    a2 = inv_place(a); th2 = sl*push(th); V2 = sv*inv_place(V)
    r = max(dist(Kj(step(1, a, Kjinv(P), th, V)), Pi(step(1, a2, Pi(P), th2, V2))) for P in states)
    e[f'link phases {"+" if sl > 0 else "-"}carried, potential {"+" if sv > 0 else "-"}V'] = r
e['other order instead (control)'] = max(dist(Kj(step(1, a, Kjinv(P), th, V)), Pi(step(-1, inv_place(a), Pi(P), -push(th), -inv_place(V)))) for P in states)
out['T2'] = e; print('T2', e)
# ---- T3: the eight products, even turn field, no phases
ae = (a + inv_place(a))/2
ops = {'Pi': (Pi, Pi), 'Gam': (lambda P: Gam(ae, P), lambda P: Gam(ae, P)), 'Kj': (Kj, Kjinv)}
def compose(names):
    def f(P):
        for nm in reversed(names): P = ops[nm][0](P)
        return P
    def finv(P):
        for nm in names: P = ops[nm][1](P)
        return P
    return f, finv
cands = {}
for s in (1, -1):
    for und in (0, 1):
        for vn, (v, vi) in {'': (lambda P: P, lambda P: P), ' (pair turned a quarter)': (Jt, Jtinv), ' (pair swapped)': (Xs, Xs)}.items():
            if s == 1 and vn: continue
            base = (lambda P, s=s: stepinv(s, ae, P)) if und else (lambda P, s=s: step(s, ae, P))
            cands[f'{"same" if s > 0 else "other"} order{", undone" if und else ""}{vn}'] = (lambda P, v=v, vi=vi, base=base: v(base(vi(P))))
T3 = {}
for k in range(4):
    for names in itertools.combinations(['Pi', 'Gam', 'Kj'], k):
        f, finv = compose(list(names))
        hit = [cn for cn, c in cands.items() if max(dist(f(step(1, ae, finv(P))), c(P)) for P in states) < 1e-10]
        T3[' '.join(names) or '1'] = hit
out['T3'] = T3
for k, v in T3.items(): print('T3', k, '->', v)
# ---- T4: writing on plane waves
def Umat(s, mu, p):      # 4x4 complex at momentum p
    M = [UP[k]*np.exp(-1j*p[k]) + DN[k]*np.exp(1j*p[k]) for k in range(3)]
    w = M[0] @ M[1] @ M[2] if s > 0 else M[2] @ M[1] @ M[0]
    wi = np.linalg.inv(w)
    return np.block([[np.cos(mu)*w, -np.sin(mu)*wi], [np.sin(mu)*w, np.cos(mu)*wi]])
TY = np.kron(np.array([[0, -1j], [1j, 0]]), np.eye(2))
worst = 0; signs_ok = True; rows = []
for _ in range(40):
    p = rng.uniform(-1.2, 1.2, 3); mu = rng.uniform(0.2, 1.2)
    U = Umat(1, mu, p); lam, vec = np.linalg.eig(U)
    r = np.cos(p[0])*np.cos(p[1])*np.cos(p[2]) + np.sin(p[0])*np.sin(p[1])*np.sin(p[2])
    for l, v in zip(lam, vec.T):
        E = -np.angle(l); wv = (v.conj() @ TY @ v).real/(v.conj() @ v).real
        worst = max(worst, abs(wv - np.sin(mu)*r/np.sin(E)))
        h = 1e-6; lam2 = np.linalg.eigvals(Umat(1, mu + h, p)); E2 = -np.angle(lam2[np.argmin(np.abs(lam2 - l))])
        worst_fd = abs((E2 - E)/h - wv)
        rows.append(worst_fd)
out['T4_formula_error'] = worst; out['T4_finite_difference_error_max'] = max(rows)
# sign of the writing after each mirror, in places: a plane-wave eigenstate on the torus, uniform turn
mu = 0.6; am = np.full(L, mu); n = np.stack(np.meshgrid(*[np.arange(l) for l in L], indexing='ij'), -1)
ops = {'Pi': (Pi, Pi), 'Gam': (lambda P: Gam(am, P), lambda P: Gam(am, P)), 'Kj': (Kj, Kjinv)}
T4 = {}
def wr(P): return float((2*np.imag(np.sum(np.conj(P[0])*P[1])))/(np.sum(np.abs(P[0])**2) + np.sum(np.abs(P[1])**2)))
for pidx in [(1, 0, 0), (1, 2, 0), (1, 1, 1), (2, 1, 5)]:
    p = 2*np.pi*np.array(pidx)/np.array(L)
    lam, vec = np.linalg.eig(Umat(1, mu, p))
    v = vec[:, np.argmax(-np.angle(lam))]                                   # a state on the branch E > 0
    ph = np.exp(1j*(n @ p))[..., None]
    P0 = (ph*v[:2], ph*v[2:])
    w0 = wr(P0); wy = float((v.conj() @ TY @ v).real/(v.conj() @ v).real)
    for k in range(4):
        for names in itertools.combinations(['Pi', 'Gam', 'Kj'], k):
            f, _ = compose(list(names)); T4.setdefault(' '.join(names) or '1', []).append(round(wr(f(P0))/w0, 9))
    T4.setdefault('check: places formula against tau_y', []).append(round(w0/wy, 9))
out['T4_writing_ratio_after_mirror'] = T4
for k, v in T4.items(): print('T4', k, v)
print('T4 formula error', worst, 'fd', max(rows))
# ---- T5: the law at p and -p
d = 0
for _ in range(20):
    p = rng.uniform(-1, 1, 3)
    E1_ = np.sort(-np.angle(np.linalg.eigvals(Umat(1, 0.6, p)))); E2_ = np.sort(-np.angle(np.linalg.eigvals(Umat(1, 0.6, -p))))
    E3_ = np.sort(-np.angle(np.linalg.eigvals(Umat(-1, 0.6, -p))))
    d = max(d, np.abs(E1_ - E2_).max()); out['T5_same_as_other_order_at_minus_p'] = max(out.get('T5_same_as_other_order_at_minus_p', 0), float(np.abs(E1_ - E3_).max()))
out['T5_max_phase_difference_p_vs_minus_p'] = float(d); print('T5', d, out['T5_same_as_other_order_at_minus_p'])
json.dump(out, open('results.json', 'w'), indent=1)
