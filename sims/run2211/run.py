"""run2211: the deformation the construction gives, without the textbook ellipsoid.

(A) THE PILE: closest piles of u helium-4 units on the raster with twelve neighbours (FCC, x+y+z even), u = 1..60:
    exact (all optimal piles up to the 48 point symmetries and translations) for small u, a search above; each pile's
    mass quadrupole -> beta2, gamma.
(B) THE HOLONS' OWN U(3): the oscillator shell m = Sym^m(R^3) carries U(3); valence nucleons with four states per orbital
    state (two spins as the event of two, CRY-2006, times two kinds) fill the most symmetric spatial Young diagram
    [4,..,4,r]; its SU(3) content is computed exactly as a plethysm (Schur function of the shell's monomials); the irrep of
    largest C2 is Elliott's leading irrep -> beta2, gamma. Pseudo-SU(3) for heavy nuclei as a reading.
(C) Both against B(E2) betas from registry/data (read only) and against run 2209 if out.

Writes only in sims/run2211/.
"""
import csv
import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np
from scipy.signal import convolve2d

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


# ============================================================ (A) the pile
NB = np.array([v for v in itertools.product((-1, 0, 1), repeat=3) if sum(abs(t) for t in v) == 2], dtype=np.int64)
assert len(NB) == 12
B = 1024
OFF = 512


def enc(x, y, z):
    return ((x + OFF) * B + (y + OFF)) * B + (z + OFF)


NBK = [int(dx * B * B + dy * B + dz) for dx, dy, dz in NB]


def dec(k):
    z = k % B - OFF
    y = (k // B) % B - OFF
    x = k // (B * B) - OFF
    return x, y, z


SYM = []
for perm in itertools.permutations(range(3)):
    for sg in itertools.product((1, -1), repeat=3):
        M = np.zeros((3, 3), dtype=np.int64)
        for i in range(3):
            M[i, perm[i]] = sg[i]
        SYM.append(M)
SYM = np.array(SYM)  # 48


def canon(keys):
    P = np.array([dec(k) for k in keys], dtype=np.int64)          # (k,3)
    T = np.einsum('tij,kj->tki', SYM, P)                           # (48,k,3)
    code = (T[..., 0] + OFF) * B * B + (T[..., 1] + OFF) * B + (T[..., 2] + OFF)
    mn = code.argmin(axis=1)
    base = T[np.arange(48), mn]                                    # (48,3)
    T2 = T - base[:, None, :]
    code2 = np.sort((T2[..., 0] + OFF) * B * B + (T2[..., 1] + OFF) * B + (T2[..., 2] + OFF), axis=1)
    best = min(range(48), key=lambda t: tuple(code2[t]))
    return tuple(int(c) for c in code2[best])


def contacts(keys):
    s = set(keys)
    return sum(1 for k in s for d in NBK if k + d in s) // 2


def frontier(s):
    cnt = {}
    for k in s:
        for d in NBK:
            v = k + d
            if v not in s:
                cnt[v] = cnt.get(v, 0) + 1
    return cnt


def degrees(s):
    return {k: sum(1 for d in NBK if k + d in s) for k in s}


def shape(keys, u=None):
    """Quadrupole of the centres. Returns beta2 (standard, R0 = 1.2 A^(1/3), d from the density), gamma (deg),
    beta_c (centres only, R^2 = 5/3 <r^2>), eigenvalues."""
    P = np.array([dec(k) for k in keys], dtype=float) / math.sqrt(2.0)   # touching distance 1
    u = len(P)
    P = P - P.mean(axis=0)
    r2 = (P ** 2).sum(axis=1)
    Q = 3 * np.einsum('ki,kj->ij', P, P) - np.eye(3) * r2.sum()
    q = np.sort(np.linalg.eigvalsh(Q))
    Qm = math.sqrt(2.0 / 3.0 * (q ** 2).sum())
    # gamma: label so that q3 is the eigenvalue of largest |.|, sign decides; standard: gamma in [0,60]
    # q_k ~ cos(gamma - 2 pi k/3). With eigenvalues sorted a<=b<=c: gamma = atan2(sqrt3 (b - a), 2c - a - b)... use formula
    a, b, c = q
    if Qm < 1e-12:
        gam = 0.0
    else:
        gam = math.degrees(math.atan2(math.sqrt(3) * (b - a), (2 * c - a - b)))
    A = 4 * u
    d = 1.2 * (16 * math.pi * math.sqrt(2) / 3) ** (1 / 3)              # fm, touching distance from the density
    Q0 = 4 * d * d * Qm                                                    # fm^2, 4 nucleons a unit
    beta = math.sqrt(5 * math.pi) * Q0 / (3 * A * 1.44 * A ** (2 / 3))
    beta_c = math.sqrt(5 * math.pi) * Qm / (5 * r2.sum()) if r2.sum() > 0 else 0.0
    return beta, gam, beta_c, q


def classify(beta, gam):
    if beta < 0.02:
        return 'sph'
    if gam < 15:
        return 'prol'
    if gam > 45:
        return 'obl'
    return 'triax'


# ---------- exact enumeration: all piles of n sites with contacts >= Lb, grown site by site through piles above a bound
def exact_optimal(n, Lb, cap=3_000_000):
    L = [0] * (n + 1)
    L[n] = Lb
    for k in range(n, 1, -1):
        L[k - 1] = L[k] - (2 * L[k]) // k
    L = [max(0, x) for x in L]
    level = {canon([enc(0, 0, 0)]): 0}
    for k in range(1, n):
        nxt = {}
        for key, c in level.items():
            s = set(key)
            for v, dv in frontier(s).items():
                if c + dv >= L[k + 1]:
                    ck = canon(list(s) + [v])
                    if ck not in nxt:
                        nxt[ck] = c + dv
        level = nxt
        if len(level) > cap:
            return None, None
    best = max(level.values())
    opt = [k for k, c in level.items() if c == best]
    return best, opt


# ---------- search for larger u
def seeds(u, rng):
    centres = [(0, 0, 0), (1, 0, 0), (0.5, 0.5, 0.5), (0.5, 0.5, 0), (1 / 3, 1 / 3, 2 / 3), (0.25, 0.25, 0.25)]
    R = int(math.ceil((u * 2) ** (1 / 3))) + 3
    sites = [(x, y, z) for x in range(-R, R + 1) for y in range(-R, R + 1) for z in range(-R, R + 1) if (x + y + z) % 2 == 0]
    out = []
    for cx, cy, cz in centres:
        for aniso in [(1, 1, 1), (1, 1, 1.3), (1.3, 1, 1), (1, 1, 0.8)]:
            dd = sorted(sites, key=lambda p: (aniso[0] * (p[0] - cx) ** 2 + aniso[1] * (p[1] - cy) ** 2
                                              + aniso[2] * (p[2] - cz) ** 2 + 1e-6 * rng.random()))
            out.append([enc(*p) for p in dd[:u]])
    return out


def improve(keys, rng, steps=4000):
    """Local search with single-site moves (incremental degrees); returns the best contact count and pile."""
    s = set(keys)
    deg = {k: 0 for k in s}
    fr = {}
    for k in s:
        for d in NBK:
            w = k + d
            if w in s:
                deg[k] += 1
            else:
                fr[w] = fr.get(w, 0) + 1
    c = sum(deg.values()) // 2
    best, bests = c, set(s)

    def remove(r):
        dr = deg.pop(r)
        s.remove(r)
        for d in NBK:
            w = r + d
            if w in s:
                deg[w] -= 1
            else:
                fr[w] -= 1
                if fr[w] == 0:
                    del fr[w]
        if dr:
            fr[r] = dr
        return dr

    def add(a):
        da = fr.pop(a, 0)
        for d in NBK:
            w = a + d
            if w in s:
                deg[w] += 1
            else:
                fr[w] = fr.get(w, 0) + 1
        s.add(a)
        deg[a] = da
        return da

    for _ in range(steps):
        dmin = min(deg.values())
        lows = [k for k, d in deg.items() if d <= dmin + (1 if rng.random() < 0.3 else 0)]
        r = rng.choice(lows)
        dr = remove(r)
        dmax = max(fr.values())
        highs = [k for k, d in fr.items() if d == dmax and k != r] or [r]
        a = rng.choice(highs)
        da = fr[a]
        if da >= dr or rng.random() < 0.03:
            add(a)
            c += da - dr
        else:
            add(r)
        if c > best:
            best, bests = c, set(s)
    return best, bests


def plateau(start_keys, cval, cap=400, rng=None):
    """Distinct piles with the same contact count reachable by single-site moves (a sample of the ties)."""
    seen = {canon(list(start_keys)): list(start_keys)}
    queue = [list(start_keys)]
    while queue and len(seen) < cap:
        keys = queue.pop(rng.randrange(len(queue)) if rng else 0)
        s = set(keys)
        deg = {k: sum(1 for d in NBK if k + d in s) for k in s}
        fr = frontier(s)
        for r in keys:
            nr = set(r + d for d in NBK)
            for a, fa in fr.items():
                da = fa - (1 if a in nr else 0)
                if da == deg[r]:
                    nk = [k for k in keys if k != r] + [a]
                    ck = canon(nk)
                    if ck not in seen:
                        seen[ck] = nk
                        queue.append(nk)
                        if len(seen) >= cap:
                            break
                elif da > deg[r]:
                    raise RuntimeError('found a better pile in plateau walk')
            if len(seen) >= cap:
                break
    return seen


# ============================================================ measured betas (read only)
def measured_betas():
    G = csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_gammas.csv')))
    be2 = {}
    for r in G:
        try:
            z, n = int(r['z']), int(r['n'])
        except ValueError:
            continue
        if z % 2 or n % 2 or r['start_level_jp'].strip() != '2+' or r['end_level_idx'] != '0' or not r['b_e2']:
            continue
        e = float(r['start_level_energy'])
        if (z, n) not in be2 or e < be2[(z, n)][0]:
            be2[(z, n)] = (e, float(r['b_e2']))
    Lv = csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_levels.csv')))
    q2 = {}
    lowest2 = {}
    for r in Lv:
        try:
            z, n = int(r['z']), int(r['n'])
        except ValueError:
            continue
        if z % 2 or n % 2 or r['jp'].strip() != '2+':
            continue
        e = float(r['energy']) if r['energy'] else 1e9
        if (z, n) not in lowest2 or e < lowest2[(z, n)][0]:
            lowest2[(z, n)] = (e, r['electric_quadrupole'])
    for k, (e, qv) in lowest2.items():
        if qv:
            q2[k] = float(qv)
    Gs = csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv')))
    bind = {}
    for r in Gs:
        try:
            bind[(int(r['z']), int(r['n']))] = float(r['binding'])
        except ValueError:
            pass
    out = {}
    for (z, n), (e, bw) in be2.items():
        A = z + n
        Bdown = bw * 0.0594 * A ** (4 / 3)               # e^2 fm^4
        beta = 4 * math.pi * math.sqrt(5 * Bdown) / (3 * z * 1.44 * A ** (2 / 3))
        out[(z, n)] = dict(beta=beta, E2=e, BWu=bw, Q2=q2.get((z, n)), bind=bind.get((z, n)))
    return out


def measured_for_A(meas, A):
    cands = [(z, n) for (z, n) in meas if z + n == A]
    if not cands:
        return None
    if (A // 2, A // 2) in cands:
        return (A // 2, A // 2)
    cands = [c for c in cands if meas[c]['bind'] is not None]
    if not cands:
        return None
    return max(cands, key=lambda c: meas[c]['bind'])


# ============================================================ (B) U(3) of the oscillator shell
def shell_states(N):
    return [(nz, nx, N - nz - nx) for nz in range(N, -1, -1) for nx in range(N - nz, -1, -1)]


def poly_e(states, kmax):
    """e_k of the monomials x^state, k = 0..kmax, as 2D arrays P[a,b] (exponents of x1, x2; x3 implied)."""
    N = sum(states[0])
    D = N * kmax
    E = [np.zeros((D + 1, D + 1), dtype=np.int64) for _ in range(kmax + 1)]
    E[0][0, 0] = 1
    for (a, b, c) in states:
        for k in range(kmax, 0, -1):
            sh = np.zeros_like(E[k])
            sh[a:, b:] = E[k - 1][:D + 1 - a, :D + 1 - b]
            E[k] = E[k] + sh
    return E


def mul(P, Q):
    R = convolve2d(P, Q)
    return R


def schur_plethysm(states, f):
    """s_f evaluated on the monomials of `states` (a U(Omega) irrep restricted to U(3)), as a 2D array."""
    Omega = len(states)
    fc = [sum(1 for x in f if x > i) for i in range(f[0])] if f else []   # conjugate
    if not fc:
        P = np.zeros((1, 1), dtype=np.int64)
        P[0, 0] = 1
        return P
    if fc[0] > Omega:
        return None
    E = poly_e(states, Omega)
    m = len(fc)

    def e(k):
        if k < 0 or k > Omega:
            return None
        return E[k]

    total = None
    for perm in itertools.permutations(range(m)):
        sgn = 1
        p = list(perm)
        for i in range(m):
            for j in range(i + 1, m):
                if p[i] > p[j]:
                    sgn = -sgn
        term = np.ones((1, 1), dtype=np.int64)
        ok = True
        for i in range(m):
            ek = e(fc[i] - i + p[i])
            if ek is None:
                ok = False
                break
            term = mul(term, ek)
        if not ok:
            continue
        term = sgn * term
        if total is None:
            total = term.copy()
        else:
            sh = (max(total.shape[0], term.shape[0]), max(total.shape[1], term.shape[1]))
            t2 = np.zeros(sh, dtype=np.int64)
            t2[:total.shape[0], :total.shape[1]] += total
            t2[:term.shape[0], :term.shape[1]] += term
            total = t2
    return total


def su3_content(P, D):
    """Decompose a symmetric polynomial of total degree D in 3 variables (2D array of x1, x2 exponents) into
    Schur polynomials s_(a,b,c); return {(lambda, mu): multiplicity}."""
    # multiply by Vandermonde (x1-x2)(x1-x3)(x2-x3) = sum over S3 sign x^{sigma(2,1,0)}
    res = {}
    for a in range(D, -1, -1):
        for b in range(min(a, D - a), -1, -1):
            c = D - a - b
            if c > b:
                continue
            # coefficient of x^(a+2, b+1, c) in P * a_delta
            tgt = (a + 2, b + 1, c)
            coef = 0
            for perm, sg in [((2, 1, 0), 1), ((2, 0, 1), -1), ((1, 2, 0), -1), ((1, 0, 2), 1), ((0, 2, 1), 1), ((0, 1, 2), -1)]:
                e1, e2, e3 = tgt[0] - perm[0], tgt[1] - perm[1], tgt[2] - perm[2]
                if min(e1, e2, e3) < 0:
                    continue
                if e1 < P.shape[0] and e2 < P.shape[1]:
                    coef += sg * int(P[e1, e2])
            if coef:
                res[(a - b, b - c)] = coef
    return res


def C2(l, m):
    return l * l + m * m + l * m + 3 * l + 3 * m


def leading(content):
    mx = max(C2(*k) for k in content)
    return mx, sorted([k for k in content if C2(*k) == mx], reverse=True)


def young(n, per):
    """most symmetric spatial diagram for n particles with `per` states per orbital: rows of length <= per."""
    rows = [per] * (n // per)
    if n % per:
        rows.append(n % per)
    return rows


def filling_irrep(states, n, per):
    occ = []
    for s in states:
        for _ in range(per):
            occ.append(s)
    occ = occ[:n]
    Nz = sum(s[0] for s in occ)
    Nx = sum(s[1] for s in occ)
    Ny = sum(s[2] for s in occ)
    return (Nz - Nx, Nx - Ny)


def N0_of(Z, N):
    """sum over nucleons of (N_i + 3/2), filling oscillator shells for each kind separately."""
    tot = 0.0
    for n in (Z, N):
        left, sh = n, 0
        while left > 0:
            cap = (sh + 1) * (sh + 2)
            take = min(cap, left)
            tot += take * (sh + 1.5)
            left -= take
            sh += 1
    return tot


def beta_su3(l, m, N0, quantum=True):
    if quantum:
        b = math.sqrt(4 * math.pi / 5) * math.sqrt(C2(l, m) + 3) / N0
        g = math.degrees(math.atan2(math.sqrt(3) * (m + 1), 2 * l + m + 3))
    else:
        b = math.sqrt(4 * math.pi / 5) * math.sqrt(l * l + l * m + m * m) / N0
        g = math.degrees(math.atan2(math.sqrt(3) * m, 2 * l + m)) if (l or m) else 0.0
    return b, g


# ============================================================ main
def main():
    t0 = time.time()
    rng = random.Random(2211)
    meas = measured_betas()
    say('# run2211 out.txt')
    say('measured even-even nuclei with B(E2; 2+_1 -> 0+) in the table:', len(meas))

    # ---- (A) exact for small u
    say('\n## (A) closest piles of helium-4 units on the raster with twelve neighbours')
    say('beta2 = sqrt(5 pi) Q /(3 A R0^2), R0 = 1.2 A^(1/3), touching distance d = 3.447 fm from the density; gamma 0 prolate, 60 oblate')
    say('known chart counts _PAIRS_COUNTED (src/python/physics/nucleus.py):', [0, 0, 1, 3, 6, 8, 12, 15, 18, 21, 24])
    results = {}
    NEX = int(os.environ.get('NEX', '18'))
    # lower bounds from a quick search first
    lb = {1: 0}
    best_piles = {1: [[enc(0, 0, 0)]]}
    for u in range(2, 61):
        bc, bk = -1, None
        for sd in seeds(u, rng)[::4]:
            c, s = improve(sd, rng, steps=400)
            if c > bc:
                bc, bk = c, s
        lb[u] = bc
        best_piles[u] = [list(bk)]
    say('search lower bounds P(u), u = 1..60:', [lb[u] for u in range(1, 61)])
    say('time', round(time.time() - t0, 1))

    # check of the pruning: with bound 0 the growth lists every connected pile (a connected pile always has a site whose
    # removal leaves it connected), so the full maximum and the full set of optimal piles are known for small u
    for u in range(2, 9):
        bf, of = exact_optimal(u, 0, cap=5_000_000)
        bp, op = exact_optimal(u, lb[u])
        say(f'check u={u}: all connected piles -> max {bf}, {len(of)} optimal; pruned search -> {bp}, {len(op)}; same set: {set(of) == set(op)}')
    exact = {}
    for u in range(2, NEX + 1):
        t1 = time.time()
        best, opt = exact_optimal(u, lb[u])
        if best is None:
            say(f'u={u}: exact enumeration over cap; stop')
            break
        exact[u] = (best, opt)
        say(f'u={u}: exact max pairs {best} (search {lb[u]}), optimal piles up to symmetry: {len(opt)}  [{time.time() - t1:.1f}s]')
        lb[u] = best

    say('\nu  A   pairs  #opt  shapes of the optimal piles: beta2 (gamma deg) class ; beta_c (centres only)')
    rows = []
    for u in range(1, 61):
        A = 4 * u
        if u == 1:
            rows.append(dict(u=1, A=4, pairs=0, nopt=1, exact=True, betas=[0.0], gammas=[0.0], classes=['sph']))
            continue
        if u in exact:
            piles = [list(k) for k in exact[u][1]]
            nopt = len(piles)
            ex = True
            pairs = exact[u][0]
        else:
            # refine the search, then sample ties on the plateau
            bc, bk = lb[u], best_piles[u][0]
            for sd in seeds(u, rng)[1::3]:
                c, s = improve(sd, rng, steps=1500)
                if c > bc:
                    bc, bk = c, s
            # also grow from the previous best piles
            for prev in rows[-1]['piles'][:20] if rows and 'piles' in rows[-1] else []:
                s = set(prev)
                fr = frontier(s)
                dm = max(fr.values())
                for a, da in fr.items():
                    if da == dm:
                        c = contacts(s | {a})
                        if c > bc:
                            bc, bk = c, s | {a}
                        break
            try:
                pl = plateau(list(bk), bc, cap=300 if u < 40 else 150, rng=rng)
            except RuntimeError:
                c, s = improve(list(bk), rng, steps=3000)
                bc, bk = max((bc, bk), (c, s), key=lambda t: t[0])
                pl = {canon(list(bk)): list(bk)}
            piles = list(pl.values())
            nopt = len(piles)
            ex = False
            pairs = bc
        sh = [shape(p) for p in piles]
        betas = [s[0] for s in sh]
        gammas = [s[1] for s in sh]
        cls = [classify(b, g) for b, g in zip(betas, gammas)]
        rows.append(dict(u=u, A=A, pairs=pairs, nopt=nopt, exact=ex, betas=betas, gammas=gammas, classes=cls,
                         beta_c=[s[2] for s in sh], piles=piles[:40]))
        cc = {k: cls.count(k) for k in ('sph', 'prol', 'triax', 'obl') if cls.count(k)}
        show = sorted(set((round(b, 3), round(g)) for b, g in zip(betas, gammas)))[:6]
        say(f'{u:2d} {A:3d} {pairs:4d} {nopt:5d}{"" if ex else "+"}  beta {min(betas):.3f}..{max(betas):.3f} mean {np.mean(betas):.3f}'
            f'  {cc}  e.g. {show}')
    say('("+" after the count: a sample of ties reached by single-site moves from the best pile found, capped; not all ties)')
    say('time', round(time.time() - t0, 1))

    # ---- compare with measured
    say('\n## (A) against measured |beta2| from B(E2) (A = 4u; N = Z where measured, else the most bound even-even isobar)')
    xs, ys, ysm = [], [], []
    say(' u   A  nucleus   meas|b2|  Q(2+) b   pile beta min..max (mean)  classes')
    for r in rows:
        zn = measured_for_A(meas, r['A'])
        if zn is None:
            continue
        m = meas[zn]
        q = m['Q2']
        say(f"{r['u']:2d} {r['A']:3d}  Z{zn[0]:3d} N{zn[1]:3d}  {m['beta']:.3f}   {'' if q is None else q:>6}   "
            f"{min(r['betas']):.3f}..{max(r['betas']):.3f} ({np.mean(r['betas']):.3f})  "
            f"{ {k: r['classes'].count(k) for k in set(r['classes'])} }")
        r['meas'] = dict(Z=zn[0], N=zn[1], beta=m['beta'], Q2=q)
        if r['u'] >= 5:
            xs.append(np.mean(r['betas']))
            ysm.append(min(r['betas']))
            ys.append(m['beta'])
    if len(xs) > 3:
        say('correlation over u >= 5 of measured |beta2| with the pile mean beta: %.3f; with the pile min beta: %.3f; n = %d'
            % (np.corrcoef(xs, ys)[0, 1], np.corrcoef(ysm, ys)[0, 1], len(xs)))
        say('mean pile beta (u >= 20): %.3f; mean measured (same u): %.3f' % (
            np.mean([x for x, r in zip(xs, [r for r in rows if 'meas' in r and r['u'] >= 5]) if r['u'] >= 20]),
            np.mean([y for y, r in zip(ys, [r for r in rows if 'meas' in r and r['u'] >= 5]) if r['u'] >= 20])))

    # ---- (B) Elliott SU(3) exact
    say('\n## (B) SU(3) of the oscillator shell (Sym^m(R^3) of the holons), exact plethysm')
    say('four states per orbital state (two spins as the event of two x two kinds); spatial diagram [4,..,4,r];')
    say('leading = largest C2 = l^2 + m^2 + l m + 3 l + 3 m; beta = sqrt(4 pi/5) sqrt(C2 + 3)/N0 (Draayer; classical in brackets)')
    light = [('O-16', 8, 8), ('Ne-20', 10, 10), ('Mg-24', 12, 12), ('Si-28', 14, 14), ('S-32', 16, 16), ('Ar-36', 18, 18),
             ('Ca-40', 20, 20), ('Ti-44', 22, 22), ('Cr-48', 24, 24), ('Fe-52', 26, 26), ('Ni-56', 28, 28),
             ('Zn-60', 30, 30), ('Ge-64', 32, 32), ('Se-68', 34, 34), ('Kr-72', 36, 36), ('Sr-76', 38, 38),
             ('Zr-80', 40, 40)]
    shells = {1: (2, 8), 2: (8, 20), 3: (20, 40), 4: (40, 70)}
    Bres = []
    for name, Z, N in light:
        A = Z + N
        sh = [k for k, (lo, hi) in shells.items() if lo <= Z < hi or (Z == hi and False)]
        if Z in (8, 20):
            sh_n = 1 if Z == 8 else 2
            nval = 2 * (Z - shells[sh_n][0])   # closed shell: full
        else:
            sh_n = sh[0]
            nval = 2 * (Z - shells[sh_n][0])
        states = shell_states(sh_n)
        Omega = len(states)
        f = young(nval, 4)
        P = schur_plethysm(states, f)
        cont = su3_content(P, sh_n * nval)
        mx, lead = leading(cont)
        fill = filling_irrep(states, nval, 4)
        N0 = N0_of(Z, N)
        bq, gq = beta_su3(*lead[0], N0)
        bcl, gcl = beta_su3(*lead[0], N0, quantum=False)
        dim_check = sum(mult * (l + 1) * (mm + 1) * (l + mm + 2) // 2 for (l, mm), mult in cont.items())
        zn = (Z, N)
        mb = meas.get(zn)
        top = sorted(cont.items(), key=lambda kv: -C2(*kv[0]))[:4]
        say(f'{name:6s} shell {sh_n} n={nval:2d} [f]={f} dim {dim_check}  leading {lead} C2={mx}  filling {fill}  '
            f'beta {bq:.3f} ({bcl:.3f}) gamma {gq:.1f}  | next {top}  | measured |b2| '
            f'{"-" if not mb else round(mb["beta"], 3)} Q(2+) {"-" if not mb else mb["Q2"]}')
        Bres.append(dict(name=name, Z=Z, N=N, shell=sh_n, n=nval, f=f, leading=lead, C2=mx, filling=fill,
                         beta=bq, gamma=gq, beta_classical=bcl, meas=None if not mb else mb['beta'],
                         Q2=None if not mb else mb['Q2']))
    # pile for the same nuclei
    say('\nsame nuclei, the pile (u = A/4):')
    for b in Bres:
        u = (b['Z'] + b['N']) // 4
        r = rows[u - 1]
        say(f"  {b['name']:6s} pile beta {min(r['betas']):.3f}..{max(r['betas']):.3f} classes "
            f"{ {k: r['classes'].count(k) for k in set(r['classes'])} }  | SU(3) {b['leading']} beta {b['beta']:.3f}  | meas {b['meas']}")

    # ---- pseudo-SU(3), a reading
    say('\n## (B2) pseudo-SU(3) for heavy even-even nuclei (a reading): per kind, normal-parity valence in the pseudo shell,')
    say('two states per pseudo-orbital (spin), share in normal parity = normal states / all states of the shell (uniform; put in);')
    say('lambda scaled by (N~+1)/N~ per kind (Draayer, from memory); proton and neutron irreps added (stretched); beta as above.')
    pshell_p = [(50, 82, 3, 20, 12), (82, 126, 4, 30, 14)]
    pshell_n = [(50, 82, 3, 20, 12), (82, 126, 4, 30, 14), (126, 184, 5, 42, 16)]
    heavy = [('Sm-150', 62, 88), ('Sm-152', 62, 90), ('Sm-154', 62, 92), ('Gd-156', 64, 92), ('Gd-158', 64, 94),
             ('Gd-160', 64, 96), ('Dy-160', 66, 94), ('Dy-162', 66, 96), ('Dy-164', 66, 98), ('Er-166', 68, 98),
             ('Er-168', 68, 100), ('Yb-172', 70, 102), ('Yb-174', 70, 104), ('Hf-178', 72, 106), ('W-182', 74, 108),
             ('W-186', 74, 112), ('Os-190', 76, 114), ('Pt-196', 78, 118), ('Pb-208', 82, 126), ('Ra-226', 88, 138),
             ('Th-232', 90, 142), ('U-234', 92, 142), ('U-238', 92, 146), ('Pu-240', 94, 146), ('Pu-244', 94, 150),
             ('Cm-248', 96, 152), ('Sn-120', 50, 70), ('Ba-140', 56, 84), ('Nd-144', 60, 84), ('Nd-150', 60, 90)]
    cache = {}

    def kind_irrep(n, shells_):
        for lo, hi, Nt, normal, intr in shells_:
            if lo <= n < hi:
                v = n - lo
                nn = int(round(v * normal / (normal + intr) / 2.0)) * 2
                nn = min(nn, normal)
                key = (Nt, nn)
                if key not in cache:
                    st = shell_states(Nt)
                    f = young(nn, 2)
                    P = schur_plethysm(st, f)
                    cont = su3_content(P, Nt * nn)
                    cache[key] = leading(cont)
                mx, lead = cache[key]
                return Nt, nn, lead
        return None, 0, [(0, 0)]

    hx, hy = [], []
    for name, Z, N in heavy:
        Ntp, npn, lp = kind_irrep(Z, pshell_p)
        Ntn, nnn, ln = kind_irrep(N, pshell_n)
        best = None
        for a in lp:
            for b in ln:
                sp = (Ntp + 1) / Ntp if Ntp else 1
                sn = (Ntn + 1) / Ntn if Ntn else 1
                lam = a[0] * sp + b[0] * sn
                mu = a[1] * sp + b[1] * sn
                c2 = lam * lam + mu * mu + lam * mu + 3 * lam + 3 * mu
                if best is None or c2 > best[0]:
                    best = (c2, lam, mu, a, b)
        c2, lam, mu, a, b = best
        N0 = N0_of(Z, N)
        beta = math.sqrt(4 * math.pi / 5) * math.sqrt(c2 + 3) / N0 if (lam or mu) else 0.0
        gam = math.degrees(math.atan2(math.sqrt(3) * (mu + 1), 2 * lam + mu + 3))
        mb = meas.get((Z, N))
        say(f'{name:7s} pi: N~={Ntp} n={npn} {a}  nu: N~={Ntn} n={nnn} {b}  scaled ({lam:.1f},{mu:.1f})  beta {beta:.3f} '
            f'gamma {gam:.1f}  | measured {"-" if not mb else round(mb["beta"], 3)}')
        if mb:
            hx.append(beta)
            hy.append(mb['beta'])
    if len(hx) > 3:
        say('pseudo-SU(3) vs measured: correlation %.3f, mean ratio %.2f, n = %d' % (
            np.corrcoef(hx, hy)[0, 1], np.mean(np.array(hx) / np.array(hy)), len(hx)))
        # pile on the same nuclei
        px = []
        for name, Z, N in heavy:
            if (Z, N) in meas and (Z + N) % 4 == 0 and (Z + N) // 4 <= 60:
                px.append((name, np.mean(rows[(Z + N) // 4 - 1]['betas']), meas[(Z, N)]['beta']))
        say('pile (A divisible by 4) on the same heavy nuclei:', [(n, round(a, 3), round(b, 3)) for n, a, b in px])

    # ---- run 2209
    p2209 = os.path.join(ROOT, 'sims/run2209/out.txt')
    say('\n## (C) run 2209 out.txt present:', os.path.exists(p2209))

    with open(os.path.join(HERE, 'out.txt'), 'w') as fh:
        fh.write('\n'.join(OUT) + '\n')
    js = dict(rows=[{k: v for k, v in r.items() if k != 'piles'} for r in rows], su3=Bres)
    with open(os.path.join(HERE, 'results.json'), 'w') as fh:
        json.dump(js, fh, default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o))
    # keep the optimal piles (sites) for small u
    with open(os.path.join(HERE, 'piles.json'), 'w') as fh:
        json.dump({str(r['u']): [[dec(k) for k in p] for p in r.get('piles', [])[:10]] for r in rows}, fh)
    say('total time', round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
