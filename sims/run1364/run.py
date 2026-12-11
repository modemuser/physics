"""Run 1364: rotor walks on the net of eight steps, and the product (lazy) form. Python only.
Whole numbers for the walks (integers); floats only for G (sparse solve), the fits and the fair-walk baseline."""
import json, sys, itertools, random
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl
from multiprocessing import Pool

SIGN = lambda b: 1 if b == 0 else -1

def counter_order(perm):
    """perm = axes from fastest to slowest; pointer = 3-digit binary counter; sign + for digit 0."""
    out = []
    for k in range(8):
        bits = [(k >> j) & 1 for j in range(3)]  # digit j: j=0 fastest
        s = [0, 0, 0]
        for j, ax in enumerate(perm):
            s[ax] = SIGN(bits[j])
        out.append(tuple(s))
    return out

def gray_order():
    out = []
    for k in range(8):
        g = k ^ (k >> 1)
        out.append((SIGN(g & 1), SIGN((g >> 1) & 1), SIGN((g >> 2) & 1)))
    return out

def random_order(seed):
    o = counter_order((0, 1, 2)); random.Random(seed).shuffle(o); return o

ORDERS = {
    'a_xyz': counter_order((0, 1, 2)),
    'b_yzx': counter_order((1, 2, 0)), 'b_zxy': counter_order((2, 0, 1)),
    'b_xzy': counter_order((0, 2, 1)), 'b_zyx': counter_order((2, 1, 0)), 'b_yxz': counter_order((1, 0, 2)),
    'c_gray': gray_order(),
    'd_rand1': random_order(1), 'd_rand2': random_order(2), 'd_rand3': random_order(3),
    'e_a_reversed': counter_order((0, 1, 2))[::-1],
}

def fair_G(R, kind):
    """expected visits of the fair walk from the origin, interior |c|<R; floats."""
    m = 2 * R - 1
    if kind == 'eight':
        T = sp.diags([0.5, 0.5], [-1, 1], shape=(m, m), format='csr')
    else:
        T = sp.diags([0.25, 0.5, 0.25], [-1, 0, 1], shape=(m, m), format='csr')
    P = sp.kron(sp.kron(T, T), T, format='csc')
    A = (sp.identity(m ** 3, format='csc') - P).tocsc()
    e0 = np.zeros(m ** 3); c = R - 1
    e0[(c * m + c) * m + c] = 1.0
    g = spl.spsolve(A, e0)
    return g.reshape(m, m, m)

# ---------------- part 1 and 2: eight-step rotor ----------------
def run_eight(args):
    name, R, nmax, init, G = args
    order = ORDERS[name]
    S = 2 * R + 1
    idx = lambda x, y, z: ((x + R) * S + (y + R)) * S + (z + R)
    dI = [idx(*s) - idx(0, 0, 0) for s in order]
    N = S ** 3
    visits = [0] * N
    if init == 'zero':
        ptr = [0] * N
        p0 = None
    else:
        rng = random.Random(77)
        ptr = [rng.randrange(8) for _ in range(N)]
    p0 = list(ptr)
    dep = [0] * (N * 8)  # departures per place per pointer position
    L = [0, 0, 0]; E = [0, 0, 0]
    cps = [c for c in (100, 300, 1000, 3000, 10000, 30000, 100000) if c <= nmax]
    snaps = []
    steps_total = 0
    c0 = R
    for n in range(1, cps[-1] + 1):
        x = y = z = 0
        while True:
            i = idx(x, y, z)
            visits[i] += 1
            p = ptr[i]; ptr[i] = (p + 1) & 7
            dep[i * 8 + p] += 1
            sx, sy, sz = order[p]
            L[0] += y * sz - z * sy; L[1] += z * sx - x * sz; L[2] += x * sy - y * sx
            x += sx; y += sy; z += sz
            steps_total += 1
            if x == R or x == -R or y == R or y == -R or z == R or z == -R:
                E[0] += x; E[1] += y; E[2] += z
                break
        if n in cps:
            v = np.array(visits, dtype=np.int64).reshape(S, S, S)[1:-1, 1:-1, 1:-1]
            snaps.append(analyse(v, n, G, list(L), list(E), R))
    # identity at the end (part 4)
    ident = identity_check(visits, dep, p0, order, R, S, cps[-1], G)
    return dict(name=name, R=R, init=init, snaps=snaps, identity=ident, steps=steps_total)

def mirror_stats(v, R):
    m = 2 * R - 1
    out = {}
    for ax, nm in enumerate('xyz'):
        f = np.flip(v, axis=ax)
        d = v - f
        out['mirror_max_' + nm] = int(np.abs(d).max())
    full = np.flip(v)  # all three: x->-x,y->-y,z->-z
    out['mirror_max_all'] = int(np.abs(v - full).max())
    r = np.arange(-(R - 1), R)
    out['dipole'] = [int((v.sum(axis=(1, 2)) * r).sum()), int((v.sum(axis=(0, 2)) * r).sum()), int((v.sum(axis=(0, 1)) * r).sum())]
    return out

def analyse(v, n, G, L, E, R):
    disc = v - n * G
    a = np.unravel_index(np.abs(disc).argmax(), disc.shape)
    c = R - 1
    d = dict(n=n, disc_max=float(np.abs(disc).max()), disc_at=[int(t - c) for t in a],
             disc_origin=float(disc[c, c, c]), disc_l1_over_n=float(np.abs(disc).sum() / n),
             L=L, L_per_n=[l / n for l in L], E=E, E_per_n=[e / n for e in E])
    d.update(mirror_stats(v, R))
    return d

def identity_check(visits, dep, p0, order, R, S, n, G):
    """v(x) = n[x=0] + sum_s d(x-s, s) with d = departures by step s; d = ceil((v-o)/8), o=(k-p0)%8.
    Integer checks over all interior places; also e = d - v/8, correction = sum_in e."""
    V = np.array(visits, dtype=np.int64).reshape(S, S, S)
    D = np.array(dep, dtype=np.int64).reshape(S, S, S, 8)
    P0 = np.array(p0, dtype=np.int64).reshape(S, S, S)
    inner = (slice(1, -1),) * 3
    ok_rotor = True
    # d by pointer position k is step order[k]; per place check ceil rule
    k = np.arange(8)
    o = (k[None, None, None, :] - P0[..., None]) % 8
    pred = -((-(V[..., None] - o)) // 8)
    pred = np.maximum(pred, 0)
    ok_rotor = bool((pred == D).all())
    # incoming sum
    inc = np.zeros_like(V)
    e8 = np.zeros(V.shape + (8,))  # e per pointer position
    e8 = D - V[..., None] / 8.0
    corr = np.zeros(V.shape)
    for kk, s in enumerate(order):
        # departures by step s from y arrive at y+s
        sh = np.roll(np.roll(np.roll(D[..., kk], s[0], 0), s[1], 1), s[2], 2)
        inc += sh
        corr += np.roll(np.roll(np.roll(e8[..., kk], s[0], 0), s[1], 1), s[2], 2)
    src = np.zeros_like(V); c = R
    src[c, c, c] = n
    resid = (V - src - inc)[inner]
    ok_balance = bool((resid == 0).all())
    # 8 * mean of neighbour counts - 8 v, off source (neighbour counts V, zero outside interior)
    nb = np.zeros_like(V)
    for s in order:
        nb += np.roll(np.roll(np.roll(V, s[0], 0), s[1], 1), s[2], 2)
    off = (nb - 8 * V)[inner].copy()  # = 8*(mean nbr - v)
    mask = np.ones(off.shape, bool); mask[R - 1, R - 1, R - 1] = False
    cr = corr[inner]
    # representation v - nG = (I-P)^{-1} corr, floats
    m = 2 * R - 1
    T = sp.diags([0.5, 0.5], [-1, 1], shape=(m, m), format='csr')
    A = (sp.identity(m ** 3, format='csc') - sp.kron(sp.kron(T, T), T, format='csc')).tocsc()
    rep = spl.spsolve(A, cr.reshape(-1)).reshape(m, m, m)
    rep_err = float(np.abs((V[inner] - n * G) - rep).max())
    # exact: off = -8*corr off source (integer check: 8 corr is integer)
    c8 = np.rint(8 * cr).astype(np.int64)
    ok_off = bool((np.abs(8 * cr - c8) < 1e-9).all() and (off[mask] == -c8[mask]).all())
    return dict(ok_rotor_ceil_rule=ok_rotor, ok_balance_exact=ok_balance, ok_off_equals_minus_8corr=ok_off,
                corr_abs_max=float(np.abs(cr).max()), corr_abs_max_off_source=float(np.abs(cr[mask]).max()),
                off_abs_max_off_source=int(np.abs(off[mask]).max()),
                rep_err_float=rep_err, e_abs_max=float(np.abs(e8).max()))

# ---------------- part 3: three axis rotors ----------------
PATTERNS = {'A_0+0-': (0, 1, 0, -1), 'B_00+-': (0, 0, 1, -1), 'C_+0-0': (1, 0, -1, 0), 'D_+-00': (1, -1, 0, 0)}

def run_axes(args):
    pat, axorder, mode, R, nmax, G = args[:6]
    ph = args[6] if len(args) > 6 else (0, 0, 0)
    pt = PATTERNS[pat]
    S = 2 * R + 1
    N = S ** 3
    mult = (S * S, S, 1)
    visits = [0] * N
    ptr = [[ph[a]] * N for a in range(3)]
    L = [0, 0, 0]; E = [0, 0, 0]
    cps = [c for c in (100, 300, 1000, 3000, 10000, 30000, 100000) if c <= nmax]
    snaps = []
    for n in range(1, cps[-1] + 1):
        pos = [0, 0, 0]
        while True:
            i = ((pos[0] + R) * S + (pos[1] + R)) * S + (pos[2] + R)
            visits[i] += 1
            if mode == 'seq':
                for ax in axorder:
                    j = ((pos[0] + R) * S + (pos[1] + R)) * S + (pos[2] + R)
                    p = ptr[ax][j]; ptr[ax][j] = (p + 1) & 3
                    st = pt[p]
                    # general L accumulate
                    if st:
                        s3 = [0, 0, 0]; s3[ax] = st
                        L[0] += pos[1] * s3[2] - pos[2] * s3[1]
                        L[1] += pos[2] * s3[0] - pos[0] * s3[2]
                        L[2] += pos[0] * s3[1] - pos[1] * s3[0]
                        pos[ax] += st
            else:
                steps = []
                for ax in axorder:
                    p = ptr[ax][i]; ptr[ax][i] = (p + 1) & 3
                    steps.append((ax, pt[p]))
                for ax, st in steps:
                    if st:
                        s3 = [0, 0, 0]; s3[ax] = st
                        L[0] += pos[1] * s3[2] - pos[2] * s3[1]
                        L[1] += pos[2] * s3[0] - pos[0] * s3[2]
                        L[2] += pos[0] * s3[1] - pos[1] * s3[0]
                        pos[ax] += st
            if max(abs(pos[0]), abs(pos[1]), abs(pos[2])) >= R:
                E[0] += pos[0]; E[1] += pos[1]; E[2] += pos[2]
                break
        if n in cps:
            v = np.array(visits, dtype=np.int64).reshape(S, S, S)[1:-1, 1:-1, 1:-1]
            snaps.append(analyse(v, n, G, list(L), list(E), R))
    return dict(pat=pat, axorder=''.join('xyz'[a] for a in axorder), mode=mode, R=R, phase=list(ph), snaps=snaps)

def fair_baseline(R, n, reps, rng):
    """fair eight-step walk, n chips vectorised; L_z and exit sum per run (floats / random, seed fixed)."""
    out = []
    for _ in range(reps):
        pos = np.zeros((n, 3), dtype=np.int64); alive = np.ones(n, bool); L = np.zeros(3)
        Ex = np.zeros(3)
        while alive.any():
            s = rng.choice([-1, 1], size=(alive.sum(), 3))
            p = pos[alive]
            L += np.array([(p[:, 1] * s[:, 2] - p[:, 2] * s[:, 1]).sum(), (p[:, 2] * s[:, 0] - p[:, 0] * s[:, 2]).sum(), (p[:, 0] * s[:, 1] - p[:, 1] * s[:, 0]).sum()])
            pos[alive] = p + s
            done = (np.abs(pos) >= R).any(axis=1) & alive
            Ex += pos[done].sum(axis=0)
            alive &= ~done
        out.append((L.tolist(), Ex.tolist()))
    return out

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'ext':
    # extension of the same round: longer n for the larger boxes, and phase offsets for the simultaneous form
    G16 = fair_G(16, 'eight'); G24 = fair_G(24, 'eight')
    L16 = fair_G(16, 'lazy'); L8 = fair_G(8, 'lazy'); L12 = fair_G(12, 'lazy')
    j1 = [('a_xyz', 16, 100000, 'zero', G16), ('c_gray', 16, 100000, 'zero', G16), ('d_rand1', 16, 100000, 'zero', G16),
          ('d_rand2', 16, 100000, 'zero', G16), ('a_xyz', 24, 100000, 'zero', G24), ('d_rand1', 24, 100000, 'zero', G24),
          ('a_xyz', 16, 100000, 'rand', G16)]
    j3 = [('A_0+0-', (0, 1, 2), 'seq', 16, 100000, L16),
          ('A_0+0-', (0, 1, 2), 'sim', 8, 30000, L8, (0, 1, 2)), ('A_0+0-', (0, 1, 2), 'sim', 12, 10000, L12, (0, 1, 2)),
          ('A_0+0-', (0, 1, 2), 'sim', 16, 10000, L16, (0, 1, 2)),
          ('A_0+0-', (0, 1, 2), 'sim', 8, 30000, L8, (0, 2, 1)),
          ('A_0+0-', (0, 1, 2), 'sim', 8, 30000, L8, (0, 0, 2)),
          ('A_0+0-', (0, 1, 2), 'seq', 8, 30000, L8, (0, 1, 2))]
    with Pool(8) as pool:
        a = pool.map_async(run_eight, j1, chunksize=1); b = pool.map_async(run_axes, j3, chunksize=1)
        r1 = a.get(); r3 = b.get()
    json.dump(dict(eight=r1, axes=r3), open('sims/run1364/results_ext.json', 'w'))
    print('ext done')
    sys.exit(0)

if __name__ == '__main__':
    NMAX = {8: 100000, 12: 30000, 16: 20000}
    NMAX3 = {8: 30000, 12: 10000, 16: 3000}
    Gs8 = {R: fair_G(R, 'eight') for R in (8, 12, 16)}
    Gs3 = {R: fair_G(R, 'lazy') for R in (8, 12, 16)}
    jobs = []
    for name in ORDERS:
        for R in (8, 12, 16):
            jobs.append((name, R, NMAX[R], 'zero', Gs8[R]))
    for name in ('a_xyz', 'c_gray', 'd_rand1', 'b_yzx', 'b_xzy'):
        for R in (8, 12, 16):
            jobs.append((name, R, NMAX[R], 'rand', Gs8[R]))
    jobs3 = []
    for R in (8, 12, 16):
        for ao in itertools.permutations(range(3)):
            jobs3.append(('A_0+0-', ao, 'seq', R, NMAX3[R], Gs3[R]))
        jobs3.append(('A_0+0-', (0, 1, 2), 'sim', R, NMAX3[R], Gs3[R]))
        for pat in ('B_00+-', 'C_+0-0', 'D_+-00'):
            jobs3.append((pat, (0, 1, 2), 'seq', R, NMAX3[R], Gs3[R]))
    with Pool(8) as pool:
        r1 = pool.map(run_eight, jobs, chunksize=1)
        r3 = pool.map(run_axes, jobs3, chunksize=1)
    rng = np.random.default_rng(12345)
    base = {R: fair_baseline(R, 10000, 20, rng) for R in (8, 12)}
    G0 = {R: float(Gs8[R][R - 1, R - 1, R - 1]) for R in Gs8}
    json.dump(dict(eight=r1, axes=r3, baseline=base, G_origin=G0), open('sims/run1364/results.json', 'w'))
    print('done', len(r1), len(r3))
