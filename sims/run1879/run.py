#!/usr/bin/env python3
"""Run 1879: the ring of nine at E12 and the phase 2/9.  Exact integers/Fractions for the lattice parts, numpy for spectra.
Writes only inside sims/run1879.  No Lean.  Lattice code copied from run1876/run1877 (E_n from the diagram, Bourbaki)."""
import sys, json, collections, itertools, cmath, math
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a, end_=""):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]: G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i - 1, :] -= G[i - 1]; return M
def wordM(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def mord(M, cap=100000):
    P = M.copy(); k = 1; I = np.eye(len(M), dtype=np.int64)
    while not (P == I).all():
        P = P @ M; k += 1
        if k > cap: return None
    return k
def hubless(n): return [2, 3, 5, 1] + list(range(6, n + 1))
def mpow(M, k): return np.linalg.matrix_power(M, k)
THETA = [2, 3, 4, 6, 5, 4, 3, 2]
GAMMA = [1, 2, 2, 3, 2, 2, 1, 1]

def eps_int(n):
    """n-3 objects of A_(n-4) (nodes 5..n), times (n-3), as integer simple-root coordinate vectors: orbit of -w1, eps_(a+1)-eps_a = alpha_(4+a)"""
    m = n - 4; G = cart(n); A = sp.Matrix(G[4:, 4:].tolist()); inv = A.inv(); N = n - 3
    e = [0] * 4 + [-int(inv[0, j] * N) for j in range(m)]
    E = [np.array(e, dtype=np.int64)]
    for a in range(1, m + 1):
        v = E[-1].copy(); v[3 + a] += N; E.append(v)
    return E, N
def link_vec(n, j):          # n_j = -(theta + alpha_9 + .. + alpha_(8+j))
    v = [0] * n
    for i in range(8): v[i] = -THETA[i]
    for k in range(9, 9 + j): v[k - 1] = -1
    return np.array(v, dtype=np.int64)
def split_basis(n):          # rows: alpha_1..8 then n_1..n_(n-8) in simple-root coordinates
    rows = [np.eye(n, dtype=np.int64)[k] for k in range(8)] + [link_vec(n, j) for j in range(1, n - 7)]
    return np.array(rows, dtype=np.int64)
def fr(x, N): return Fr(int(x), N)

# ================================================================ PART 1
def part1():
    say("=" * 72); say("PART 1. The ring of nine at E12")
    n = 12; G = cart(n); H = wordM(G, hubless(n)); oH = mord(H); say("H_12 order", oH)
    K = mpow(H, 2); say("K = H_12^2 order", mord(K))
    Es, N = eps_int(n)
    gram = np.array([[int(a @ G @ b) for b in Es] for a in Es])
    say("Gram of eps_1..9 (times 81): equals 81 delta - 9:", (gram == 81 * np.eye(9, dtype=np.int64) - 9).all())
    # permutation under H and K
    def perm_of(M):
        p = []
        for a in range(9):
            im = M @ Es[a]; idx = [b for b in range(9) if (im == Es[b]).all()]; p.append(idx[0] if idx else None)
        return p
    pH = perm_of(H); pK = perm_of(K); say("H_12 on eps (0-based):", pH); say("H_12^2 on eps:", pK)
    # cycle order under K
    cyc = [0]
    while True:
        nx = pK[cyc[-1]]
        if nx == 0: break
        cyc.append(nx)
    say("H_12^2 cycle of the nine (in cycle order, 1-based eps indices):", [c + 1 for c in cyc], "length", len(cyc))
    Bs = split_basis(n); Bq = sp.Matrix(Bs.tolist()).T            # columns = basis vectors (alpha_1..8, n_1..4)
    Binv = Bq.inv()
    # Gram of the links
    NG = np.array([[int(link_vec(n, i) @ G @ link_vec(n, j)) for j in range(1, 5)] for i in range(1, 5)])
    say("Gram of the four links n_j:", NG.tolist(), "; <n_j, alpha_i> for i<=8 all zero:", all(int(link_vec(n, j) @ G[:, i]) == 0 for j in range(1, 5) for i in range(8)))
    say("N = sum n_j: norm", int(sum(link_vec(n, j) for j in range(1, 5)) @ G @ sum(link_vec(n, j) for j in range(1, 5))))
    # decomposition of each eps into E8 part and link part (coordinates in the basis alpha_1..8, n_1..4)
    dec = []
    for a in range(9):
        c = Binv * sp.Matrix([sp.Rational(int(t), N) for t in Es[a]]); dec.append([sp.nsimplify(t) for t in c])
    for a in range(9): say(f"eps_{a+1} = E8 part (in simple roots) {[str(t) for t in dec[a][:8]]} + links {[str(t) for t in dec[a][8:]]}")
    ok = True
    for k in range(1, 5):
        diff = [dec[4][i] - dec[4 + k][i] for i in range(12)]
        exp = [THETA[i] if i < 8 else 0 for i in range(8)] + [1 if j == k - 1 else 0 for j in range(4)]
        ok &= (diff == exp)
    say("eps_5 - eps_(5+k) = theta + n_k (k=1..4) exactly:", ok, "[ie eps_(5+k) = (eps_5 - theta) - n_k]")
    E8p = [tuple(dec[a][:8]) for a in range(9)]
    say("E8 parts distinct for eps_1..5:", len(set(E8p[:5])) == 5, "; eps_6..9 share one E8 part:", len(set(E8p[5:])) == 1)
    typ = ['E8'] * 5 + ['link'] * 4
    rings3 = []
    for s in range(3):
        r = [cyc[(s + 3 * j) % 9] for j in range(3)]; rings3.append(r)
        say(f"ring of three {s}: eps {[t + 1 for t in r]} kinds {[typ[t] for t in r]}  (E8 objects {sum(1 for t in r if t < 5)}, link objects {sum(1 for t in r if t >= 5)})")
    RES['cycle9'] = [c + 1 for c in cyc]; RES['rings3'] = [[t + 1 for t in r] for r in rings3]
    RES['rings3_kinds'] = [[typ[t] for t in r] for r in rings3]
    # H^6 on E8 roots and on the links
    Rt = []
    import itertools as it
    # E8 roots in simple-root coordinates via closure of simple roots
    G8 = G[:8, :8]; I8 = np.eye(8, dtype=np.int64)
    S8 = [Sm(G8, i) for i in range(1, 9)]
    seen = {tuple(I8[i]) for i in range(8)}; fr_ = [I8[i] for i in range(8)]
    while fr_:
        nf = []
        for v in fr_:
            for S in S8:
                w = S @ v; t = tuple(int(x) for x in w)
                if t not in seen: seen.add(t); nf.append(w)
        fr_ = nf
    R8 = np.array(sorted(seen), dtype=np.int64); assert len(R8) == 240, len(R8)
    R12 = np.hstack([R8, np.zeros((240, 4), dtype=np.int64)])
    for k in (2, 3, 6, 9, 18):
        Hk = mpow(H, k); im = (Hk @ R12.T).T; stay = int((im[:, 8:] == 0).all(1).sum())
        say(f"H_12^{k} (order {oH // math.gcd(oH, k)}): roots of E8 kept in E8: {stay} of 240")
        RES[f'H12^{k}_stay'] = stay
    H6 = mpow(H, 6); H3 = mpow(H, 3)
    say("H_12^6 on the four links n_j (coordinates in the basis alpha_1..8, n_1..4):")
    for j in range(1, 5):
        im = H6 @ link_vec(n, j); c = Binv * sp.Matrix([int(t) for t in im]); say(f"   n_{j} -> E8 part {[str(t) for t in c[:8]]}, links {[str(t) for t in c[8:]]}")
    # on the rings: H^6 acts on eps as a 3-cycle each ring; is it also an action permuting the n_j?
    pH6 = perm_of(H6); say("H_12^6 on eps (0-based):", pH6, " (E8 objects are eps_1..5 = indices 0..4)")
    say("   the links' objects eps_6..9 (indices 5..8) under H_12^6:", [pH6[i] for i in range(5, 9)])
    # relation to E7's clock of three: places are the 5 objects of the tick's A4; work in E8 with the conjugator g from lib_batch9
    return dict(G=G, H=H, K=K, Es=Es, N=N, cyc=cyc, dec=dec, rings3=rings3, R12=R12)

def part1b(P):
    say("-" * 60); say("PART 1b. E7's clock of three and the family cycle against the rings of three")
    sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
    import lib_batch9 as ln9
    G8 = ln9.C8.astype(np.int64)
    def refl(r): r = np.asarray(r, dtype=np.int64); return np.eye(8, dtype=np.int64) - np.outer(r, G8 @ r)
    I8 = np.eye(8, dtype=np.int64)
    S = {k: refl(I8[k - 1]) for k in range(1, 9)}
    def word(ws, sth=None):
        M = I8.copy()
        for k in ws: M = (sth if k == 0 else S[k]) @ M
        return M
    TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0])
    W7 = word([4, 2, 3, 5, 1, 6, 7, 0], refl(TH7)); say("W_7 order", mord(W7, 100)); M3 = mpow(W7, 4); say("W_7^4 order", mord(M3, 100))
    g8 = None
    try: g8 = ln9.RB['g8'] if isinstance(ln9.RB, dict) and 'g8' in ln9.RB else ln9._find_g8()
    except Exception as e: say("g8 not obtained:", e)
    # arm objects: E8 parts of eps_1..5 (rational vectors in simple-root coordinates)
    dec = P['dec']; e8 = [sp.Matrix([dec[a][i] for i in range(8)]) for a in range(5)]
    diffs = {(a, b): e8[a] - e8[b] for a in range(5) for b in range(5) if a != b}
    def act_on_set(M, name):
        Ms = sp.Matrix(M.tolist()); res = {}
        for (a, b), d in diffs.items():
            im = Ms * d; hit = [k for k, v in diffs.items() if v == im]; res[(a, b)] = hit[0] if hit else None
        ok = all(v is not None for v in res.values())
        say(f"{name}: maps the 20 roots e_a - e_b of the arm's A4 into themselves: {ok}")
        if ok:
            # induced permutation of the five: a -> c where e_a - e_b -> e_c - e_d consistently
            pm = {}
            for a in range(5):
                cs = collections.Counter(res[(a, b)][0] for b in range(5) if b != a); pm[a] = cs.most_common(1)[0][0]
            say("   induced permutation on the five arm objects (1-based):", {a + 1: pm[a] + 1 for a in pm})
        return ok
    act_on_set(M3, "W_7^4 as it stands (tick frame vs arm frame mixed)")
    if g8 is not None:
        gi = np.rint(np.linalg.inv(g8)).astype(np.int64)
        act_on_set(g8 @ M3 @ gi, "g W_7^4 g^-1")
        act_on_set(gi @ M3 @ g8, "g^-1 W_7^4 g")
        W = ln9.W_MAT.astype(np.int64); H0 = ln9.H0_MAT.astype(np.int64)
        say("   check g W g^-1 = H_8 (hub-less turn):", bool((g8 @ W @ gi == H0).all()))
        act_on_set(mpow(H0, 6), "H_8^6 (the arm's clock of five, as control)")
        # E7's clock in the hub-less frame: H_7-based? conjugate W_7^4 by g and test powers of H_8-centraliser elements: also the family cycle F = s7 s8
        F = S[7] @ S[8] if False else word([8, 7]); say("family cycle F = s7 s8 order", mord(F, 10))
        act_on_set(F, "F (family cycle, nodes 7 8, on the arm's A4)")
        act_on_set(gi @ F @ g8, "g^-1 F g"); act_on_set(g8 @ F @ gi, "g F g^-1")
    return None


def part_epsdiff():
    say("-" * 60); say("PART 2b. The differences eps_a - eps_b themselves (the 36 roots of the A_8 of the long arm) on rings of nine under K = H_12^2")
    n = 12; G = cart(n); H = wordM(G, hubless(n)); K = mpow(H, 2); Es, N = eps_int(n); cv = closing_vectors(n, G, H)
    seen = set(); orbs = []
    for a in range(9):
        for b in range(9):
            if a == b: continue
            v = (Es[a] - Es[b]) // N; key = tuple(int(t) for t in v)
            if key in seen: continue
            orb = [v]; w = v
            for _ in range(8): w = K @ w; orb.append(w)
            for w in orb: seen.add(tuple(int(t) for t in w))
            orbs.append((a, b, np.array(orb)))
    say("orbits of eps_a - eps_b under K:", len(orbs), "(36 roots of A_8 plus negatives = 72 roots; 8 orbits of nine expected)")
    allp = collections.Counter()
    for a, b, o in orbs:
        row = []
        for nm in ('theta', 'gamma', 'alpha4', 'n_1', 'N=sum n_j', 'n_1-n_2'):
            g = [int(w @ G @ cv[nm]) for w in o]; z = sum(1 for t in g if t == 0); row.append(f"{nm}: {g} shares ({Fr(z,9)},{Fr(9-z,9)})")
            allp[(nm, Fr(z, 9))] += 1
        say(f"   eps_{a+1} - eps_{b+1}: " + " | ".join(row[:3]))
    say("   shares by closing vector over the eight orbits (nm, alpha): count", {f"{k[0]}:{k[1]}": v for k, v in sorted(allp.items(), key=lambda t: (t[0][0], t[0][1]))})
    RES['epsdiff_shares'] = {f"{k[0]}:{k[1]}": v for k, v in allp.items()}

# ================================================================ roots on the rings
def roots_candidates(n, G, Bs, maxc=1):
    nl = n - 8; sys.path.insert(0, '<local-path>'); 
    NG = np.array([[int(link_vec(n, i) @ G @ link_vec(n, j)) for j in range(1, nl + 1)] for i in range(1, nl + 1)])
    return NG
def e8_roots():
    G8 = cart(8); I8 = np.eye(8, dtype=np.int64); S8 = [Sm(G8, i) for i in range(1, 9)]
    seen = {tuple(I8[i]) for i in range(8)}; fr_ = [I8[i] for i in range(8)]
    while fr_:
        nf = []
        for v in fr_:
            for S in S8:
                w = S @ v; t = tuple(int(x) for x in w)
                if t not in seen: seen.add(t); nf.append(w)
        fr_ = nf
    return np.array(sorted(seen), dtype=np.int64)

def closing_vectors(n, G, H):
    cv = {}
    pad = lambda v: np.array(list(v) + [0] * (n - len(v)), dtype=np.int64)
    cv['theta'] = pad(THETA); cv['gamma'] = pad(GAMMA); cv['alpha4'] = np.eye(n, dtype=np.int64)[3]
    for j in range(1, n - 7): cv[f'n_{j}'] = link_vec(n, j)
    cv['N=sum n_j'] = sum(link_vec(n, j) for j in range(1, n - 7))
    nul = sp.Matrix((H - np.eye(n, dtype=np.int64)).tolist()).nullspace()
    for v in nul:
        den = sp.ilcm(*[sp.Rational(t).q for t in v]); w = np.array([int(t * den) for t in v], dtype=np.int64); g = int(np.gcd.reduce(w)); w = w // g
        if w[0] < 0: w = -w
        cv['fixed f of H'] = w
    cv['n_1-n_2'] = link_vec(n, 1) - link_vec(n, 2)
    cv['alpha_n (last)'] = np.eye(n, dtype=np.int64)[n - 1]
    return cv

def ring_roots(n, tag, maxc=1, cap_shares=True):
    say("=" * 72); say(f"PART 2/5. Roots of E{n} on rings of {n-3} under K = H_{n}^(ord/{n-3}); readings g_k = <K^k r, v>")
    G = cart(n); H = wordM(G, hubless(n)); oH = mord(H); m = oH // (n - 3); K = mpow(H, m); oK = mord(K)
    say(f"H_{n} order {oH}; K = H^{m} order {oK}")
    Bs = split_basis(n); nl = n - 8
    NG = np.array([[int(link_vec(n, i) @ G @ link_vec(n, j)) for j in range(1, nl + 1)] for i in range(1, nl + 1)])
    R8 = e8_roots(); R8z = np.vstack([np.zeros((1, 8), dtype=np.int64), R8])
    combos = [c for c in itertools.product(range(-maxc, maxc + 1), repeat=nl)]
    cand = []
    for c in combos:
        cc = np.array(c); nrm_l = int(cc @ NG @ cc)
        for x in R8z:
            nx = 2 if x.any() else 0
            if nx + nrm_l == 2:
                v = np.zeros(n, dtype=np.int64); v[:8] = x
                for j, cj in enumerate(c): v += cj * link_vec(n, j + 1)
                cand.append(v)
    cand = np.array(cand, dtype=np.int64)
    nr = np.einsum('ij,jk,ik->i', cand, G, cand); assert (nr == 2).all()
    say(f"candidate roots (E8 part a root or 0; link coefficients in [-{maxc},{maxc}]; norm 2): {len(cand)}")
    seen = set(); orbits = []
    for v in cand:
        key0 = tuple(int(t) for t in v)
        if key0 in seen: continue
        orb = [v]; w = v
        for _ in range(oK - 1 + 1):
            w = K @ w
            if (w == v).all(): break
            orb.append(w)
        for w in orb: seen.add(tuple(int(t) for t in w))
        orbits.append(np.array(orb))
    lens = collections.Counter(len(o) for o in orbits); say("orbit lengths under K of these roots (orbits seen from the candidate set):", dict(sorted(lens.items())))
    full = [o for o in orbits if len(o) == n - 3]
    say(f"orbits of full length {n-3} (rings of {n-3}):", len(full))
    cv = closing_vectors(n, G, H)
    table = {}; seqs = {}
    for nm, v in cv.items():
        cnt = collections.Counter(); ex = {}
        for o in full:
            g = [int(w @ G @ v) for w in o]; z = sum(1 for t in g if t == 0)
            key = (Fr(z, n - 3), Fr(n - 3 - z, n - 3)); cnt[key] += 1; ex.setdefault(key, g)
        table[nm] = cnt; seqs[nm] = ex
        say(f"closing vector {nm}: shares (alpha, omega) of the rings: " + ", ".join(f"({a},{b}):{c}" for (a, b), c in sorted(cnt.items())))
    allpairs = collections.Counter()
    for nm in table:
        for k, c in table[nm].items(): allpairs[k] += c
    say("all (alpha, omega) pairs over all closing vectors:", {f"({a},{b})": c for (a, b), c in sorted(allpairs.items())})
    RES[f'E{n}_shares'] = {nm: {f"{a},{b}": c for (a, b), c in cnt.items()} for nm, cnt in table.items()}
    RES[f'E{n}_pairs'] = {f"{a},{b}": c for (a, b), c in allpairs.items()}
    RES[f'E{n}_nrings'] = len(full)
    # alpha omega
    ao = collections.Counter({k: c for k, c in allpairs.items()})
    say("alpha*omega values occurring:", {str(a * b): c for (a, b), c in sorted(ao.items())})
    # three-rings under K^3 (n-3 divisible by 3)
    out = dict(G=G, H=H, K=K, full=full, cv=cv, seqs=seqs, table=table)
    return out

def sub_rings(n, info, d):
    """rings of length (n-3)/d under K^d : shares along each closing vector (only if d | n-3)"""
    G = info['G']; K = info['K']; L = (n - 3) // d; Kd = mpow(K, d); cv = info['cv']
    seen = set(); rings = []
    for o in info['full']:
        for r in o:
            key = tuple(int(t) for t in r)
            if key in seen: continue
            orb = [r]; w = r
            for _ in range(L - 1): w = Kd @ w; orb.append(w)
            for w in orb: seen.add(tuple(int(t) for t in w))
            rings.append(np.array(orb))
    allp = collections.Counter(); bynm = {}
    for nm, v in cv.items():
        cnt = collections.Counter()
        for o in rings:
            g = [int(w @ G @ v) for w in o]; z = sum(1 for t in g if t == 0); cnt[(Fr(z, L), Fr(L - z, L))] += 1
        bynm[nm] = cnt
        for k, c in cnt.items(): allp[k] += c
    say(f"rings of {L} (K^{d} orbits): {len(rings)}; shares over all closing vectors: " + ", ".join(f"({a},{b}):{c}" for (a, b), c in sorted(allp.items())))
    return {f"{a},{b}": c for (a, b), c in allp.items()}, bynm

# ================================================================ PART 3
def ring_H(Ns, phases, t=1.0):
    """hop j -> j+1 with phase phases[j]: H[j+1,j] = t e^{i phases[j]}, H[j, j+1] conj"""
    H = np.zeros((Ns, Ns), dtype=complex)
    for j in range(Ns):
        H[(j + 1) % Ns, j] += t * cmath.exp(1j * phases[j]); H[j, (j + 1) % Ns] += t * cmath.exp(-1j * phases[j])
    return H
def effective(Hr, sites, E):
    Ns = len(Hr); other = [i for i in range(Ns) if i not in sites]
    Hpp = Hr[np.ix_(sites, sites)]; Hpq = Hr[np.ix_(sites, other)]; Hqp = Hr[np.ix_(other, sites)]; Hqq = Hr[np.ix_(other, other)]
    return Hpp + Hpq @ np.linalg.inv(E * np.eye(len(other)) - Hqq) @ Hqp
def part3():
    say("=" * 72); say("PART 3. A phase from the nine: the Schur complement of a hop round nine onto three generations at every third object")
    sites = [0, 3, 6]; tab = {}
    say("uniform hop phase phi per step; effective circulant H_eff = a + b P + conj(b) P^-1 on {0,3,6}, b = <3|H_eff|0>; arg b (radians) and delta mod 2pi/3 reduced to (-pi/3, pi/3]")
    def red(x):
        t = 2 * math.pi / 3; y = (x + t / 2) % t - t / 2; return y
    phis = {"0.01": 0.01, "2/27": 2 / 27, "pi/30": math.pi / 30, "2pi/30": 2 * math.pi / 30, "pi/9": math.pi / 9, "2pi/9": 2 * math.pi / 9, "0.3": 0.3, "1.0": 1.0}
    for E in (6.0, 3.0, 2.5, 0.3):
        say(f"  E = {E}")
        for nm, ph in phis.items():
            Hr = ring_H(9, [ph] * 9); He = effective(Hr, sites, E); b = He[1, 0]
            circ = abs(He[2, 1] - b) + abs(He[0, 2] - b)
            tab[(E, nm)] = (cmath.phase(b), 3 * ph)
            say(f"     phi={nm:>6} ({ph:.5f}): arg b = {cmath.phase(b):+.5f}, 3 phi = {3*ph:.5f}, 3phi reduced {red(3*ph):+.5f}, |b| = {abs(b):.5f}, circulant defect {circ:.1e}")
    RES['part3_uniform'] = {f"{E}|{nm}": [v[0], v[1]] for (E, nm), v in tab.items()}
    say("  weak-hop limit E -> large: arg b -> 3 phi exactly? check E = 1e3, phi = 2/27:", cmath.phase(effective(ring_H(9, [2 / 27] * 9), sites, 1e3)[1, 0]), "vs", 3 * 2 / 27)
    # exact: delta_eff = 2/9 needs which phi at E=6?
    from scipy.optimize import brentq
    for E in (6.0, 3.0, 0.3):
        f = lambda p: cmath.phase(effective(ring_H(9, [p] * 9), sites, E)[1, 0]) - 2 / 9
        try: r = brentq(f, 1e-4, 0.3); say(f"  E={E}: arg b = 2/9 at phi = {r:.6f}  (2/27 = {2/27:.6f}, ratio {r/(2/27):.4f})")
        except Exception as ex: say("  no root", ex)
    say("\nNatural phi: delta = 3 phi exactly (E outside the band), sigma_n = 1 + sqrt2 cos(delta + 2 pi n/3):")
    for nm, ph in (("2/27", 2/27), ("pi/30 (the tick of CRY-850)", math.pi/30), ("2pi/30", 2*math.pi/30), ("pi/9", math.pi/9), ("2pi/9", 2*math.pi/9), ("2pi/18", 2*math.pi/18)):
        dl = 3 * ph; s = np.array([1 + math.sqrt(2) * math.cos(dl + 2 * math.pi * k / 3) for k in range(3)]); m = np.sort(s ** 2)
        say(f"     phi = {nm} = {ph:.5f}: delta = {dl:.5f} (mod 2pi/3 {red(dl):+.5f}); sigma {np.round(s,4).tolist()}; ratios {m[1]/max(m[0],1e-12):.3f}, {m[2]/max(m[1],1e-12):.3f}; |delta - 2/9| = {abs(red(dl)-2/9):.4f}")
    # the rule: alpha omega per tick on the ring
    a, w = Fr(1, 3), Fr(2, 3); ao = a * w
    say("\nThe rule 'the angle advances alpha omega per tick' (BOT-126) made exact on the ring of nine, shares (1/3, 2/3): per tick", ao, "= 2/9;",
        "per three ticks (one family step: neighbouring generations are 3 objects apart on the nine) ", 3 * ao, "; per turn of the nine (9 ticks)", 9 * ao, "(= 2);",
        "flux round the three generations = 9 ticks =", 9 * ao)
    say("   delta = per family step = 3 x (2/9) = 2/3: in the form sigma_n = 1 + sqrt2 cos(delta + 2 pi n/3):")
    for dl, nm in ((2 / 9, "2/9"), (2 / 3, "2/3"), (2 / 27, "2/27")):
        s = np.array([1 + math.sqrt(2) * math.cos(dl + 2 * math.pi * k / 3) for k in range(3)]); m = np.sort(s ** 2)
        say(f"     delta = {nm}: sigma = {np.round(s,5).tolist()}, masses sigma^2 sorted ratios {m[1]/m[0]:.4f}, {m[2]/m[1]:.4f}; Q = {m.sum()/np.sum(np.abs(s))**2:.5f}; in window |delta| <= pi/12: {abs(dl) <= math.pi/12}")
    say("   so 2/9 = one tick's advance only if a family step is ONE tick (a ring of three ticks), not on the nine where a family step is three ticks.")
    # hop carries the bit as its phase
    say("\nHop carries the bit: phase on step j = phi0 * s_j, s_j the tick's bit; ring of nine with shares (1/3,2/3): the period-3 patterns")
    pats = {"(1,1,0) x3 (bit,bit,empty)": [1, 1, 0] * 3, "(1,0,1) x3": [1, 0, 1] * 3, "(1,-1,0)x3 signed": [1, -1, 0] * 3, "(1,0,-1)x3 signed (CRY-1106 pattern)": [1, 0, -1] * 3,
            "(1,1,0,1,1,0,0,1,1)": [1, 1, 0, 1, 1, 0, 0, 1, 1], "all bits": [1] * 9}
    res3 = {}
    for nm, s in pats.items():
        row = []
        for phi0 in (2 / 9, 1 / 9, 2 / 27, 1.0 / 3):
            ph = [phi0 * t for t in s]; Hr = ring_H(9, ph); He = effective(Hr, sites, 6.0)
            flux = cmath.phase(He[1, 0] * He[2, 1] * He[0, 2]); row.append((phi0, flux / 3, sum(ph)))
        res3[nm] = row
        say(f"  {nm}: total flux round nine = phi0 * sum s = " + "; ".join(f"phi0={p0:.4f}: sum {sm:.4f}, delta_eff = flux/3 = {d:+.5f}" for p0, d, sm in row))
    RES['part3_bits'] = {k: [[float(x) for x in r] for r in v] for k, v in res3.items()}
    # general: gauge-invariant total flux of the nine = sum of phases; effective delta = (total)/9 *3 =total/3?  uniform: 3phi
    return None

# ================================================================ PART 4
def part4():
    say("=" * 72); say("PART 4. The balance on the ring of nine: 1 + (e^{ic} T + e^{-ic} T^-1)/sqrt2")
    c = 2 / 9; s2 = math.sqrt(2)
    say("eigenvalues sigma_k(c) = 1 + sqrt2 cos(2 pi k/9 + c), k = 0..8 (T = shift of nine; Fourier modes):")
    sig = [1 + s2 * math.cos(2 * math.pi * k / 9 + c) for k in range(9)]
    say("   c = 2/9:", [round(x, 6) for x in sig]); say("   c = 0:  ", [round(1 + s2 * math.cos(2 * math.pi * k / 9), 6) for k in range(9)])
    H = np.eye(9, dtype=complex)
    for j in range(9): H[(j + 1) % 9, j] += cmath.exp(1j * c) / s2; H[j, (j + 1) % 9] += cmath.exp(-1j * c) / s2
    ev = np.sort(np.linalg.eigvalsh(H)); say("   numeric spectrum of the nine-by-nine operator:", np.round(ev, 6).tolist(), "; matches closed form:", np.allclose(ev, np.sort(sig)))
    say("   triples of three modes spaced by three, k, k+3, k+6: angles c + 2 pi k/9 + 2 pi j/3: Koide's form with delta_k = c + 2 pi k/9 (k = 0, 1, 2 mod 3)")
    out = {}
    for k in range(3):
        d = c + 2 * math.pi * k / 9; s = np.array([1 + s2 * math.cos(d + 2 * math.pi * j / 3) for j in range(3)]); m = s ** 2
        Q = m.sum() / (np.abs(s).sum()) ** 2; Qs = m.sum() / (s.sum()) ** 2; ms = np.sort(m)
        pos = all(s >= 0); win = abs(((d + math.pi / 3) % (2 * math.pi / 3)) - math.pi / 3) <= math.pi / 12
        say(f"   triple k = {k}, {k+3}, {k+6}: delta = c + {k} x 2pi/9 = {d:.5f}; sigma = {np.round(s,5).tolist()}; Q (sigma^2 over (sum sigma)^2) = {Qs:.12f}; Q with |sigma| = {Q:.6f}; all sigma >= 0: {pos}; in positivity window: {win}")
        if pos or True: say(f"        mass ratios (sorted sigma^2): {ms[1]/ms[0]:.4f}, {ms[2]/ms[1]:.4f}, {ms[2]/ms[0]:.3f}")
        out[k] = dict(delta=d, sigma=s.tolist(), Q=float(Qs), ratios=[float(ms[1] / ms[0]), float(ms[2] / ms[1])])
    say("   target (guide only): mu/e = 206.768, tau/mu = 16.817; delta = 2/9 gives 206.770, 16.818. Only the triple k = 0 with c = 2/9 is the lepton triple; the other triples sit at 2/9 + 2 pi/9 (=0.92), 2/9 + 4 pi/9 (=1.62).")
    say("   which c puts the triples of k=0,1,2 at the window around 0 (mod 2pi/3): the three triples' deltas are c, c + 0.698, c + 1.396: of these at most one is inside |delta| <= pi/12 = 0.2618 (mod 2.094) for any c in (-0.26,0.26)? ", [ (c0 + 2*math.pi*k/9) for c0 in (0.2222,) for k in range(3)])
    RES['part4'] = out
    # restriction to three generations: which modes survive on the every-third sublattice {0,3,6}: plane wave k restricted has momentum q = k mod 3
    say("   sublattice {0,3,6}: plane wave k restricts to generation-momentum q = k mod 3; each q receives k = q, q+3, q+6 (three nine-modes per generation mode):", {q: [q, q + 3, q + 6] for q in range(3)})
    say("   a triple with three DISTINCT q, e.g. k = 0, 1, 2 (adjacent modes) has angles 2 pi (0,1,2)/9 + c: spacing 2pi/9, not 2pi/3: no Koide triple; Q for it:", end_="")
    s = np.array([1 + s2 * math.cos(2 * math.pi * k / 9 + c) for k in (0, 1, 2)]); say("   ->", round((s ** 2).sum() / s.sum() ** 2, 6))
    RES['part4_adjacent_Q'] = float((s ** 2).sum() / s.sum() ** 2)

def part5_E10_E13():
    say("=" * 72); say("PART 5. E10's ring of seven and E13's ring of ten: induced circulants and the balanced operator")
    sys.dont_write_bytecode = True
    for Ns, ds in ((7, [1]), (10, [2, 5])):
        for d in ds:
            sites = list(range(0, Ns, d)); L = len(sites)
            if L < 2: continue
            say(f"ring of {Ns}, sublattice step {d} ({L} places): effective circulant phase arg b against the hop phase phi (E = 6, 3):")
            for E in (6.0, 3.0):
                for nm, ph in (("2/27", 2 / 27), ("pi/30", math.pi / 30), ("2pi/30", 2 * math.pi / 30), ("0.1", 0.1), ("0.3", 0.3)):
                    Hr = ring_H(Ns, [ph] * Ns); He = effective(Hr, sites, E); b = He[1 % L, 0]
                    say(f"   E={E} phi={nm}: arg b = {cmath.phase(b):+.5f}, d*phi = {d*ph:+.5f}")
    for Ns in (7, 10):
        s2 = math.sqrt(2); say(f"balanced operator on {Ns}: eigenvalues 1 + sqrt2 cos(2 pi k/{Ns} + c); triples spaced by 2 pi/3: need 3 | {Ns}: {Ns % 3 == 0}; Q of any 3 modes k, k+1, k+2 at c=2/9:",
            round((lambda s: (s**2).sum() / s.sum()**2)(np.array([1 + s2 * math.cos(2 * math.pi * k / Ns + 2 / 9) for k in range(3)])), 6))
    # on ten the five places: Koide-like form with five?
    s2 = math.sqrt(2)
    s5 = np.array([1 + s2 * math.cos(2 * math.pi * k / 5 + 2 / 9) for k in range(5)]); say("   five places with spacing 2 pi/5 and c = 2/9: sigma", np.round(s5, 5).tolist(), "Q =", round((s5 ** 2).sum() / s5.sum() ** 2, 6), " (general: 1/5 + 2/5 * ... : for n places with weight 1 the form gives Q = (1 + 1/2... ) check)")

if __name__ == '__main__':
    P = part1()
    try: part1b(P)
    except Exception as e:
        import traceback; say("part1b error:", repr(e)); traceback.print_exc()
    i12 = ring_roots(12, "E12", maxc=1)
    r3, _ = sub_rings(12, i12, 3)
    i13 = ring_roots(13, "E13", maxc=1)
    r5, _ = sub_rings(13, i13, 2)
    i10 = ring_roots(10, "E10", maxc=1)
    # sample sequences with shares (1/3, 2/3) at E12
    say("\nexamples of E12 sequences g_k with shares (1/3,2/3):")
    cnt = 0
    for nm, ex in i12['seqs'].items():
        for k, g in ex.items():
            if k == (Fr(1, 3), Fr(2, 3)) and cnt < 8: say(f"   {nm}: {g}  (sum {sum(g)}, sum |g| {sum(abs(t) for t in g)})"); cnt += 1
    part_epsdiff(); part3(); part4(); part5_E10_E13()
    RES['sub_rings3_E12'] = r3; RES['sub_rings2_E13'] = r5
    (D / 'out.txt').write_text("\n".join(OUT) + "\n"); (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
