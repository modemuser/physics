#!/usr/bin/env python3
"""run1902: ONE synchronous step on the four things at a place (our 7 Dec words).
Candidates built only from events of two (H2 = [[1,1],[1,-1]]/sqrt2) and single-wire turns,
on 8 wires (a place's eight links) per hand, 16 with the two hands and the mass swap in the SAME step.
Mostly a tidy restatement of nights 13 to 22 (CRY-1133, 1159, 1190, 1228, 1338, 1363); label as such."""
import sys, os, json, itertools, math, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/run1660")
import numpy as np
from scipy.linalg import expm, null_space
import lib1659 as LB          # copied primitives: L,R quaternion generators, S8, Rev, blk, T1, oms, theta
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []; RES = {}; T0 = time.time()
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

I4 = np.eye(4, dtype=complex); I8 = np.eye(8, dtype=complex); I16 = np.eye(16, dtype=complex)
Z8 = np.zeros((8, 8), dtype=complex)
Lq = [x.astype(complex) for x in LB.L]; Rq = [x.astype(complex) for x in LB.R]
Rev = LB.Rev.astype(complex)
T1 = LB.T1.real.astype(complex)
X16 = np.block([[Z8, T1.conj().T], [T1, Z8]])          # swapW(T1) of lib03
rng = np.random.default_rng(1902)

# ------------------------------------------------------------------ primitives
H2 = np.array([[1, 1], [1, -1]]) / math.sqrt(2)
def Hpair(n, i, j):
    M = np.eye(n)
    M[np.ix_([i, j], [i, j])] = H2
    return M
def matchings(n):                    # all perfect matchings of n wires
    def rec(rest):
        if not rest: yield []; return
        a = rest[0]
        for b in rest[1:]:
            r = [x for x in rest if x not in (a, b)]
            for m in rec(r): yield [(a, b)] + m
    return list(rec(list(range(n))))
def layer(n, pairs):
    M = np.eye(n)
    for (i, j) in pairs: M = Hpair(n, i, j) @ M
    return M
def Hn(n):                           # H2 (x) ... (x) H2: log2 n layers of events of two
    M = np.array([[1.0]])
    for _ in range(int(round(math.log2(n)))): M = np.kron(M, H2)
    return M
def Sg(n): return np.ones((n, n)) / (n / 2) - np.eye(n)       # J/(n/2) - 1 : Grover reflection
S4 = Sg(4); S8 = Sg(8); assert np.allclose(S8, LB.S8)
H4 = Hn(4); H8 = Hn(8)

# ------------------------------------------------------------------ part 1: words
say("=== 1. Words in events of two (fixed H, 45 degrees) and single-wire sign turns ===")
Dm = np.diag([1, -1, -1, -1.0]); say("S4 = H4 diag(1,-1,-1,-1) H4 :", np.allclose(H4 @ Dm @ H4, S4),
    "(2 layers + sign turns on 3 wires + 2 layers = 4 layers)")
D8 = np.diag([1] + [-1.0] * 7); say("S8 = H8 diag(1,-1,..,-1) H8 :", np.allclose(H8 @ D8 @ H8, S8),
    "(3 + 3 = 6 layers; support argument: every output of S8 depends on all 8 inputs, a layer at most doubles the support: >= 3 layers; entries 1/4, 3/4 need an even number of fixed events: >= 4 for full-matching layers)")
for n in (4,):
    pass
def search_S4():
    n = 4
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    layers = [layer(n, m) for m in matchings(n)] + [Hpair(n, i, j) for (i, j) in pairs]
    names = ["M" + str(m) for m in matchings(n)] + ["P" + str((i, j)) for (i, j) in pairs]
    signs = [np.diag(s) for s in itertools.product([1, -1], repeat=n)]
    perms = [np.eye(n)[list(p)] for p in itertools.permutations(range(n))]
    sgnS = np.sign(S4)
    def check(P, T):
        if not np.allclose(np.abs(P), np.abs(T), atol=1e-9): return False
        X = np.sign(P) * np.sign(T)
        return np.all(X * X[:, :1] * X[:1, :] * X[0, 0] > 0)
    out = {}
    nfull = len(matchings(n))
    for nl in (1, 2, 3, 4):
        found = None; foundp = None
        rngl = range(len(layers)) if nl <= 3 else range(nfull)       # n = 4: full-matching layers only
        for combo in itertools.product(rngl, repeat=nl):
            # D between layers: enumerate nl-1 sign diagonals (outer signs are freed by the rank-1 test)
            for ds in itertools.product(range(16), repeat=nl - 1):
                P = layers[combo[0]]
                for t in range(1, nl): P = layers[combo[t]] @ signs[ds[t - 1]] @ P
                if found is None and check(P, S4): found = (combo, ds)
                if foundp is None and nl <= 3:
                    for pi, Pm in enumerate(perms):
                        if check(Pm @ P, S4): foundp = (combo, ds, pi); break
            if found is not None and (foundp is not None or nl == 4): break
            if nl == 4 and found is not None: break
        out[nl] = (found, foundp)
        say(f"  S4 with {nl} layers: signs-only word {'FOUND' if found else 'none'}; with a free wire permutation at the end "
            f"{'FOUND' if foundp else ('none' if nl <= 3 else 'not searched')}")
        if found: say("    word:", [names[c] for c in found[0]], "signs between (index):", found[1])
        if found: break
    return out
RES["S4_words"] = {k: [bool(v[0]), bool(v[1])] for k, v in search_S4().items()}

# ------------------------------------------------------------------ candidates
def FF(a, k, G): return math.cos(k / 2) * I4 - math.sin(k / 2) * G[a]
def A_fixed(k, G): return FF(2, k[2], G) @ FF(1, k[1], G) @ FF(0, k[0], G)
def B_fixed(k, G): return FF(0, k[0], G) @ FF(1, k[1], G) @ FF(2, k[2], G)
def A_str(k, G): return FF(0, k[0]/2, G) @ FF(1, k[1]/2, G) @ FF(2, k[2], G) @ FF(1, k[1]/2, G) @ FF(0, k[0]/2, G)
def B_str(k, G): return FF(2, k[2]/2, G) @ FF(1, k[1]/2, G) @ FF(0, k[0], G) @ FF(1, k[1]/2, G) @ FF(2, k[2]/2, G)
w1 = 1 / (2 - 2 ** (1 / 3)); w0 = -2 ** (1 / 3) / (2 - 2 ** (1 / 3))
def A_yos(k, G): return A_str(w1*k, G) @ A_str(w0*k, G) @ A_str(w1*k, G)
def B_yos(k, G): return B_str(w1*k, G) @ B_str(w0*k, G) @ B_str(w1*k, G)
def A_exp(k, G): return expm(-0.5 * sum(k[a] * G[a] for a in range(3)))
TURNS = {"fixed": (A_fixed, B_fixed), "strang": (A_str, B_str), "exp": (A_exp, A_exp), "yoshida": (A_yos, B_yos)}
SCAT = {"G8": S8, "H8": H8, "G4": np.kron(np.eye(2), S4), "H4": np.kron(np.eye(2), H4)}
SCAT = {k: v.astype(complex) for k, v in SCAT.items()}
def V8(sc, kind, k, G):
    k = np.asarray(k, float); A, B = TURNS[kind]
    return Rev @ LB.blk(A(k, G), B(k, G)) @ SCAT[sc]
def U16(sc, kind, k, m=0.0):
    k = np.asarray(k, float); S = SCAT[sc]
    UL = V8(sc, kind, k, Lq); UR = S @ V8(sc, kind, k, Rq) @ S
    U = np.block([[UL, Z8], [Z8, UR]])
    if m == 0.0: return U
    return (math.cos(m) * I16 - 1j * math.sin(m) * X16) @ U

# ------------------------------------------------------------------ O_h and probes
Oh = []
for p in itertools.permutations(range(3)):
    for sg in itertools.product([-1, 1], repeat=3):
        M3 = np.zeros((3, 3))
        for i in range(3): M3[i, p[i]] = sg[i]
        Oh.append(M3)
qs_rand = rng.uniform(-0.7, 0.7, size=(6, 3))
def n_unitary_intertwiners(fn, dim):
    I = np.eye(dim, dtype=complex); cnt = 0; dims = []
    for M3 in Oh:
        rows = [np.kron(I, fn(q).T) - np.kron(fn(M3 @ q), I) for q in qs_rand]
        ns = null_space(np.vstack(rows), rcond=1e-9); dims.append(ns.shape[1])
        ok = False
        for _ in range(4):
            if ns.shape[1] == 0: break
            c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1])
            X = (ns @ c).reshape(dim, dim)
            if np.linalg.matrix_rank(X, tol=1e-7) < dim: continue
            Uu, _, Vh = np.linalg.svd(X); O = Uu @ Vh
            qv = rng.uniform(-1, 1, 3)
            if np.max(np.abs(O @ fn(qv) - fn(M3 @ qv) @ O)) < 1e-8: ok = True; break
        cnt += ok
    return cnt, sorted(set(dims))
PROBE = []
for i in range(3):
    v = [0, 0, 0]; v[i] = 1; PROBE.append(v)
for i, j in itertools.combinations(range(3), 2):
    for s in (1, -1):
        v = [0, 0, 0]; v[i] = 1; v[j] = s; PROBE.append(v)
for s in [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]: PROBE.append(list(s))
PROBE = [np.array(v, float) / np.linalg.norm(v) for v in PROBE]

def ph(M): return np.angle(np.linalg.eigvals(M))
def wrap(x): return (x + math.pi) % (2 * math.pi) - math.pi
def near0(M, shift=0.0):
    e = wrap(ph(M) - shift); return np.sort(e[np.abs(e) < math.pi / 2])

def massless_iso(sc, kind):
    """omega bands (positive, near 0) of the 8-wire step on 13 directions; relative spread S(kappa) and exponent p"""
    S = {}
    for kap in (0.02, 0.04):
        bands = []
        for u in PROBE:
            e = near0(V8(sc, kind, kap * u, Lq)); bands.append(np.sort(np.abs(e[np.abs(e) > 1e-9])))
        L = set(len(b) for b in bands)
        if len(L) != 1: S[kap] = float("nan"); continue
        B = np.array(bands); S[kap] = float(np.max((B.max(0) - B.min(0)) / B.mean(0)))
    p = math.log2(S[0.04] / S[0.02]) if S[0.02] > 1e-14 and S[0.04] == S[0.04] else float("nan")
    ncount = len(bands[0]) if len(set(len(b) for b in bands)) == 1 else -1
    return S[0.02], S[0.04], p, ncount

def massive_iso(sc, kind, m, q):
    e0 = near0(U16(sc, kind, np.zeros(3), m)); cs = []
    for u in PROBE:
        e = near0(U16(sc, kind, q * u, m))
        if len(e) != len(e0): return float("nan"), float("nan")
        cs.append((e - e0) / q ** 2)
    cs = np.array(cs); return float((cs.max(0) - cs.min(0)).max()), float(np.abs(cs).max())

def rest_masses(sc, kind, m):
    e = ph(U16(sc, kind, np.zeros(3), m)); fold = np.minimum(np.abs(e), math.pi - np.abs(e))
    return sorted(set(np.round(fold, 6)))

def shell_dev(sc, kind, m, nk=40):
    worst8 = 0; hits = []
    for _ in range(nk):
        k = rng.uniform(-2 * math.pi, 2 * math.pi, 3); phi = float(LB.theta(k))      # the spin-1/2 band's phi (oms is the scalar pair's)
        w = math.acos(math.cos(m) * math.cos(phi))
        e = ph(U16(sc, kind, k, m))
        d = np.sort(np.minimum(np.abs(wrap(e - w)), np.abs(wrap(e + w))))
        hits.append(int(np.sum(d < 1e-9))); worst8 = max(worst8, d[3])
    return min(hits), float(worst8)

def spin_check(sc, kind):
    Vf = lambda k: V8(sc, kind, k, Lq)
    V0 = Vf(np.zeros(3)); w, v = np.linalg.eig(V0)
    idx = [i for i in range(8) if abs(w[i] - 1) < 1e-8]
    if len(idx) < 2: return "no unit-eigenvalue space (dim %d)" % len(idx)
    Q, _ = np.linalg.qr(v[:, idx]); h = 1e-6; G = []
    for a in range(3):
        e = np.zeros(3); e[a] = h
        dV = (Vf(e) - Vf(-e)) / (2 * h); g = Q.conj().T @ dV @ Q / 1j; G.append((g + g.conj().T) / 2)
    cas = sum(g @ g for g in G); ww, vv = np.linalg.eigh(cas); sub = vv[:, ww > 0.5]
    if sub.shape[1] == 0: return "no spin-1/2 sector (Casimir max %.3f, dim %d)" % (ww.max(), len(idx))
    G4 = [sub.conj().T @ g @ sub for g in G]
    comm = G4[0] @ G4[1] - G4[1] @ G4[0]
    sgn = 1 if np.abs(comm - 1j * G4[2]).max() < 1e-4 else (-1 if np.abs(comm + 1j * G4[2]).max() < 1e-4 else 0)
    if sgn == 0: return "generators do not close (dim %d)" % sub.shape[1]
    n = np.array([1, 1, 1.0]) / math.sqrt(3); Jn = sgn * sum(n[a] * G4[a] for a in range(3))
    ev = np.linalg.eigvals(expm(2j * math.pi * Jn))
    return "spin-1/2 sector dim %d, full turn eigenvalues %s" % (sub.shape[1], sorted(set(np.round(ev.real, 6))))

def weyl_block(kind):
    """forward block A(k): eigenangle psi against the published Weyl walk cos psi = c0 c1 c2 - s0 s1 s2 (c = cos(k/2), s = sin(k/2))"""
    A, _ = TURNS[kind]; errs = {}
    for kap in (0.05, 0.1, 0.2):
        worst = 0
        for _ in range(30):
            k = kap * rng.normal(size=3) / 1.7
            M = A(k, Lq); ev = np.linalg.eigvals(M)
            psi = abs(np.angle(ev[0])); c = np.cos(k / 2); s = np.sin(k / 2)
            worst = max(worst, abs(math.cos(psi) - (c[0]*c[1]*c[2] - s[0]*s[1]*s[2])))
        errs[kap] = worst
    return errs

def periodic(sc, kind):
    best = {}
    for P in (2 * math.pi, 4 * math.pi, 8 * math.pi):
        er = 0
        for _ in range(8):
            k = rng.uniform(-1, 1, 3); k2 = k.copy(); k2[rng.integers(3)] += P
            a = V8(sc, kind, k, Lq); b = V8(sc, kind, k2, Lq)
            er = max(er, min(np.abs(a - b).max(), np.abs(a + b).max()))
        best[round(P / math.pi)] = er
    return best

# ------------------------------------------------------------------ part 2/3: the table
say("\n=== 2/3. Facts and observer-side checks per candidate ===")
rows = []
for sc in SCAT:
    S = SCAT[sc]
    scat_inv = bool(np.allclose(S @ S, np.eye(8)))
    scat_unit = bool(np.allclose(S.conj().T @ S, np.eye(8)))
    for kind in ("fixed", "strang", "exp", "yoshida"):
        t = time.time()
        r = dict(scatter=sc, turn=kind)
        k = rng.uniform(-1.5, 1.5, 3)
        V = V8(sc, kind, k, Lq)
        r["unitary_err"] = float(np.abs(V.conj().T @ V - I8).max())
        r["U16_unitary_err"] = float(np.abs(U16(sc, kind, k, 0.3).conj().T @ U16(sc, kind, k, 0.3) - I16).max())
        r["scatter_unitary"] = scat_unit; r["scatter_twice_identity"] = scat_inv
        V0 = V8(sc, kind, np.zeros(3), Lq)
        r["step_k0_twice_identity"] = bool(np.allclose(V0 @ V0, I8))
        order0 = next((n for n in range(1, 25) if np.allclose(np.linalg.matrix_power(V0, n), I8, atol=1e-9)), None)
        r["step_k0_order"] = order0
        r["step_generic_finite_order_le60"] = any(np.allclose(np.linalg.matrix_power(V, n), I8, atol=1e-8) for n in range(1, 61))
        r["period_error"] = periodic(sc, kind)
        c8, d8 = n_unitary_intertwiners(lambda q: V8(sc, kind, q, Lq), 8)
        c16, d16 = n_unitary_intertwiners(lambda q: U16(sc, kind, q, 0.3), 16)
        r["Oh_8wire_unitary_intertwiners"] = c8; r["Oh_16wire_mass_unitary_intertwiners"] = c16
        r["massless_S02_S04_p_nbands"] = massless_iso(sc, kind)
        for m in (0.05, 0.3):
            r[f"massive_spread_curv_m{m}_q1e-3"] = massive_iso(sc, kind, m, 1e-3)
            r[f"massive_spread_curv_m{m}_q2e-3"] = massive_iso(sc, kind, m, 2e-3)
        r["rest_masses_m0.05"] = rest_masses(sc, kind, 0.05)
        r["shell_minhits_worst8th_m0.3"] = shell_dev(sc, kind, 0.3)
        r["spin"] = spin_check(sc, kind)
        rows.append(r)
        say(f"-- {sc:3s} + {kind:8s} ({time.time()-t:.0f}s) unit err {r['unitary_err']:.1e}/{r['U16_unitary_err']:.1e}; step(0)^2=1: {r['step_k0_twice_identity']} (order {order0}); "
            f"generic finite order<=60: {r['step_generic_finite_order_le60']}")
        say(f"     period err (k_a -> k_a + n pi) {r['period_error']}; O_h unitary intertwiners 8w: {c8}/48, 16w+mass: {c16}/48")
        s02, s04, p, nb = r["massless_S02_S04_p_nbands"]
        say(f"     massless: bands {nb}, rel spread over 13 dirs at kappa .02/.04 = {s02:.2e}/{s04:.2e}, exponent p = {p:.2f}")
        for m in (0.05, 0.3):
            a1, b1 = r[f"massive_spread_curv_m{m}_q1e-3"]; a2, b2 = r[f"massive_spread_curv_m{m}_q2e-3"]
            say(f"     m={m}: curvature spread q=1e-3: {a1:.3e} (max curv {b1:.3e}); q=2e-3: {a2:.3e}; ratio {a2/a1 if a1 else float('nan'):.2f}")
        say(f"     rest |gaps| (folded) m=0.05: {r['rest_masses_m0.05']}; shell (m=0.3): min hits of 16 (4 expected) within 1e-9 = {r['shell_minhits_worst8th_m0.3'][0]}, 4th-nearest worst {r['shell_minhits_worst8th_m0.3'][1]:.2e}")
        say(f"     spin: {r['spin']}")

say("\n=== forward block against the published Weyl walk (cos psi = c0c1c2 - s0s1s2), error vs |k| ===")
RES["weyl_block"] = {}
for kind in TURNS:
    e = weyl_block(kind); RES["weyl_block"][kind] = e
    say(f"  {kind:8s}: {', '.join(f'{k}: {v:.2e}' for k, v in e.items())}")

say("\n=== distance of finite words from exp(-1/2 k.G) (operator norm of the 4x4 turn, direction (1,1,1)/sqrt3) ===")
RES["dist_to_exp"] = {}
for kind in ("fixed", "strang", "yoshida"):
    ds = []
    for kap in (0.05, 0.1, 0.2, 0.4):
        k = kap * np.ones(3) / math.sqrt(3)
        ds.append(float(np.linalg.norm(TURNS[kind][0](k, Lq) - A_exp(k, Lq), 2)))
    RES["dist_to_exp"][kind] = ds
    say(f"  {kind:8s}: {['%.2e' % d for d in ds]}  exponent(0.1->0.2) = {math.log2(ds[2]/ds[1]):.2f}")


say("\n=== shell at small k (G8 scatter, m=0.3): 4th-nearest eigenphase to +-w, w = arccos(cos m cos theta(k)) ===")
RES["shell_small_k"] = {}
for kind in TURNS:
    out = []
    for kap in (0.05, 0.1, 0.2, 0.4):
        wst = 0
        for _ in range(20):
            k = kap * rng.normal(size=3) / 1.7
            w = math.acos(math.cos(0.3) * math.cos(float(LB.theta(k)))); e = ph(U16("G8", kind, k, 0.3))
            d = np.sort(np.minimum(np.abs(wrap(e - w)), np.abs(wrap(e + w)))); wst = max(wst, d[3])
        out.append(wst)
    RES["shell_small_k"][kind] = out
    say(f"  {kind:8s}: {['%.2e' % x for x in out]}")

RES["rows"] = rows; RES["S4_word_note"] = "see out.txt"
RES["seconds"] = time.time() - T0
say(f"\nTotal {time.time()-T0:.0f} s")
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o))
open(os.path.join(HERE, "out.txt"), "w").write("\n".join(OUT) + "\n")
