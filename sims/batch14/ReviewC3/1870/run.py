#!/usr/bin/env python3
"""Run 1870: Koide's form as a ring seen sideways (A), share-product phases for other kinds (B),
amplification candidates and the near-cancellation (C), ring of five (D).  Exact where marked; guides only.
Writes only inside sims/run1870.  No Lean.  Measured values: PDG REST service (fetched 4 Dec 2026), see PDG below."""
import sys, json, math, collections, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

# ---------------------------------------------------------------- E8 set-up (as run 1865)
R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def ip(u, v): return int(np.asarray(u, dtype=object) @ C.astype(object) @ np.asarray(v, dtype=object))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0])}
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (7, 8)}
W8 = word(OUTW[8], refl(TH[8])); assert (W8 == ln9.W_MAT.astype(np.int64)).all()
W7 = word(OUTW[7], refl(TH[7]))
def mpow(M, k):
    r = I8.copy()
    for _ in range(k): r = M @ r
    return r
Fm = S[7] @ S[8]
ELEM = {"F=s7s8": Fm, "W7^4": mpow(W7, 4), "W^10": mpow(W8, 10)}
for k, M in ELEM.items():
    assert (mpow(M, 3) == I8).all() and not (M == I8).all(), k
def perm(M):
    im = (M @ R.T).T
    return [IDX[tuple(int(v) for v in r)] for r in im]
PERM = {k: perm(M) for k, M in ELEM.items()}
def orbits3(p):
    seen = set(); out = []
    for i in range(N):
        if i in seen: continue
        o = [i, p[i], p[p[i]]]
        if len(set(o)) == 3: out.append(tuple(o))
        seen |= set(o)
    return out
ORB = {k: orbits3(p) for k, p in PERM.items()}
say("elements of order 3 and their orbits of size 3 on the 240 roots:", {k: len(v) for k, v in ORB.items()})

# matter labels
lab = np.array([lh.copy_of(tuple(int(v) for v in r)) or 0 for r in ln9.ROOTS])
RB = ln9.RB
def kind_of(i):
    nm = RB['labels'][i]['name']
    return nm
famtri = [o for o in ORB["F=s7s8"] if all(lab[i] != 0 for i in o)]
say("F orbits of size 3 inside the 128 matter roots:", len(famtri), "| copies along an orbit:", collections.Counter(tuple(int(lab[i]) for i in o) for o in famtri).most_common(4))
kinds_tri = collections.Counter(tuple(kind_of(i) for i in o) for o in famtri)
say("example names along family triangles (reading-B names):", list(kinds_tri)[:6])

# directions v (integer vectors in simple-root coordinates, with a common denominator)
Cinv = np.rint(np.linalg.inv(C.astype(float))).astype(np.int64); assert (Cinv @ C == I8).all()
DIR = {}
for i, r in enumerate(R): DIR[f"root{i}"] = (tuple(int(x) for x in r), 1)
for k in range(8): DIR[f"w{k+1}"] = (tuple(int(x) for x in Cinv[:, k]), 1)
TH8 = tuple(int(x) for x in ln9.THETA8)
DIR["theta"] = (TH8, 1)
DIR["b"] = (tuple(int(x) for x in ln9.B_A), 1)
DIR["gamma'"] = ((1, 2, 2, 3, 2, 2, 1, 1), 1)
DIR["gamma0"] = (tuple(int(x) for x in ln9.GAMMA0), 1)
# tau_4 as in run 1865
CENT = {j: sum(R[i] for i in range(N) if lab[i] == j) for j in (1, 2, 3, 4)}
A_ = {j: [Fr(int(v), 16) for v in CENT[j]] for j in CENT}
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
TAUV = []
for r in R:
    u = [Fr(int(r[i])) - A_[1][i] - A_[2][i] for i in range(8)]
    if fip(u, u) == 1 and all(fip(u, A_[j]) == 0 for j in A_):
        t = {j: [A_[j][i] + u[i] / 2 for i in range(8)] for j in A_}
        if all(fip(t[i], t[j]) == (1 if i == j else 0) for i in t for j in t): TAUV.append(t)
say("usable tau sets:", len(TAUV))
for n, t in enumerate(TAUV):
    for j in (1, 2, 3, 4):
        den = int(np.lcm.reduce([x.denominator for x in t[j]]))
        DIR[f"tau{j}_{n}"] = (tuple(int(x * den) for x in t[j]), den)
for j in (1, 2, 3, 4):
    den = int(np.lcm.reduce([x.denominator for x in A_[j]]))
    DIR[f"centroid{j}"] = (tuple(int(x * den) for x in A_[j]), den)
# fixed (F-fixed) vector omega_6-like: sum of orbit of theta under F
def reading(orb, vint):
    return tuple(ip(R[i], vint) for i in orb)
def analyse(g):
    g0, g1, g2 = g
    s = g0 + g1 + g2
    z2 = Fr((2 * g0 - g1 - g2) ** 2, 9) + Fr((g1 - g2) ** 2, 3)   # A^2
    c0 = Fr(s, 3)
    if c0 == 0: ratio = None
    else: ratio = z2 / (c0 * c0)
    num = (2 * g0 - g1 - g2) ** 2
    t2 = None if num == 0 else Fr(3 * (g1 - g2) ** 2, num)       # tan^2 phi
    sixth = (t2 is None) or (t2 in (0, Fr(1, 3), 3))
    sq = g0 * g0 + g1 * g1 + g2 * g2
    Q = None if s == 0 else Fr(sq, s * s)
    return dict(c0=c0, A2=z2, ratio=ratio, sixth=sixth, Q=Q, t2=t2)
def phase(g):
    g0, g1, g2 = g
    if g0 + g1 + g2 < 0: g0, g1, g2 = -g0, -g1, -g2
    x = (2 * g0 - g1 - g2) / 3.0; y = (g1 - g2) / math.sqrt(3)
    ph = math.atan2(-y, x)  # z = x - i y? see derivation: g_t = c0 + Re(z e^{2 pi i t/3}), z = (2/3) sum g_t e^{-2 pi i t/3}
    # (2/3) sum g_t e^{-i 2pi t/3} = (2/3)(g0 + g1 (-1/2 - i s) + g2 (-1/2 + i s)),  s = sqrt3/2  ->  x + i*(-(g1-g2)/sqrt3)
    ph = math.atan2(-(g1 - g2) / math.sqrt(3), (2 * g0 - g1 - g2) / 3.0)
    return (ph + math.pi / 3) % (2 * math.pi / 3) - math.pi / 3

# ---------------------------------------------------------------- A. scan
say("\n=== A. the ring of three seen sideways: g_t = <X^t a, v> = c0 + A cos(phi + 2 pi t/3) ===")
A_RES = {}
dirnames = list(DIR)
for en, orbs in list(ORB.items()):
    tot = bal = zc0 = sixthc = 0
    balrows = collections.Counter(); phases = collections.Counter(); ratios = collections.Counter()
    for dn in dirnames:
        v, den = DIR[dn]
        for o in orbs:
            g = reading(o, np.array(v, dtype=object))
            an = analyse(g); tot += 1
            if an['ratio'] is None: zc0 += 1; continue
            ratios[an['ratio']] += 1
            if an['ratio'] == 2:
                bal += 1
                balrows[(dn.rstrip('0123456789_') if dn.startswith(('root', 'tau', 'centroid')) else dn, tuple(sorted(g)), str(an['c0']))] += 1
                phases[round(phase(g), 6)] += 1
                if an['sixth']: sixthc += 1
    A_RES[en] = dict(readings=tot, c0_zero=zc0, balanced=bal, balanced_phase_multiple_of_pi_over_6=sixthc,
                     distinct_ratios=len(ratios), top_ratios=[(str(k), v) for k, v in ratios.most_common(5)])
    A_RES[en]["all_ratios"] = sorted(str(k) for k in ratios)
    say(f"{en}: all distinct A^2/c0^2 values: {sorted(ratios, key=lambda x: float(x))}")
    ph_sixth = collections.Counter(); ph_other = collections.Counter()
    for dn in dirnames:
        v, den = DIR[dn]
        for o in orbs:
            g = reading(o, np.array(v, dtype=object)); an = analyse(g)
            if an['ratio'] is None: continue
            (ph_sixth if an['sixth'] else ph_other)[round(phase(g), 5)] += 1
    say(f"   phases (c0 != 0): multiple of pi/6: {sum(ph_sixth.values())} readings, values {dict(sorted(ph_sixth.items()))}; other: {sum(ph_other.values())} readings, {len(ph_other)} distinct values, e.g. {dict(sorted(ph_other.items())[:8])}")
    A_RES[en]["phases_sixth"] = sum(ph_sixth.values()); A_RES[en]["phases_other"] = sum(ph_other.values())
    say(f"{en}: {tot} readings (orbits x directions); c0 = 0 in {zc0}; balanced (A^2/c0^2 = 2 exactly): {bal}; of those with phase a multiple of pi/6: {sixthc}; distinct values of A^2/c0^2: {len(ratios)}; commonest {[(str(k), v) for k, v in ratios.most_common(5)]}")
    for k, v in balrows.most_common(12): say("   balanced pattern (direction class, sorted g, c0, #):", k, v)
    if phases: say("   balanced phases (rad, mod 2pi/3), counts:", dict(sorted(phases.items())[:12]), ("..." if len(phases) > 12 else ""))
    # restricted to matter triangles for F
    if en.startswith("F"):
        mt = [o for o in orbs if all(lab[i] != 0 for i in o)]
        mb = 0; mrows = collections.Counter()
        for dn in dirnames:
            v, den = DIR[dn]
            for o in mt:
                g = reading(o, np.array(v, dtype=object)); an = analyse(g)
                if an['ratio'] == 2: mb += 1; mrows[(dn if not dn.startswith('root') else 'root', tuple(sorted(g)))] += 1
        say(f"   matter triangles of F: {len(mt)}; balanced readings among them over all directions: {mb}", dict(mrows.most_common(8)))
        A_RES[en]["matter_triangles"] = len(mt); A_RES[en]["matter_balanced"] = mb

# focus: Q along key directions for the F matter triangles; and the (1,0,-1) readings
say("\nF matter triangles along key directions: distinct (sorted readings -> Q = 2/3 + ...), by kind")
keyd = ["theta", "b", "gamma'", "gamma0", "tau4_0", "centroid4"] + [f"w{k}" for k in range(1, 9)]
tabQ = collections.defaultdict(collections.Counter)
for dn in keyd:
    if dn not in DIR: continue
    v, den = DIR[dn]
    for o in famtri:
        g = reading(o, np.array(v, dtype=object)); an = analyse(g)
        tabQ[dn][(g if an['c0'] != 0 or True else g, str(an['Q']) if an['Q'] is not None else 'c0=0')] += 1
for dn in keyd:
    if dn in tabQ:
        items = sorted(tabQ[dn].items(), key=lambda kv: -kv[1])
        say(f"  v = {dn}:", "; ".join(f"{g} Q={q} x{n}" for (g, q), n in items[:6]), ("..." if len(items) > 6 else ""))
# readings (1,0,-1)
cnt101 = 0; ex101 = None
for en, orbs in ORB.items():
    for dn in dirnames:
        v, den = DIR[dn]
        if den != 1 or not dn.startswith(("root", "theta", "gamma", "b")): continue
        for o in orbs:
            g = reading(o, np.array(v, dtype=object))
            if sorted(g) == [-1, 0, 1]: cnt101 += 1
say("readings that are a permutation of (1, 0, -1) (shares 1/3, 2/3; alpha omega = 2/9; c0 = 0, A^2/c0^2 infinite, Q = 1/2), all three elements, root-type directions:", cnt101)
A_RES["n_(1,0,-1)"] = cnt101
# shares of triangles that are balanced: a zero entry?
# which integer triples are balanced at all (3 sum g^2 = 2 (sum g)^2) with |g| <= 12
sol = sorted({tuple(sorted(t)) for t in itertools.product(range(-12, 13), repeat=3) if sum(t) > 0 and 3 * sum(x * x for x in t) == 2 * sum(t) ** 2})
say("integer balanced triples, |g| <= 12, sum > 0:", sol[:30], "... total", len(sol))
A_RES["balanced_integer_triples_le12"] = [list(s) for s in sol]

# ---------------------------------------------------------------- measured values (PDG REST service, 4 Dec 2026; MeV)
PDG = {  # node: (value MeV, error MeV, node, what the service says)
 "e": (0.51099895069, 1.6e-10, "S003M"), "mu": (105.6583755, 2.3e-6, "S004M"), "tau": (1776.93246513409, 0.0875, "S035M"),
 "u": (2.16, 0.07, "Q002M"), "c": (1272.9, 4.5, "Q004M"), "t": (172603.5595874743, 272.0, "Q007TP"),
 "d": (4.70, 0.07, "Q001M"), "s": (92.9, 0.7, "Q003M"), "b": (4186.0, 6.0, "Q005M")}
TRIPLES = {"leptons e,mu,tau": ("e", "mu", "tau"), "up u,c,t": ("u", "c", "t"), "down d,s,b": ("d", "s", "b")}
def meas_ratios(tr):
    m = [PDG[x][0] for x in tr]; e = [PDG[x][1] for x in tr]
    r1 = m[1] / m[0]; r2 = m[2] / m[1]
    s1 = r1 * math.hypot(e[0] / m[0], e[1] / m[1]); s2 = r2 * math.hypot(e[1] / m[1], e[2] / m[2])
    Q = sum(m) / sum(math.sqrt(x) for x in m) ** 2
    return r1, s1, r2, s2, Q
say("\nMeasured (PDG service, 2026 edition; MeV): " + ", ".join(f"{k}={v[0]}±{v[1]:.3g} ({v[2]})" for k, v in PDG.items()))
say("Scheme caveat: u, d, s are MSbar masses at 2 GeV (PDG convention from memory of the review; the service returns only 'OUR EVALUATION'); c is MSbar m_c(m_c), b is MSbar m_b(m_b), t is the direct-measurement value (not MSbar). So a quark triple mixes scales; every quark comparison is a guide with at least per-cent scale ambiguity (running between 2 GeV and m_t changes m_u,m_d,m_s by factors of about 0.6).")
MEAS = {}
for tn, tr in TRIPLES.items():
    r1, s1, r2, s2, Q = meas_ratios(tr); MEAS[tn] = (r1, s1, r2, s2, Q)
    say(f"  {tn}: m2/m1 = {r1:.5g}±{s1:.2g}, m3/m2 = {r2:.5g}±{s2:.2g}, Q = {Q:.5f}, needed A^2 = 6Q-2 = {6*Q-2:.4f}")

# ---------------------------------------------------------------- B. share-product phases
say("\n=== B. delta and amplitude candidates (guide) ===")
def sig(delta, A2):
    A = math.sqrt(A2)
    return [1 + A * math.cos(delta + 2 * math.pi * n / 3) for n in range(3)]
def ratios_of(delta, A2):
    m = sorted(s * s for s in sig(delta, A2))
    if m[0] < 1e-300: return None
    return m[1] / m[0], m[2] / m[1], m
def sg_(shares): return shares
FAM = (Fr(1, 3), Fr(2, 3)); H12 = (Fr(1, 2), Fr(1, 2)); S35 = (Fr(3, 5), Fr(2, 5)); QS = (Fr(7, 15), Fr(8, 15)); DS = (Fr(8, 15), Fr(7, 15)); ES = (Fr(4, 5), Fr(1, 5))
DELTA_OPTS = [("d1 L,X: 1/4", Fr(1, 4), H12), ("d2 u^c: 6/25", Fr(6, 25), S35), ("d3 Q: 56/225", Fr(56, 225), QS), ("d4 d^c: 56/225", Fr(56, 225), DS),
              ("d5 e^c: 4/25", Fr(4, 25), ES), ("d6 family 2/9", Fr(2, 9), FAM), ("d7 (2/9)/3", Fr(2, 27), FAM), ("d8 (2/9)(2/3)", Fr(4, 27), FAM), ("d9 gamma bit: 0", Fr(0), FAM)]
def amp_opts(sh):
    a, w = sh
    return [("2", Fr(2)), ("2w/a", 2 * w / a), ("2/a", 2 / a), ("2(2w)^2", 2 * (2 * w) ** 2), ("2a/w", 2 * a / w)]
hits = []; tab = []
ntest = 0
for tn, tr in TRIPLES.items():
    r1, s1, r2, s2, Q = MEAS[tn]
    for dn, d, sh in DELTA_OPTS:
        for an_, A2 in amp_opts(sh):
            ntest += 1
            rr = ratios_of(float(d), float(A2))
            if rr is None: tab.append((tn, dn, an_, None)); continue
            p1, p2, m = rr
            e1 = p1 / r1 - 1; e2 = p2 / r2 - 1
            ll1 = math.log(p1 / r1); ll2 = math.log(p2 / r2)
            lepton = tn.startswith("lepton")
            if lepton: hit = (abs(p1 - r1) < 3 * s1 and abs(p2 - r2) < 3 * s2 and abs(e1) < .01 and abs(e2) < .01)
            else: hit = abs(ll1) < 0.05 and abs(ll2) < 0.05
            tab.append((tn, dn, an_, float(A2), p1, p2, e1, e2, hit))
            if hit: hits.append((tn, dn, an_, float(A2), p1, p2, e1, e2))
say(f"tests: {ntest} (delta option x amplitude option x triple); hits by the pre-registered rule: {len(hits)}")
for h in hits: say("  HIT:", h)
# best-by-triple table (smallest max |ln mismatch|)
for tn in TRIPLES:
    rows = [t for t in tab if t[0] == tn and t[3] is not None]
    rows.sort(key=lambda t: max(abs(math.log1p(t[6])), abs(math.log1p(t[7]))) if len(t) > 6 else 9)
    r1, s1, r2, s2, Q = MEAS[tn]
    say(f" {tn}: measured m2/m1={r1:.5g}, m3/m2={r2:.5g}; five closest candidates (pred m2/m1, m3/m2, mismatch % ):")
    for t in rows[:5]:
        say(f"     {t[1]:16s} A^2={t[2]:9s}({t[3]:.4g}): {t[4]:.5g}, {t[5]:.5g}  ({100*t[6]:+.2f}%, {100*t[7]:+.2f}%)")
# the control row: leptons at d6, A^2 = 2
rr = ratios_of(2 / 9, 2.0); say("control: leptons delta = 2/9, A^2 = 2:", rr[0], rr[1], rr[0] * rr[1])
# diagnostic: two-parameter fit (A, delta), masses = sigma^2 (sign of sigma irrelevant): a FIT, always solvable, a guide only
say("diagnostic 2-parameter fit (guide only; two ratios, two parameters: always solvable, so this is not a test): the (A^2, delta) that reproduces both measured ratios exactly")
FIT = {}
dg = np.linspace(0, math.pi / 3, 3001)[:, None]; Ag = np.linspace(0.2, 3.5, 3301)[None, :]
def mats(dl, A):
    s_ = np.stack([1 + A * np.cos(dl + 2 * math.pi * n / 3) for n in range(3)])
    m = np.sort(s_ * s_, axis=0); return m
for tn in TRIPLES:
    r1, s1, r2, s2, Q = MEAS[tn]
    m = mats(dg, Ag)
    with np.errstate(all='ignore'):
        e = (np.log(m[1] / m[0]) - math.log(r1)) ** 2 + (np.log(m[2] / m[1]) - math.log(r2)) ** 2
    e = np.where(np.isfinite(e), e, 9e9)
    i, j = np.unravel_index(np.argmin(e), e.shape)
    d0, A0 = float(dg[i, 0]), float(Ag[0, j])
    # local refine by shrinking grid
    for it in range(6):
        wd = (math.pi / 3 / 3000) * 2 / 10 ** it; wA = (3.3 / 3300) * 2 / 10 ** it
        dg2 = np.linspace(d0 - wd, d0 + wd, 401)[:, None]; Ag2 = np.linspace(A0 - wA, A0 + wA, 401)[None, :]
        m = mats(dg2, Ag2)
        with np.errstate(all='ignore'):
            e = (np.log(m[1] / m[0]) - math.log(r1)) ** 2 + (np.log(m[2] / m[1]) - math.log(r2)) ** 2
        e = np.where(np.isfinite(e), e, 9e9); i, j = np.unravel_index(np.argmin(e), e.shape); d0, A0 = float(dg2[i, 0]), float(Ag2[0, j])
    sgs = sig(d0, A0 * A0)
    FIT[tn] = dict(A2=A0 * A0, delta=d0, resid=float(e[i, j]), sigmas=sgs)
    say(f"  {tn}: A^2 = {A0*A0:.5f}, delta = {d0:.6f}, sigma = {[round(x,4) for x in sgs]} (negative sigma: {any(x<0 for x in sgs)}), residual {e[i,j]:.1e}   [share products: 2/9={2/9:.5f}, 6/25=0.24, 56/225={56/225:.5f}, 1/4, 4/25=0.16, 2/27={2/27:.5f}, 4/27={4/27:.5f}]")
# look-elsewhere: chance that a random delta hits (A^2 = 2, and the demanded A^2 version)
say("look-elsewhere (guide): fraction of delta in [0, pi/3) that satisfies the hit rule, for A^2 = 2 and for each triple")
LEC = {}
for tn in TRIPLES:
    r1, s1, r2, s2, Q = MEAS[tn]; lep = tn.startswith("lepton")
    ds = np.linspace(0, math.pi / 3, 60001)
    out = []
    for A2 in (2.0, 6 * Q - 2):
        c = 0
        for d in ds:
            rr = ratios_of(d, A2)
            if rr is None: continue
            if lep: ok = abs(rr[0] - r1) < 3 * s1 and abs(rr[1] - r2) < 3 * s2 and abs(rr[0] / r1 - 1) < .01 and abs(rr[1] / r2 - 1) < .01
            else: ok = abs(math.log(rr[0] / r1)) < .05 and abs(math.log(rr[1] / r2)) < .05
            c += ok
        out.append(c / len(ds))
    LEC[tn] = out
    say(f"  {tn}: chance per random delta at A^2=2: {out[0]:.4f}; at the demanded A^2: {out[1]:.4f}")
exp_hits = 0.0
dsx = np.linspace(0, math.pi / 3, 4001)
for tn in TRIPLES:
    r1, s1, r2, s2, Q = MEAS[tn]; lep = tn.startswith("lepton")
    for dn, d, sh in DELTA_OPTS:
        for an_, A2 in amp_opts(sh):
            c = 0
            for d_ in dsx:
                rr = ratios_of(d_, float(A2))
                if rr is None: continue
                if lep: ok = abs(rr[0] - r1) < 3 * s1 and abs(rr[1] - r2) < 3 * s2 and abs(rr[0] / r1 - 1) < .01 and abs(rr[1] / r2 - 1) < .01
                else: ok = abs(math.log(rr[0] / r1)) < .05 and abs(math.log(rr[1] / r2)) < .05
                c += ok
            exp_hits += c / len(dsx)
say(f"  expected number of chance hits among the 135 tests if delta were a random number in [0, pi/3) (each test at its own amplitude): {exp_hits:.3f}")
RES["B_expected_chance_hits"] = exp_hits

# ---------------------------------------------------------------- C. amplification
say("\n=== C. amplification ===")
mr = {"mu/e": PDG['mu'][0] / PDG['e'][0], "tau/e": PDG['tau'][0] / PDG['e'][0], "c/u": PDG['c'][0] / PDG['u'][0], "t/c": PDG['t'][0] / PDG['c'][0],
      "s/d": PDG['s'][0] / PDG['d'][0], "b/s": PDG['b'][0] / PDG['s'][0], "t/e": PDG['t'][0] / PDG['e'][0]}
cands = {}
for n in range(1, 16):
    for nm, x in (("(1/4)", .25), ("(3/4)", .75), ("(1/8)", .125), ("(7/8)", .875)):
        cands[f"{nm}^{n}"] = x ** n
for n in (4, 7, 15, 16): cands[f"2^{n}"] = 2.0 ** n
for n in range(1, 16): cands[f"2^{n}"] = 2.0 ** n
base = dict(cands)
def chance_of(cd):
    vv = {}
    for k, x in cd.items():
        if x > 1: vv[k] = x
        elif x < 1: vv["1/" + k] = 1 / x
    lgs = sorted(set(round(math.log(x), 9) for x in vv.values()))
    lo_, hi_ = math.log(20), math.log(2e5); tot_ = 0.0; end_ = None
    for a, b in sorted((max(lo_, x - 0.05), min(hi_, x + 0.05)) for x in lgs if lo_ - .05 <= x <= hi_ + .05):
        if a > b: continue
        if end_ is None or a > end_: tot_ += b - a; end_ = b
        elif b > end_: tot_ += b - end_; end_ = b
    return vv, lgs, tot_ / (hi_ - lo_)
vals0, lg0, ch0 = chance_of(base)
say(f"SINGLE POWERS only (pre-registered set: (1/4)^n, (3/4)^n, (1/8)^n, (7/8)^n, 2^n for n = 1..15, taken as heavier-over-lighter ratios): {len(vals0)} numbers; chance that a random ratio in [20, 2e5] lies within 5% of one: {ch0:.3f}")
for k, r in mr.items():
    near = sorted(((abs(math.log(x / r)), kk, x) for kk, x in vals0.items()))[0]
    say(f"   {k:6s} {r:11.5g}: nearest single power {near[1]} = {near[2]:.5g} ({100*(near[2]/r-1):+.2f}%){' WITHIN 5%' if near[0] < .05 else ''}")
RES["C_single_chance"] = ch0
for (a, x), (b, y) in itertools.combinations(list(base.items()), 2):
    cands[f"{a}*{b}"] = x * y; cands[f"{a}/{b}"] = x / y
# only values > 1 matter for ratios of heavier to lighter; use inverse too
vals = {}
for k, x in cands.items():
    if x > 1: vals[k] = x
    elif x < 1: vals["1/" + k] = 1 / x
lg = np.array(sorted(set(round(math.log(x), 9) for x in vals.values())))
say(f"structure numbers tried (exact products/ratios of coin numbers and powers of 2, heavier-over-lighter form): {len(vals)} distinct log-values {len(lg)}")
# chance that a random log-uniform ratio in [20, 2e5] is within 5 per cent of one of them
lo, hi = math.log(20), math.log(2e5)
cov = 0.0
iv = sorted((max(lo, x - 0.05), min(hi, x + 0.05)) for x in lg if lo - .05 <= x <= hi + .05)
cur = lo
tot = 0.0; end = None
for a, b in iv:
    if a > b: continue
    if end is None or a > end: tot += b - a; end = b
    elif b > end: tot += b - end; end = b
chance_struct = tot / (hi - lo)
say(f"chance that a random ratio in [20, 2e5] lies within 5% of some structure number: {chance_struct:.3f} (so about {chance_struct*7:.1f} of 7 expected by chance): SLIP: the pre-registered 'products and ratios of two' make the set so dense that a match carries no information; the products are reported below only as the nearest ones and are NOT counted as hits")
CROWS = []
for k, r in mr.items():
    l2 = math.log2(r); nearint = abs(l2 - round(l2)); best = min(lg, key=lambda x: abs(x - math.log(r)))
    bk = [kk for kk, xx in vals.items() if abs(math.log(xx) - best) < 1e-8][:2]
    CROWS.append(dict(ratio=k, value=r, log2=l2, dist_to_int=nearint, nearest_structure=bk, struct_dev_pct=100 * (math.exp(best) / r - 1)))
    say(f"  {k:6s} = {r:12.5g}  log2 = {l2:8.4f}  (distance to integer {nearint:.3f}{' <-- within 0.05' if nearint < .05 else ''}); nearest structure number {bk}: {100*(math.exp(best)/r-1):+.2f}%")
say("  near-integer log2 hits (rule 0.05): ", sum(1 for c in CROWS if c['dist_to_int'] < .05), "of 7 (chance 10% each, 0.7 expected).  Note: t/e = (t/c)(c/u)(u/e)-type chains and mu/e, tau/e, t/e are not independent, and the quark ratios mix scales.")
# overlaps of matter-root sign patterns in a copy
cp1 = [i for i in range(N) if lab[i] == 1]; cp2 = [i for i in range(N) if lab[i] == 2]
h11 = collections.Counter(ip(R[a], R[b]) for a in cp1 for b in cp1 if a < b); h12 = collections.Counter(ip(R[a], R[b]) for a in cp1 for b in cp2)
say("inner products between members of one copy (16 members):", dict(sorted(h11.items())), "| between copy 1 and copy 2 members:", dict(sorted(h12.items())))
# Koide cancellation
sg0 = sig(2 / 9, 2.0)
s_sorted = sorted(sg0)
say("Koide at delta=2/9, A=sqrt2: sigma =", [round(x, 6) for x in s_sorted])
tot_log = 2 * math.log(s_sorted[2] / s_sorted[0]); first = 2 * math.log(s_sorted[1] / s_sorted[0]); second = 2 * math.log(s_sorted[2] / s_sorted[1])
say(f"ln(m_tau/m_e) = {tot_log:.4f} = ln(m_mu/m_e) {first:.4f} ({100*first/tot_log:.1f}%) + ln(m_tau/m_mu) {second:.4f} ({100*second/tot_log:.1f}%)")
# without cancellation: max hierarchy over delta with min sigma >= thr
say(f"  at delta = 0 (the degenerate edge, no cancellation) sigma = {sorted(sig(0,2.0))}: ratio of masses {(max(sig(0,2.0))/min(sig(0,2.0)))**2:.2f}, ln {2*math.log(max(sig(0,2.0))/min(sig(0,2.0))):.3f}; the observed ln hierarchy {tot_log:.3f}; the extra {tot_log-2*math.log(max(sig(0,2.0))/min(sig(0,2.0))):.3f} e-folds ({100*(tot_log-2*math.log(max(sig(0,2.0))/min(sig(0,2.0))))/tot_log:.1f}%) is the cancellation")
for thr in (0.29, 0.2, 0.1, 0.05):
    mx = 0
    for d in np.linspace(0, math.pi / 3, 20001):
        s = sorted(sig(d, 2.0))
        if s[0] >= thr: mx = max(mx, 2 * math.log(s[2] / s[0]))
    say(f"  largest ln(m_max/m_min) over delta with min sigma >= {thr}: {mx:.3f} (ratio {math.exp(mx):.1f}); the lepton hierarchy is {tot_log:.3f} (ratio {math.exp(tot_log):.0f})")
def lnr(d, a, b): s = sig(d, 2.0); s = sorted(s); return 2 * math.log(abs(s[b] / s[a]))
h = 1e-6
say(f"  sensitivity d ln(m_mu/m_e)/d delta, d ln(m_tau/m_e)/d delta at 2/9: {(lnr(2/9+h,0,1)-lnr(2/9-h,0,1))/(2*h):.3f}, {(lnr(2/9+h,0,2)-lnr(2/9-h,0,2))/(2*h):.3f}")
# the 2^15 hunch quantified
say(f"our hunch, in numbers: 2^15 = {2**15}; ln = {15*math.log(2):.3f}; ln(m_tau/m_e) = {math.log(PDG['tau'][0]/PDG['e'][0]):.3f}, ln(m_t/m_e) = {math.log(PDG['t'][0]/PDG['e'][0]):.3f} (log2 = {math.log2(PDG['t'][0]/PDG['e'][0]):.3f}); (3/4)^15 = {0.75**15:.5f} (1/{1/0.75**15:.1f}); (7/8)^15 = {0.875**15:.4f}")
RES["C"] = dict(rows=CROWS, chance_struct=chance_struct, n_struct=len(vals), koide_split=dict(total=tot_log, first=first, second=second))

# ---------------------------------------------------------------- D. ring of five
say("\n=== D. three adjacent places of a ring of five (guide) ===")
def sig5(delta, A, B=0.0, dp=0.0):
    return [1 + A * math.cos(delta + 2 * math.pi * n / 5) + B * math.cos(dp + 4 * math.pi * n / 5) for n in range(3)]
def Q3(s): return sum(x * x for x in s) / sum(s) ** 2
ds = np.linspace(0, 2 * math.pi / 5, 400001)
q = np.array([Q3(sig5(d, math.sqrt(2))) for d in ds])
roots = [ds[i] for i in range(len(ds) - 1) if (q[i] - 2 / 3) * (q[i + 1] - 2 / 3) < 0]
say(f"D1: B=0, A=sqrt2 (balanced on five, Q5 = 2/5): Q3 ranges over [{q.min():.4f}, {q.max():.4f}] for delta in [0, 2pi/5); Q3 = 2/3 at delta = {[round(x, 5) for x in roots]}")
DD = {"roots_Q3=2/3_A=sqrt2": roots}
for d in roots:
    s = sorted(x * x for x in sig5(d, math.sqrt(2)))
    if s[0] > 1e-12: say(f"   delta={d:.5f}: masses ratio m2/m1 = {s[1]/s[0]:.4g}, m3/m2 = {s[2]/s[1]:.4g}")
say("D2: Q3 at share-product deltas with A=sqrt2, and the A that gives Q3 = 2/3 there (quadratic), and the ratios then")
rows = []
for nm, d in (("6/25", 6 / 25), ("4/25", 4 / 25), ("56/225", 56 / 225), ("1/4", 1 / 4), ("2/9", 2 / 9), ("2/27", 2 / 27)):
    sA = Q3(sig5(d, math.sqrt(2)))
    # Q3(A) = (3 + 2A a1 + A^2 a2) / (3 + A a1)^2 with c_n = cos(d+2 pi n/5): solve 3 Q3 (..)
    c = [math.cos(d + 2 * math.pi * n / 5) for n in range(3)]
    a1 = sum(c); a2 = sum(x * x for x in c)
    # sum s^2 = 3 + 2 A a1 + A^2 a2 ; (sum s)^2 = (3 + A a1)^2 ; equation sum s^2 = 2/3 (sum s)^2
    qa = a2 - (2 / 3) * a1 * a1; qb = 2 * a1 - (2 / 3) * 6 * a1; qc = 3 - (2 / 3) * 9
    disc = qb * qb - 4 * qa * qc
    sols = []
    if disc >= 0 and abs(qa) > 1e-12: sols = [(-qb + sgn * math.sqrt(disc)) / (2 * qa) for sgn in (1, -1)]
    outs = []
    for A in sols:
        s = sorted(x * x for x in sig5(d, A))
        if s[0] > 1e-12: outs.append((round(A, 4), round(A * A, 4), round(s[1] / s[0], 3), round(s[2] / s[1], 3)))
        else: outs.append((round(A, 4), "zero mass"))
    rows.append(dict(delta=nm, Q3_at_sqrt2=sA, A_for_2_3=outs))
    say(f"   delta={nm:7s}: Q3(A=sqrt2) = {sA:.4f}; A for Q3 = 2/3 -> (A, A^2, m2/m1, m3/m2): {outs}   [leptons: {MEAS['leptons e,mu,tau'][0]:.4g}, {MEAS['leptons e,mu,tau'][2]:.4g}]")
DD["rows"] = rows
# D3: 3-ring analogue: which A^2 vs delta curve gives Q=2/3 on three -> always A^2=2; on five-adjacent a curve A(delta); lepton fit along the curve
say("D3: along the curve Q3 = 2/3 (A free, B=0) find delta where m2/m1 = measured lepton ratio, and what m3/m2 and A^2 are there (a FIT, guide)")
r1m, _, r2m, _, _ = MEAS['leptons e,mu,tau']
best = None
for d in np.linspace(0, 2 * math.pi / 5, 40001):
    c = [math.cos(d + 2 * math.pi * n / 5) for n in range(3)]
    a1 = sum(c); a2 = sum(x * x for x in c)
    qa = a2 - (2 / 3) * a1 * a1; qb = 2 * a1 - 4 * a1; qc = -3
    disc = qb * qb - 4 * qa * qc
    if disc < 0 or abs(qa) < 1e-12: continue
    for sgn in (1, -1):
        A = (-qb + sgn * math.sqrt(disc)) / (2 * qa)
        s = sorted(x * x for x in sig5(d, A))
        if s[0] < 1e-14: continue
        e = abs(math.log(s[1] / s[0] / r1m))
        if best is None or e < best[0]: best = (e, d, A, s[1] / s[0], s[2] / s[1])
say(f"   best: delta={best[1]:.5f}, A={best[2]:.4f} (A^2={best[2]**2:.4f}), m2/m1={best[3]:.5g}, m3/m2={best[4]:.5g} (measured {r2m:.5g}); a one-parameter family fits one ratio by construction, the other ratio is the test: mismatch {100*(best[4]/r2m-1):+.2f}%")
DD["lepton_fit_on_curve"] = dict(delta=best[1], A=best[2], r1=best[3], r2=best[4])

# ---------------------------------------------------------------- B2. how well do the quark fits pin delta? (errors; scale)
import random
random.seed(1870)
def fit2(r1, r2, d0, A0):
    for it in range(7):
        wd = 0.02 / 4 ** it; wA = 0.05 / 4 ** it
        dg2 = np.linspace(d0 - wd, d0 + wd, 301)[:, None]; Ag2 = np.linspace(A0 - wA, A0 + wA, 301)[None, :]
        m = mats(dg2, Ag2)
        with np.errstate(all='ignore'):
            e = (np.log(m[1] / m[0]) - math.log(r1)) ** 2 + (np.log(m[2] / m[1]) - math.log(r2)) ** 2
        e = np.where(np.isfinite(e), e, 9e9); i, j = np.unravel_index(np.argmin(e), e.shape); d0, A0 = float(dg2[i, 0]), float(Ag2[0, j])
    return d0, A0, float(e[i, j])
say("\nB2. how well the data pin the quark fits (guide): 300 draws of the masses within their PDG errors (Gaussian), refit near the solution")
B2 = {}
for tn in ("up u,c,t", "down d,s,b"):
    tr = TRIPLES[tn]; d00 = FIT[tn]['delta']; A00 = math.sqrt(FIT[tn]['A2'])
    ds_, A2s = [], []
    for _ in range(300):
        m = [random.gauss(PDG[x][0], PDG[x][1]) for x in tr]
        d_, A_, e_ = fit2(m[1] / m[0], m[2] / m[1], d00, A00)
        if e_ < 1e-8: ds_.append(d_); A2s.append(A_ * A_)
    B2[tn] = dict(delta_mean=float(np.mean(ds_)), delta_sd=float(np.std(ds_)), A2_mean=float(np.mean(A2s)), A2_sd=float(np.std(A2s)), n=len(ds_))
    say(f"  {tn}: delta = {np.mean(ds_):.5f} +- {np.std(ds_):.5f}, A^2 = {np.mean(A2s):.3f} +- {np.std(A2s):.3f} (n = {len(ds_)} converged fits)")
say("  scale check, masses FROM MEMORY (not from the service): MSbar at M_Z, roughly u 1.3 MeV, c 0.62 GeV, t 171 GeV; d 2.8 MeV, s 55 MeV, b 2.9 GeV (several per cent uncertain; only to show how far the fit moves with the scale):")
MZ = {"up": (1.3, 620.0, 171000.0), "down": (2.8, 55.0, 2900.0)}
for nm, m in MZ.items():
    tn = "up u,c,t" if nm == "up" else "down d,s,b"
    d_, A_, e_ = fit2(m[1] / m[0], m[2] / m[1], FIT[tn]['delta'], math.sqrt(FIT[tn]['A2']))
    say(f"   {nm}: ratios {m[1]/m[0]:.4g}, {m[2]/m[1]:.4g} -> local refit delta = {d_:.5f}, A^2 = {A_*A_:.3f}, residual {e_:.1e} (from memory)")
    B2["MZ_" + nm] = dict(delta=d_, A2=A_ * A_, resid=e_)
RES["B2"] = B2

RES["A"] = A_RES; RES["B"] = dict(ntest=ntest, hits=[list(map(str, h)) for h in hits], FIT=FIT, LEC=LEC, MEAS={k: list(v) for k, v in MEAS.items()}, PDG={k: list(v) for k, v in PDG.items()}); RES["D"] = DD
(D / "out.txt").write_text("\n".join(OUT) + "\n")
(D / "results.json").write_text(json.dumps(RES, indent=1, default=str))
