"""Run 1878: the day's volume (11, 20, 28) in today's terms.  See lab_notes.md.
Usage: .venv/bin/python sims/run1878/run.py pre    (exact; no measured number)
       .venv/bin/python sims/run1878/run.py post   (fetches measured masses; comparisons; nulls)
"""
import sys, json, math, itertools, collections, subprocess, random, time
sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
import numpy as np
import sympy as sp
from fractions import Fraction as F
import lib_batch9 as L

STAGE = sys.argv[1] if len(sys.argv) > 1 else "pre"
D = "<local-path>"
OUTF = open(D + "out.txt", "w" if STAGE == "pre" else "a")
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUTF.write(s + "\n"); OUTF.flush()
RES = {} if STAGE == "pre" else json.load(open(D + "results.json"))
def save():
    json.dump(RES, open(D + "results.json", "w"), indent=1, default=str)
T0 = time.time()
def tick(msg): say(f"[{time.time()-T0:7.1f}s] {msg}")

# ------------------------------------------------------------------ basics
C8 = L.C8; R = np.array(L.ROOTS, dtype=np.int64); RI = L.ROOT_INDEX; I8 = L.I8
THETA = L.THETA8; RA, RB = L.RA, L.RB
def ipv(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C8 @ r)
def inv(M): return np.rint(np.linalg.inv(M)).astype(np.int64)
def bareiss(M):
    n = len(M); M = [list(map(int, row)) for row in M]; sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0: M[k], M[i] = M[i], M[k]; sign = -sign; break
            else: return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]
def Vex(vecs):          # exact V(S) = det(C sum v v^T)
    vs = np.array(vecs, dtype=np.int64).reshape(-1, 8)
    G = vs.T @ vs
    return bareiss((C8 @ G).tolist())
MAXDEV = [0.0]
def Vseq_float(vs):     # V_k for k = 1..len(vs): exact (cumulative integer Gram, Bareiss)
    vs = np.asarray(vs, dtype=np.int64)
    G = np.cumsum(vs[:, :, None] * vs[:, None, :], axis=0)
    CG = np.einsum('ij,kjl->kil', C8, G)
    return [bareiss(CG[k].tolist()) for k in range(len(vs))]
def unimodular(lines):
    m = len(lines)
    if m < 8: return True, 0, 0
    V = np.array(lines, dtype=np.float64); it = itertools.combinations(range(m), 8)
    mx = 0; nz = 0
    while True:
        chunk = list(itertools.islice(it, 300000))
        if not chunk: break
        d = np.linalg.det(V[np.array(chunk, dtype=np.int16)]); a = np.abs(np.rint(d))
        assert np.max(np.abs(d - np.rint(d))) < 1e-6
        mx = max(mx, int(a.max())); nz += int((a > 0).sum())
        if mx > 1: return False, mx, None
    return True, mx, nz
def lines_of(vecs):
    seen = {};
    for v in vecs:
        t = tuple(int(x) for x in v); tn = tuple(-x for x in t)
        if t not in seen and tn not in seen: seen[t] = 1
    return list(seen)
UNI_CACHE = {}
def uni_check(vecs, cap=30):
    ln = lines_of(vecs)
    if len(ln) > cap: return ("not checked: %d lines" % len(ln))
    key = frozenset(ln)
    if key not in UNI_CACHE:
        ok, mx, nz = unimodular(ln); UNI_CACHE[key] = (ok, mx, nz)
    ok, mx, nz = UNI_CACHE[key]
    return ("unimodular, %d lines, %d bases" % (len(ln), nz)) if ok else ("NOT unimodular (a minor of %d), %d lines" % (mx, len(ln)))


def post():
    global RES
    cands = [tuple(c) for c in RES['task4']['cands']]
    Vc = {int(k): v for k, v in RES['task4']['Vc'].items()}
    V120 = {int(k): v for k, v in RES['task5']['V120'].items()}
    fam = collections.Counter(c[0] for c in cands)
    chain = RES['task5']['chain']
    tr_chain = list(itertools.combinations(chain, 3))
    tr_slide = [(a, a + g1, a + g1 + g2) for (g1, g2) in ((10, 9), (9, 8), (8, 7), (7, 6), (6, 5)) for a in range(8, 41)]
    say("\n=== POST: measured numbers fetched now (a guide only) ===")
    def pdg(node):
        r = subprocess.run(['curl', '-s', '-A', 'generic-client', f'https://pdgapi.lbl.gov/summaries/{node}'], capture_output=True, text=True, timeout=60)
        return json.loads(r.stdout)
    RAW = {nd: pdg(nd) for nd in ("S003M", "S004M", "S035M", "Q001M", "Q002M", "Q003M", "Q004M", "Q005M", "Q007TP")}
    MS = {}
    for nd, d in RAW.items():
        pv = d['pdg_values']
        say(nd, d.get('description'), [(p['value'], p.get('error_positive'), p.get('error_negative'), p['unit'], p.get('type')) for p in pv][:3])
        p = pv[0]; f = {'MeV': 1.0, 'GeV': 1000.0}[p['unit']]
        MS[nd] = (p['value'] * f, (p.get('error_positive') or 0) * f, (p.get('error_negative') or 0) * f)
    RES['measured'] = {k: v for k, v in MS.items()}
    me, mmu, mtau = MS['S003M'][0], MS['S004M'][0], MS['S035M'][0]
    ratio_mue = mmu / me
    target = 80 * ratio_mue
    say(f"m_mu/m_e = {ratio_mue:.6f}; target = 80 x ratio = {target:.4f} (a guide); m_tau/m_e = {mtau/me:.4f}; m_tau/m_mu = {mtau/mmu:.5f}")
    vals = np.array([c[2] for c in cands], dtype=float)
    miss = np.abs(vals - target) / target
    order_ = np.argsort(miss)
    say("best 15 candidates by relative miss:")
    for j in order_[:15]: say(f"  {miss[j]:.3e}  {cands[j][0]} {cands[j][1]} = {vals[j]:.4f}")
    for fm in sorted(fam):
        jj = [j for j in range(len(cands)) if cands[j][0] == fm]; b = min(jj, key=lambda j: miss[j])
        say(f"family {fm}: n={len(jj)} best {cands[b][1]} miss {miss[b]:.3e}")
    for th in (1e-2, 3e-3, 1e-3, 3e-4):
        say(f"candidates within {th}: {int((miss <= th).sum())} of {len(cands)}")
    obs_best = float(miss[order_[0]])
    j_x = next(j for j in range(len(cands)) if cands[j][1] == "V20-V11")
    say(f"coordinator's V20 - V11 = {vals[j_x]:.1f}: relative miss {miss[j_x]:.3e}; rank {int((miss < miss[j_x]).sum()) + 1} of {len(cands)}")
    RES['task4']['target'] = target; RES['task4']['obs_best'] = obs_best
    RES['task4']['best15'] = [(cands[j][0], cands[j][1], float(vals[j]), float(miss[j])) for j in order_[:15]]
    RES['task4']['V20-V11'] = dict(value=float(vals[j_x]), miss=float(miss[j_x]), rank=int((miss < miss[j_x]).sum()) + 1)
    # F6 was chosen with the needed shift (0.5025 per cent) known: it hits by construction (n = 199 is exactly it); the unguided list is everything else
    ung = np.array([c[0] != "F6" for c in cands]); vals_u = vals[ung]; miss_u = miss[ung]
    obs_best_u = float(miss_u.min()); ju = int(np.argmin(miss_u))
    say(f"UNGUIDED list (F6 dropped: its n = 199 was written knowing the needed shift): {int(ung.sum())} candidates; best {[c for c in cands if c[0] != 'F6'][ju][1]} miss {obs_best_u:.3e}; V20-V11 rank {int((miss_u < miss[j_x]).sum()) + 1}")
    RES['task4']['unguided_best'] = dict(name=[c for c in cands if c[0] != 'F6'][ju][1], miss=obs_best_u, n=int(ung.sum()))
    # null C: target scan
    rng = np.random.default_rng(1878)
    sv = np.sort(vals_u); NT = 200000
    tg = target * np.exp(rng.uniform(-0.03, 0.03, NT))
    pos = np.searchsorted(sv, tg); lo = sv[np.clip(pos - 1, 0, len(sv) - 1)]; hi = sv[np.clip(pos, 0, len(sv) - 1)]
    bestm = np.minimum(np.abs(lo - tg), np.abs(hi - tg)) / tg
    pC = float((bestm <= obs_best_u).mean()); pCx = float((bestm <= miss[j_x]).mean())
    say(f"null C (targets within +-3% of the real one, {NT} draws, the UNGUIDED candidate list): P(best miss <= observed best {obs_best_u:.2e}) = {pC:.4f}; P(<= V20-V11's {miss[j_x]:.2e}) = {pCx:.4f}")
    RES['task4']['nullC'] = dict(p_best=pC, p_V20_V11=pCx)
    # nulls A, B on the families F1, F2, F6 (recomputable)
    def fam_best(Vd, tgt):
        v20 = Vd[20]; out = []
        for k in range(1, 31):
            if k != 20: out += [v20 - Vd[k], v20 + Vd[k]]
        o = np.array(out); return float(np.min(np.abs(o - tgt)) / tgt), len(out)
    real_fb, nfam = fam_best({k: float(Vc[k]) for k in range(1, 31)}, target)
    say(f"observed best of the recomputable unguided families (F1+F2, {nfam} candidates): {real_fb:.3e}")
    def nullA(sig, N=20000):
        res = []; cond = []
        for _ in range(N):
            Vd = {k: (float(Vc[k]) * math.exp(sig * rng.standard_normal()) if k >= 9 else float(Vc[k])) for k in range(1, 31)}
            tg_ = Vd[11] * ratio_mue
            b, _n = fam_best(Vd, tg_); res.append(b)
            if abs(Vd[20] / tg_ - 1) <= 0.01: cond.append(b)
        res = np.array(res); cond = np.array(cond)
        return float((res <= real_fb).mean()), (float((cond <= real_fb).mean()) if len(cond) else None), len(cond)
    for sig in (0.05, 0.10):
        pa, pc, nc = nullA(sig, 4000)
        say(f"null A jitter sigma={sig}: P(best <= observed) = {pa:.4f}; conditioned on |V20'/target' - 1| <= 1% ({nc} of 4000): {pc}")
        RES['task4'][f'nullA_{sig}'] = dict(p=pa, p_cond=pc, n_cond=nc)
    # null B: random smooth degree-8 products of linear factors, conditioned on a middle within 1% of the ratio
    def nullB(NCH=10, N=400000):
        res = []; tot = 0; npos = 0; nsel = 0
        ks = np.arange(1, 31, dtype=float)
        for _ in range(NCH):
            a = rng.integers(-8, 9, size=(N, 8)); a = a[a.sum(axis=1) == 0]; tot += len(a)
            Vs = np.prod(ks[None, :, None] - a[:, None, :], axis=2) / 1265625.0
            ok = np.all(Vs[:, 8:] > 0, axis=1); Vs = Vs[ok]; npos += int(ok.sum())
            r = Vs[:, 19] / Vs[:, 10] / ratio_mue; sel = np.abs(r - 1) <= 0.01; nsel += int(sel.sum())
            for Vrow in Vs[sel]:
                Vd = {k: float(Vrow[k - 1]) for k in range(1, 31)}
                b, _ = fam_best(Vd, Vd[11] * ratio_mue); res.append(b)
        res = np.array(res)
        return tot, npos, nsel, (float((res <= real_fb).mean()) if len(res) else None)
    nb = nullB()
    say(f"null B (random smooth degree 8, roots in [-8,8] summing to 0; {nb[0]} root sets with sum 0, {nb[1]} positive, {nb[2]} with the middle within 1% of the ratio): P(best <= observed) = {nb[3]}")
    RES['task4']['nullB'] = dict(n_sets=nb[0], n_pos=nb[1], n_cond=nb[2], p=nb[3])
    save()

    # ------------------------------------------------------------------ task 5 post
    say("\n=== TASK 5: quarks (guide only) ===")
    def ratios_of(nodes):
        m = [MS[n] for n in nodes]; m.sort(key=lambda t: t[0])
        lo, mid, hi = m
        r1 = mid[0] / lo[0]; r2 = hi[0] / mid[0]
        def rel(t): return max(t[1], t[2]) / t[0]
        s1 = max(1e-3, math.sqrt(rel(lo) ** 2 + rel(mid) ** 2)); s2 = max(1e-3, math.sqrt(rel(mid) ** 2 + rel(hi) ** 2))
        return r1, r2, s1, s2
    KINDS = {"lepton": ("S003M", "S004M", "S035M"), "up": ("Q002M", "Q004M", "Q007TP"), "down": ("Q001M", "Q003M", "Q005M")}
    for nd_, key_ in (("Q002M", "u-QUARK"), ("Q001M", "d-QUARK"), ("Q003M", "s-QUARK"), ("Q004M", "c-QUARK"), ("Q005M", "b-QUARK")): assert key_ in RAW[nd_]["description"], (nd_, RAW[nd_]["description"])
    QR = {}
    for kn, nodes in KINDS.items():
        r1, r2, s1, s2 = ratios_of(nodes); QR[kn] = (r1, r2, s1, s2)
        say(f"{kn}: mid/low = {r1:.4f} (+-{s1*100:.1f}%), high/mid = {r2:.4f} (+-{s2*100:.1f}%), high/low = {r1*r2:.2f}")
    RES['task5']['ratios'] = {k: v for k, v in QR.items()}
    say('lepton (11,20,28) relative misses: mid/low %.4f, high/mid %.4f' % (V120[20] / V120[11] / QR['lepton'][0] - 1, V120[28] / V120[20] / QR['lepton'][1] - 1))
    def score(kn, k1, k2, k3):
        r1, r2, s1, s2 = QR[kn]; m1 = V120[k2] / V120[k1]; m2 = V120[k3] / V120[k2]
        d1 = abs(math.log(m1 / r1)) / max(s1, 1e-12); d2 = abs(math.log(m2 / r2)) / max(s2, 1e-12)
        return max(d1, d2), m1, m2
    for title, trs in (("chain (20 triples)", tr_chain), ("sliding (165 triples)", tr_slide)):
        for kn in KINDS:
            sc = sorted(((score(kn, *t)[0], t) for t in trs if V120[t[0]] > 0))
            nin = sum(1 for s, t in sc if s <= 1)
            say(f"{title} vs {kn}: within one error unit on both ratios: {nin}; nearest 3: {[(round(s,2), t) for s, t in sc[:3]]}")
            RES['task5'][f"{title}|{kn}"] = dict(n_within=nin, nearest=[(s, t) for s, t in sc[:5]])
    # all triples scan up to 120
    ks = np.arange(9, 121); Vv = np.array([float(V120[k]) for k in ks])
    lnV = np.log(Vv)
    for kn in KINDS:
        r1, r2, s1, s2 = QR[kn]
        I, J, K = np.meshgrid(np.arange(len(ks)), np.arange(len(ks)), np.arange(len(ks)), indexing='ij')
        m = (I < J) & (J < K)
        d1 = np.abs((lnV[J] - lnV[I]) - math.log(r1)) / s1; d2 = np.abs((lnV[K] - lnV[J]) - math.log(r2)) / s2
        sc = np.maximum(d1, d2)[m]; trip = np.stack([ks[I[m]], ks[J[m]], ks[K[m]]], axis=1)
        o = np.argsort(sc)
        nin = int((sc <= 1).sum())
        say(f"{kn}: of {len(sc)} triples (k in 9..120), within one error unit on both ratios: {nin} ({100*nin/len(sc):.2f}%); nearest five: {[(round(float(sc[j]),3), tuple(int(x) for x in trip[j])) for j in o[:5]]}")
        RES['task5'][f"scan|{kn}"] = dict(n=len(sc), n_within=nin, nearest=[(float(sc[j]), [int(x) for x in trip[j]]) for j in o[:10]])
        if kn == "lepton":
            r1l, r2l = r1, r2
            say("   lepton triple (11,20,28) score:", score("lepton", 11, 20, 28))
        else:
            sel = [(float(sc[j]), [int(x) for x in trip[j]]) for j in o[:5]]
            for s_, t in sel:
                say(f"   {kn} nearest {t}: gaps ({t[1]-t[0]}, {t[2]-t[1]}), shift from (11,20,28) = {t[0]-11}")
    # ---- extras (written after the first post run; flagged as such in the notes) ----
    say("\n=== EXTRA (after the fact, run once): lepton-ratio triples in the tick's own sequences; chance level of the quark scan ===")
    r_mue = ratio_mue; r_taue = mtau / me
    def triple_hits(seq, tol=0.01):
        ks = [k for k in range(1, len(seq) + 1) if seq[k - 1] > 0]
        if len(ks) < 3: return []
        lv = np.log(np.array([float(seq[k - 1]) for k in ks])); n = len(ks)
        I, J, K = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing='ij'); m = (I < J) & (J < K)
        a = np.abs(np.exp(lv[J] - lv[I]) / r_mue - 1) <= tol; b = np.abs(np.exp(lv[K] - lv[I]) / r_taue - 1) <= tol
        sel = m & a & b
        return [(ks[i], ks[j], ks[k]) for i, j, k in zip(I[sel], J[sel], K[sel])]
    # W ring (the thirty Q roots) to k = 120, exact
    a0 = next(i for i in range(240) if RA['labels'][i]['kind'] == 'Q')
    pw = [np.eye(8, dtype=np.int64)]
    for _ in range(119): pw.append(L.W_MAT @ pw[-1])
    vsW = np.array([pw[j] @ np.array(L.ROOTS[a0]) for j in range(120)])
    G = np.cumsum(vsW[:, :, None] * vsW[:, None, :], axis=0); CGm = np.einsum('ij,kjl->kil', L.C8, G)
    VW = [bareiss(CGm[k].tolist()) for k in range(120)]
    hW = triple_hits(VW)
    say("W's thirty-ring sequence, k <= 120: V_11, V_20, V_28 =", VW[10], VW[19], VW[27], "; triples within 1% of mu/e and tau/e:", hW, f"ratios of (11,20,28): {VW[19]/VW[10]:.2f}, {VW[27]/VW[10]:.1f}")
    nh = 0; hl = []
    for key, d in RES['task2']['unions'].items():
        h = triple_hits(d['seq'])
        if h: nh += len(h); hl.append((key, h[:3]))
    say(f"189 union sequences (k <= 60): triples within 1% of the two lepton ratios: {nh} in {len(hl)} sequences: {hl[:12]}")
    hC = triple_hits([Vc[k] for k in range(1, 61)]); say("control, c's own sequence k <= 60:", hC)
    RES['task2']['lepton_triples'] = dict(W_ring=hW, union_hits=nh, union_seqs=hl[:20], control=hC)
    # quark null: shifted targets
    ks_ = np.arange(9, 121); lv_ = np.log(np.array([float(V120[k]) for k in ks_]))
    I, J, K = np.meshgrid(np.arange(len(ks_)), np.arange(len(ks_)), np.arange(len(ks_)), indexing='ij'); m = (I < J) & (J < K)
    d12 = (lv_[J] - lv_[I])[m]; d23 = (lv_[K] - lv_[J])[m]
    for kn in ("up", "down"):
        r1, r2, s1, s2 = QR[kn]; cnt = []
        for f1 in np.exp(np.linspace(math.log(0.7), math.log(1.4), 15)):
            for f2 in np.exp(np.linspace(math.log(0.7), math.log(1.4), 15)):
                cnt.append(int(((np.abs(d12 - math.log(r1 * f1)) <= s1) & (np.abs(d23 - math.log(r2 * f2)) <= s2)).sum()))
        cnt = np.array(cnt); real = RES['task5'][f"scan|{kn}"]['n_within']
        say(f"quark null ({kn}): triples within one error unit for 225 targets scaled 0.7 to 1.4: mean {cnt.mean():.2f}, median {np.median(cnt):.0f}; real target {real}; fraction of null targets with >= real: {(cnt >= real).mean():.3f}")
        RES['task5'][f"nullgrid|{kn}"] = dict(mean=float(cnt.mean()), real=real, frac=float((cnt >= real).mean()))
    save(); tick("post done")


if STAGE == 'post':
    post(); sys.exit(0)

# ------------------------------------------------------------------ the elements
Wm = L.W_MAT; H0 = L.H0_MAT
def word(ws):          # first -> last, node 0 = reflection in theta7 (padded) for E7
    M = I8.copy()
    for k in ws: M = refl8(k) @ M
    return M
def refl8(k):
    if k == 0: return refl(np.array([2, 2, 3, 4, 3, 2, 1, 0]))
    return L.refl8_simple(k)
W7 = word([4, 2, 3, 5, 1, 6, 7, 0])
def classprod(ns):
    M = I8.copy()
    for k in ns: M = L.refl8_simple(k) @ M
    return M
sA = classprod([1, 4, 6, 8]); sB = classprod([2, 3, 5, 7])
C_AB = sB @ sA; C_BA = sA @ sB; C_OUT = L.C8_OUT
def order(M):
    P = M.copy()
    for k in range(1, 200):
        if (P == I8).all(): return k
        P = M @ P
for nm, M in (("W", Wm), ("H0", H0), ("W7", W7), ("c_out", C_OUT), ("c_AB", C_AB), ("c_BA", C_BA)):
    say(nm, "order", order(M), "M^15 = -1:", bool((np.linalg.matrix_power(M, 15) == -I8).all()))
TURNS = {"W": Wm, "W^-1": inv(Wm), "H0": H0, "H0^-1": inv(H0), "W7": W7, "W7^-1": inv(W7), "c_AB": C_AB}
CS = {"c_AB": C_AB, "c_BA": C_BA, "c_out": C_OUT}
def perm(M): return [RI[tuple(int(x) for x in (M @ r))] for r in R]
def rings_of(p):
    seen = set(); out = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while p[o[-1]] != i: o.append(p[o[-1]])
        seen |= set(o); out.append(o)
    return out
PERM = {n: perm(M) for n, M in TURNS.items()}
RINGS = {n: rings_of(p) for n, p in PERM.items()}
RINGID = {n: {i: ri for ri, o in enumerate(rs) for i in o} for n, rs in RINGS.items()}
for n in TURNS: say(f"rings of {n}: {len(RINGS[n])}, lengths", sorted(collections.Counter(len(o) for o in RINGS[n]).items()))
KNOWN = [0, 0, 0, 0, 0, 0, 0, 1, 7, 33, 80, 192, 432, 945, 2025, 3105, 4752, 7260, 11000, 16625, 24375, 35485, 51352, 74304, 106496, 147200, 203136, 278208, 380160, 518400]

# ================================================================== TASK 1
say("\n=== TASK 1: the orbit rho_k = c^k theta in today's terms ===")
def orbit(M, a, n):
    out = [np.array(a, dtype=np.int64)]
    for _ in range(n - 1): out.append(M @ out[-1])
    return out
GAIN = lambda i: ipv(Wm @ R[i], THETA)
FV = lambda i: ipv(R[i], L.B_A)
def labels_of(i):
    a = RA['labels'][i]; b = RB['labels'][i]
    tl = a['tl']
    if a['kind'] in ('Q', 'Qbar', 'u^c', 'ubar(u)', 'e^c', 'ebar'): pl = "p%d" % tl[1]
    elif a['kind'] in ('d^c', 'dbar', 'L', 'Lbar'): pl = "p%d%d" % tuple(tl[1])
    elif a['kind'] == 'nu^c/singlet': pl = "s%d%d" % (tl[1], tl[2])
    else: pl = "-"
    cls = 'matter' if b['cls'].startswith('matter') else b['cls']
    return collections.OrderedDict([
        ("kindA", a['kind']), ("placeA", pl), ("colA", a['col']), ("wkA", a['wk']), ("T3A", str(a['T3'])), ("YA", str(a['Y'])),
        ("QA", str(a['Q'])), ("fA", a['f']), ("g", GAIN(i)), ("ringW", RINGID["W"][i]), ("ringWlen", len(RINGS["W"][RINGID["W"][i]])),
        ("ringHlen", len(RINGS["H0"][RINGID["H0"][i]])), ("clsB", cls), ("copyB", abs(b['copy']) if b['copy'] else 0),
        ("copyBsigned", b['copy'] or 0), ("nameB", b['name'] or "-"), ("YB", str(b['Y'])), ("T3B", str(b['T3'])), ("QB", str(b['Q'])),
        ("BLB", str(b['BL'])), ("hB", b['h']), ("colwB", str(b['col_w']))])
LABNAMES = list(labels_of(0).keys()); assert len(LABNAMES) == 22
RES['task1'] = {}
blocks = {"B1(0..10)": range(0, 11), "B2(11..19)": range(11, 20), "B3(20..27)": range(20, 28)}
GAPS = [(a, b, c) for a in range(6, 13) for b in range(6, 13) for c in range(6, 13)]
assert len(GAPS) == 343
for cn, cM in CS.items():
    orb = orbit(cM, THETA, 30)
    idx = [RI[tuple(int(x) for x in v)] for v in orb]
    assert len(set(idx)) == 30 and (cM @ orb[-1] == orb[0]).all()
    vs = Vseq_float(np.array(orb + orb[:15]))   # first 45 for check
    assert vs[:30] == KNOWN, (cn, vs[:30])
    lines = lines_of(orb); ok, mx, nz = unimodular(lines)
    say(f"\n--- {cn}: V_k k=1..30 equals the known sequence; 15 lines unimodular: {ok} (max minor {mx}, {nz} bases)")
    labs = [labels_of(i) for i in idx]
    say("k | kindA place col wk T3 Y | f g | ringWlen ringHlen | clsB copy name")
    for k in range(30):
        l = labs[k]
        say(f"{k:2d} | {l['kindA']:>12} {l['placeA']:>4} {l['colA']:>3} {l['wkA']} {l['T3A']:>5} {l['YA']:>5} | {l['fA']:>3} {l['g']:>2} | {l['ringWlen']:>2} {l['ringHlen']:>2} | {l['clsB'][:18]:>18} {l['copyBsigned']:>2} {l['nameB']}")
    R1 = {}
    # (i) blocks
    for bn, rg in blocks.items():
        const = []; nd = {}
        for fn in LABNAMES:
            vals = [labs[k][fn] for k in rg]; nd[fn] = len(set(vals))
            if len(set(vals)) == 1: const.append((fn, vals[0]))
        R1[bn] = dict(n=len(rg), constant=const, distinct=nd,
                      kindsA=dict(collections.Counter(labs[k]['kindA'] for k in rg)), placesA=dict(collections.Counter(labs[k]['placeA'] for k in rg)),
                      copies=dict(collections.Counter(labs[k]['copyB'] for k in rg)))
        say(f"{bn}: n={len(rg)} constant label functions: {const}")
        say(f"    kindsA {R1[bn]['kindsA']}  copiesB {R1[bn]['copies']}")
        say(f"    placesA {R1[bn]['placesA']}")
    # (ii) rule R*: translate of {0, a, a+b, a+b+c}
    classes = {fn: collections.defaultdict(set) for fn in LABNAMES}
    for k in range(30):
        for fn in LABNAMES: classes[fn][labs[k][fn]].add(k)
    hits = {}; hits_strong = {}
    for g3 in GAPS:
        offs = [0, g3[0], g3[0] + g3[1], g3[0] + g3[1] + g3[2]]
        n_cls = 0; n_cls_shift = 0; strong = 0
        for fn in LABNAMES:
            for val, P in classes[fn].items():
                if len(P) < 4: continue
                ss = [s for s in range(30) if all(((s + o) % 30) in P for o in offs)]
                if ss: n_cls += 1; n_cls_shift += len(ss)
                # strong: consecutive returns (the class has no member strictly between the offsets)
                for s in ss:
                    pts = [(s + o) % 30 for o in offs]
                    between = [p for p in P if any(((p - pts[j]) % 30) in range(1, (offs[j + 1] - offs[j])) for j in range(3))]
                    if not between: strong += 1
        hits[g3] = (n_cls, n_cls_shift); hits_strong[g3] = strong
    ref = hits[(10, 9, 8)]
    rank = sorted(hits.values(), reverse=True).index(ref) + 1
    top = sorted(hits.items(), key=lambda kv: -kv[1][1])[:8]
    say(f"R*: (10,9,8) hits (classes, class-shifts) = {ref}; rank by class-shifts among 343 triples = {sorted(hits.values(), key=lambda v: -v[1]).index(ref)+1}; strong (consecutive-return) count {hits_strong[(10,9,8)]}; "
        f"triples with strong>0: {sum(1 for v in hits_strong.values() if v>0)} of 343; top by class-shifts {top}")
    # which classes carry (10,9,8)
    carry = []
    offs = [0, 10, 19, 27]
    for fn in LABNAMES:
        for val, P in classes[fn].items():
            if len(P) >= 4:
                ss = [s for s in range(30) if all(((s + o) % 30) in P for o in offs)]
                if ss: carry.append((fn, val, len(P), ss))
    say("classes containing a translate of {0,10,19,27}:", carry[:30], "... total", len(carry))
    # trivial functions excluded count: classes of size >= 20
    R1['Rstar'] = dict(ref=ref, rank_shifts=sorted(hits.values(), key=lambda v: -v[1]).index(ref) + 1, strong=hits_strong[(10, 9, 8)],
                       carry=[(a, str(b), c, d) for a, b, c, d in carry], n_triples_strong=sum(1 for v in hits_strong.values() if v > 0))
    # same test at s=0 only (rho_0 itself) for the exact windows: {0,10,19,27} and {10,19,27}
    s0 = [(fn, str(val)) for fn in LABNAMES for val, P in classes[fn].items() if {0, 10, 19, 27} <= P]
    s1 = [(fn, str(val)) for fn in LABNAMES for val, P in classes[fn].items() if {10, 19, 27} <= P]
    say("labels shared by rho_0, rho_10, rho_19, rho_27:", s0, "| by rho_10, rho_19, rho_27 only:", s1)
    R1['shared_0_10_19_27'] = s0; R1['shared_10_19_27'] = s1
    # first returns
    for fn in ("kindA", "placeA", "copyB", "clsB", "nameB", "colA", "ringWlen"):
        fr = collections.Counter()
        for p in range(30):
            d = next((d for d in range(1, 31) if labs[(p + d) % 30][fn] == labs[p][fn]), 30); fr[d] += 1
        d0 = next(d for d in range(1, 31) if labs[d % 30][fn] == labs[0][fn])
        d10 = next(d for d in range(1, 31) if labs[(10 + d) % 30][fn] == labs[10][fn])
        d19 = next(d for d in range(1, 31) if labs[(19 + d) % 30][fn] == labs[19][fn])
        say(f"first-return gaps ({fn}): histogram {dict(sorted(fr.items()))}; from rho_0 {d0}, rho_10 {d10}, rho_19 {d19}")
        R1.setdefault('first_return', {})[fn] = dict(hist=dict(fr), d0=d0, d10=d10, d19=d19)
    RES['task1'][cn] = R1
    # W-rings of the thirty
    say("ring lengths of the 30 vectors under W:", dict(collections.Counter(l['ringWlen'] for l in labs)), " under H0:", dict(collections.Counter(l['ringHlen'] for l in labs)))
    say("g sequence:", [l['g'] for l in labs]); say("f sequence:", [l['fA'] for l in labs])
tick("task 1 done"); save()

# ================================================================== TASK 3 (c's class polynomials) -- before task 2 since cheap
say("\n=== TASK 3: class polynomials of V_k (c_AB) ===")
orbc = orbit(C_AB, THETA, 30)
VC = {}   # exact V_k for k up to 175 from the 15 lines + multiplicity: G_k = n A + B_r
lines15 = np.array([orbc[j] for j in range(15)], dtype=np.int64)
def Vk_c(k):
    n, r = divmod(k, 15)
    idxs = [j % 15 for j in range(k)]
    vs = lines15[idxs]
    return Vex(vs)
VC[0] = 0
for k in range(1, 176): VC[k] = Vk_c(k)
assert [VC[k] for k in range(1, 31)] == KNOWN
n_, k_ = sp.symbols("n k")
POLY = {}
for r in range(15):
    pts = [(n, VC[15 * n + r]) for n in range(0, 11) if 15 * n + r <= 175]
    p = sp.expand(sp.interpolate(pts[:9], n_))
    assert all(p.subs(n_, a) == b for a, b in pts), ("interp check", r)
    POLY[r] = p
def sides(p):
    c, fl = sp.factor_list(p)
    return c, [(f, m) for f, m in fl]
tab3 = {}
for r in range(15):
    c, fl = sides(POLY[r])
    split = all(sp.degree(f, n_) == 1 for f, m in fl)
    pk = sp.factor(POLY[r].subs(n_, (k_ - r) / 15))
    tab3[r] = dict(factor_n=str(sp.factor(POLY[r])), factor_k=str(pk), split=split,
                   sides=[(str(sp.Rational(sp.Poly(f, n_).all_coeffs()[1], sp.Poly(f, n_).all_coeffs()[0])), m) if sp.degree(f, n_) == 1 else (str(f), m) for f, m in fl],
                   V0=int(POLY[r].subs(n_, 0)), V1=int(POLY[r].subs(n_, 1)), V2=int(POLY[r].subs(n_, 2)))
    say(f"r={r:2d} split={split!s:5} P_r(n)= {tab3[r]['factor_n']}")
RES['task3'] = dict(classes=tab3)
say("split classes:", [r for r in range(15) if tab3[r]['split']], " non-split:", [r for r in range(15) if not tab3[r]['split']])
xs = [1, 3, 5, 6, 7, 8, 9, 10, 12, 18, 24, 30, 42]
STRUCT = {30, 60, 80, 120, 126, 114, 240, 248, 720, 2025, 6435, 16625, 278208, 518400, 1711}
vals = []
for r in range(15):
    for x in xs:
        vn = int(POLY[r].subs(n_, x)); vk = POLY[r].subs(n_, sp.Rational(x - r, 15))
        vals.append((r, x, "n", vn)); vals.append((r, x, "k", vk))
hit = [(r, x, mode, v) for r, x, mode, v in vals if v in STRUCT]
say("evaluations", len(vals), "hits of the structural integers S*:", [(r, x, m, str(v)) for r, x, m, v in hit])
allv = [v for _, _, _, v in vals if v > 0]
# expected hits by density: for each structural integer s, number of evaluations with |ln v - ln s| < 1/(2s) ... crude: fraction of evaluations in a log-window of relative width 1/s
exp_hits = sum(1.0 / math.log(max(allv) / min(allv)) * (1.0 / s) * len(allv) for s in STRUCT)
say("crude expected hits by log-density:", round(exp_hits, 3))
RES['task3']['value_hits'] = [(r, x, m, str(v)) for r, x, m, v in hit]; RES['task3']['expected_hits'] = exp_hits
RES['task3']['table_vals'] = {f"r{r}": {f"{m}{x}": str(v) for rr, x, m, v in vals if rr == r} for r in range(15)}
# rules
Ex = {1, 7, 11, 13, 17, 19, 23, 29}; De = {2, 8, 12, 14, 18, 20, 24, 30}
SETS = {"Ex": Ex, "De": De, "ExuDe": Ex | De, "Ex+1": {x + 1 for x in Ex}, "Ex-1": {x - 1 for x in Ex}, "De+1": {x + 1 for x in De},
        "De-1": {x - 1 for x in De}, "30-De": {30 - x for x in De}, "Div30": {1, 2, 3, 5, 6, 10, 15, 30}}
rules = []
for sn, S in SETS.items():
    for mp, f in (("k", lambda k: k), ("k mod 15", lambda k: k % 15), ("k mod 30", lambda k: k % 30)):
        picked_ks = [kk for kk in range(1, 31) if f(kk) in S]
        three = all(f(kk) in S for kk in (11, 20, 28)); part = [kk for kk in (11, 20, 28) if f(kk) in S]
        rules.append(dict(rule=f"{sn} / {mp}", picks_all_three=three, which=part, n_windows_picked=len(picked_ks)))
assert len(rules) == 27
for ru in rules: say(f"rule {ru['rule']:>16}: contains {ru['which']}  all three: {ru['picks_all_three']}  windows k<=30 picked: {ru['n_windows_picked']}")
# class-level: r = 5, 11, 13 against exponents/degrees mod 15 and split / mirror
rr = {"Ex mod 15": {x % 15 for x in Ex}, "De mod 15": {x % 15 for x in De}, "ExuDe mod 15": {x % 15 for x in Ex | De}, "split": {r for r in range(15) if tab3[r]['split']}}
for nm, S in rr.items():
    say(f"class rule {nm}: set {sorted(S)} contains r=5,11,13: {[r for r in (5, 11, 13) if r in S]}; picks {len(S)} of 15 classes")
mir = {r for r in range(15) if r in rr["split"] and (15 - r) in rr["split"]}
say("mirror rule (r and 15-r both split):", sorted(mir))
RES['task3']['rules'] = rules; RES['task3']['class_rules'] = {k: sorted(v) for k, v in rr.items()}
say("the three picked classes r=5,11,13: sides", {r: tab3[r]['sides'] for r in (5, 11, 13)})
tick("task 3 done"); save()

# ================================================================== TASK 2
say("\n=== TASK 2: the same count for the tick's turns ===")
NMAX = 60
gammaidx = next(i for i in range(240) if (refl(R[i]) == np.linalg.matrix_power(Wm, 15)).all())
gamma_root = R[gammaidx] if R[gammaidx].sum() > 0 else -R[gammaidx]
NAMED = {"theta": RI[tuple(THETA)], "gamma'": RI[tuple(int(x) for x in gamma_root)], "alpha_4": RI[tuple(int(x) for x in I8[3])]}
for K in ("Q", "u^c", "d^c", "L", "e^c"): NAMED["first " + K] = next(i for i in range(240) if RA['labels'][i]['kind'] == K)
say("named starts:", NAMED, "gamma'", gamma_root.tolist())
SEQ = {}      # (turn, start) -> list of V_k k=1..NMAX
ORB = {}
for tn, M in TURNS.items():
    pw = [I8]
    for _ in range(NMAX - 1): pw.append(M @ pw[-1])
    pw = np.array(pw)       # (NMAX,8,8)
    for a in range(240):
        vs = pw @ R[a]          # (NMAX, 8)
        ORB[(tn, a)] = vs
        SEQ[(tn, a)] = Vseq_float(vs)
RES['task2'] = {'rings': {}, 'named': {}, 'unions': {}}
UNI = {}
for tn in TURNS:
    say(f"\n--- turn {tn}: rings (length, rank, first nonzero k, V at k=L, V_30, start-dependence, unimodularity)")
    rows = []
    for ri, ring in enumerate(RINGS[tn]):
        Lr = len(ring); rep = min(ring)
        vecs = np.array([R[i] for i in ring]); rk = int(np.linalg.matrix_rank(vecs.astype(float)))
        seqs = {tuple(SEQ[(tn, a)][:60]) for a in ring}
        s = SEQ[(tn, rep)]
        first = next((k for k in range(1, NMAX + 1) if s[k - 1] > 0), None)
        dep = len({tuple(SEQ[(tn, a)][:min(Lr, 60)]) for a in ring})
        uni = uni_check(vecs) if (rk == 8 and Lr >= 8 and tn in ("W", "H0", "W7", "c_AB")) else "-"
        kinds = dict(collections.Counter(RA['labels'][i]['kind'] for i in ring))
        rows.append(dict(ring=ri, L=Lr, rank=rk, first=first, V_L=s[Lr - 1] if Lr <= NMAX else None, V30=s[29], V60=s[59], ndistinct_seq=len(seqs), dep_in_first_L=dep, uni=uni, kinds=kinds))
        say(f"ring {ri:2d} L={Lr:2d} rank={rk} first>0 at k={first} V_L={rows[-1]['V_L']} V30={s[29]} V60={s[59]} #seq_over_starts={len(seqs)} (first L: {dep}) {uni} kindsA={kinds}")
        if rk == 8: UNI[(tn, ri)] = uni
    RES['task2']['rings'][tn] = rows
tick("rings table done"); save()
# named starts
say("\n--- named starts (V_k, k = 1..30) ---")
for nm, a in NAMED.items():
    for tn in TURNS:
        s = SEQ[(tn, a)]; Lr = len(RINGS[tn][RINGID[tn][a]])
        first = next((k for k in range(1, NMAX + 1) if s[k - 1] > 0), None)
        say(f"{nm:>10} {tn:>6} ring L={Lr:2d} first>0 k={first} V_11={s[10]} V_20={s[19]} V_28={s[27]} V_30={s[29]}  seq8..30={s[7:30]}")
        RES['task2']['named'][f"{nm}|{tn}"] = dict(L=Lr, first=first, V11=s[10], V20=s[19], V28=s[27], V30=s[29], seq=s[:30])
# lepton-like ratios in the tick's sequences: any ring/start with V_20/V_11 and V_28/V_11 near the guides? (guides fixed numbers 206.768, 3477.2: GUIDE; no fetch needed, used in post)
# (b) polynomial forms for forward turns W, H0, W7, rank-8 rings
say("\n--- (b) class polynomials of rings (start = lowest index) for W, H0, W7 (rank-8 rings of length >= 8) ---")
PF = {}
for tn in ("W", "H0", "W7"):
    PF[tn] = []
    for ri, ring in enumerate(RINGS[tn]):
        Lr = len(ring)
        vecs = np.array([R[i] for i in ring]); rk = int(np.linalg.matrix_rank(vecs.astype(float)))
        if rk < 8: continue
        rep = min(ring); vs = np.array([R[i] for i in (lambda o, s: o[o.index(s):] + o[:o.index(s)])(ring, rep)])
        A = vs.T @ vs; ncl = 0; nsplit = 0; forms = []
        for r in range(Lr):
            B = vs[:r].T @ vs[:r] if r > 0 else np.zeros((8, 8), dtype=np.int64)
            pts = [(nn, bareiss((C8 @ (nn * A + B)).tolist())) for nn in range(0, 10)]
            p = sp.expand(sp.interpolate(pts[:9], n_)); ok = (p.subs(n_, 9) == pts[9][1])
            c, fl = sides(p) if p != 0 else (0, [])
            split = bool(fl) and all(sp.degree(f, n_) == 1 for f, m in fl)
            ncl += 1; nsplit += int(split)
            forms.append(dict(r=r, ok=bool(ok), split=split, V_L_plus_r=pts[1][1], f=str(sp.factor(p))))
        PF[tn].append(dict(ring=ri, L=Lr, ncl=ncl, nsplit=nsplit, forms=forms))
        say(f"{tn} ring {ri} L={Lr}: {nsplit} of {ncl} classes split; poly check ok: {all(f['ok'] for f in forms)}; V_L = {forms[0]['V_L_plus_r']}; r=1 form: {forms[1]['f'] if Lr > 1 else ''}")
RES['task2']['polyforms'] = PF
tick("polynomial forms done"); save()
# (d) unions
say("\n--- (d) unions of rings by particle (time-major) ---")
def A_set(kind, place=None, pair=None, t3=None):
    out = []
    for i in range(240):
        l = RA['labels'][i]
        if l['kind'] != kind: continue
        if place is not None and l['tl'][1] != place: continue
        if pair is not None and tuple(l['tl'][1]) != pair: continue
        if t3 is not None and l['T3'] != t3: continue
        out.append(i)
    return out
UN = collections.OrderedDict()
UN["U1 Q(p0)"] = A_set('Q', place=0); UN["U2 Q up(p0)"] = A_set('Q', place=0, t3=F(1, 2)); UN["U3 Q down(p0)"] = A_set('Q', place=0, t3=F(-1, 2))
UN["U4 u^c(p0)"] = A_set('u^c', place=0); UN["U5 d^c(01)"] = A_set('d^c', pair=(0, 1)); UN["U6 L(01)"] = A_set('L', pair=(0, 1)); UN["U7 e^c(p0)"] = A_set('e^c', place=0)
UN["U8 ten(p0)"] = sorted(UN["U1 Q(p0)"] + UN["U4 u^c(p0)"] + UN["U7 e^c(p0)"]); UN["U9 five-bar(01)"] = sorted(UN["U5 d^c(01)"] + UN["U6 L(01)"])
UN["U10 Qup+u^c(p0)"] = sorted(UN["U2 Q up(p0)"] + UN["U4 u^c(p0)"]); UN["U11 L+e^c"] = sorted(UN["U6 L(01)"] + UN["U7 e^c(p0)"])
for a in (1, 2, 3, 4):
    mat = [i for i in range(240) if RB['labels'][i]['copy'] == a]
    UN[f"UB{a} sixteen"] = mat
    UN[f"UB{a} leptons"] = [i for i in mat if RB['labels'][i]['name'] in ('nu', 'e', 'e^c', 'nu^c')]
    UN[f"UB{a} up"] = [i for i in mat if RB['labels'][i]['name'] in ('u', 'u^c')]
    UN[f"UB{a} down"] = [i for i in mat if RB['labels'][i]['name'] in ('d', 'd^c')]
sizes = {k: len(v) for k, v in UN.items()}
say("union sizes:", sizes); assert len(UN) == 27, len(UN)
for un, gens in UN.items():
    gens = sorted(gens)
    for tn, M in TURNS.items():
        pw = [I8]
        for _ in range(NMAX): pw.append(M @ pw[-1])
        vs = []
        t = 0
        while len(vs) < NMAX:
            for g in gens:
                if len(vs) < NMAX: vs.append(pw[t] @ R[g])
            t += 1
        s = Vseq_float(np.array(vs))
        first = next((k for k in range(1, NMAX + 1) if s[k - 1] > 0), None)
        uni = uni_check(vs) if tn in ("W", "H0", "W7") else "-"
        RES['task2']['unions'][f"{un}|{tn}"] = dict(n=len(gens), first=first, V11=s[10], V20=s[19], V28=s[27], V30=s[29], V60=s[59], uni=uni, seq=s[:60])
        if tn in ("W", "H0", "W7", "c_AB"):
            say(f"{un:>18} {tn:>5} n={len(gens)} first>0 k={first} V_11={s[10]} V_20={s[19]} V_28={s[27]} V_30={s[29]} V_60={s[59]} {uni}")
say("number of single-root sequences:", len(SEQ), " union sequences:", 27 * len(TURNS), " rank-8 rings polynomial-formed:", sum(len(v) for v in PF.values()))
tick("unions done"); save()

# ================================================================== TASK 4: candidates (no measured number yet)
say("\n=== TASK 4: candidate list for the middle (frozen before any measured number) ===")
Vc = {k: VC[k] for k in range(1, 176)}
V20 = Vc[20]
cands = []   # (family, name, value)
for k in range(1, 31):
    if k != 20: cands.append(("F1", f"V20-V{k}", V20 - Vc[k]))
for k in range(1, 31):
    if k != 20: cands.append(("F2", f"V20+V{k}", V20 + Vc[k]))
for r in range(15): cands.append(("F3", f"P_{r}(20)", float(POLY[r].subs(n_, sp.Rational(20 - r, 15)))))
pbar = sum(POLY[r].subs(n_, sp.Rational(20 - r, 15)) for r in range(15)) / 15
cands.append(("F3", "mean poly(20) [class values at 20]", float(pbar)))
f4v = {}
for tn in ("W", "H0", "W7"):
    vals20 = sorted({SEQ[(tn, a)][19] for a in range(240) if SEQ[(tn, a)][19] > 0})
    for v in vals20: cands.append(("F4", f"V20^{tn} distinct value", v))
    f4v[tn] = len(vals20)
for tn in ("W", "H0"):
    for K in ("Q", "u^c", "d^c", "L", "e^c"):
        st = [a for a in range(240) if RA['labels'][a]['kind'] == K]
        cands.append(("F4", f"mean V20^{tn} over starts of kind {K}", float(np.mean([SEQ[(tn, a)][19] for a in st]))))
# Koide middle from the ends 80 and 278208
a_, b_ = math.sqrt(80), math.sqrt(278208)
disc = 4 * (a_ + b_) ** 2 - (a_ ** 2 + b_ ** 2 - 4 * a_ * b_); xs_ = [2 * (a_ + b_) + sgn * math.sqrt(disc) for sgn in (-1, 1)]
roots = [x for x in xs_ if a_ < x < b_]
koide_mid = roots[0] ** 2
say("Koide middle from the ends 80, 278208 (Q = 2/3):", koide_mid, "roots tried", xs_)
cands.append(("F5", "Koide middle from ends", koide_mid))
for n in (114, 120, 126, 198, 199, 200, 240, 248):
    cands.append(("F6", f"V20(1-1/{n})", V20 * (1 - 1 / n))); cands.append(("F6", f"V20(1+1/{n})", V20 * (1 + 1 / n)))
cands.append(("F7", "sqrt(V19 V21)", math.sqrt(Vc[19] * Vc[21]))); cands.append(("F7", "(V19+V21)/2", (Vc[19] + Vc[21]) / 2)); cands.append(("F7", "(V20+Koide)/2", (V20 + koide_mid) / 2))
fam = collections.Counter(c[0] for c in cands)
say("candidate counts by family:", dict(fam), "total", len(cands), "; distinct V20 values of the tick's turns:", f4v)
RES['task4'] = dict(ncand=len(cands), by_family=dict(fam), f4_distinct=f4v, koide_mid=koide_mid, cands=[(a, b, float(c)) for a, b, c in cands])
# after-the-fact observation of the coordinator, listed, counted in the family F1: V20 - V11
say("coordinator's after-the-fact observation: V20 - V11 =", V20 - Vc[11], "(in F1)")
# mean polynomial of task 3 also stored
RES['task4']['Vc'] = {k: v for k, v in Vc.items()}
save()

# ================================================================== TASK 5 pre: the windows for the chain (no measured numbers yet)
say("\n=== TASK 5 pre: windows lists (frozen before fetch) ===")
chain = [11, 20, 28, 35, 41, 46]
tr_chain = list(itertools.combinations(chain, 3)); assert len(tr_chain) == 20
tr_slide = [(a, a + g1, a + g1 + g2) for (g1, g2) in ((10, 9), (9, 8), (8, 7), (7, 6), (6, 5)) for a in range(8, 41)]
assert len(tr_slide) == 165
say("chain triples", len(tr_chain), "sliding triples", len(tr_slide), "all-triples scan up to 120:", math.comb(113, 3))
RES['task5'] = dict(chain=chain, n_chain=len(tr_chain), n_slide=len(tr_slide))
# V_k of c to 120 for the scan, exact from the class polynomials
V120 = {k: int(POLY[k % 15].subs(n_, sp.Rational(k - k % 15, 15))) for k in range(1, 121)}
assert all(V120[k] == Vc[k] for k in range(1, 121))
RES['task5']['V120'] = V120
save(); tick("pre done");
if STAGE == "pre": sys.exit(0)

