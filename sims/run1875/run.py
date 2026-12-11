#!/usr/bin/env python3
"""Run 1875: masses as powers of one small number (Froggatt-Nielsen shape, from memory), exponents from the graph of places.
stage1: tables of leading orders on the 5-place models + the pre-registered rule list (NO measured number touched).
stage2: fetch PDG masses (plain GET), shape checks, fit rules, null ensembles.
Writes only inside sims/run1875. Standalone (no other run is imported or executed)."""
import sys, json, itertools, math, re, urllib.request
sys.dont_write_bytecode = True
from pathlib import Path
import numpy as np
import mpmath as mp
D = Path(__file__).resolve().parent
mp.mp.dps = 400
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
def save(name):
    (D / name).write_text("\n".join(OUT) + "\n")

PAIRS = list(itertools.combinations(range(5), 2))
def perm_sign(p):
    p = list(p); s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s

# ---------- link sets: dict link -> (exponent in t); lambda = t, mu = t^10 (decoded below)
def L(*ls): return {tuple(sorted(l)): 1 for l in ls}
SETS = {
 'a {34}':             L((3,4)),
 'b {34}+{23}':        L((3,4),(2,3)),
 'c {34}+{01}':        L((3,4),(0,1)),
 'd path 0-1-2-3-4':   L((0,1),(1,2),(2,3),(3,4)),
 'e star at 4':        L((0,4),(1,4),(2,4),(3,4)),
 'f {34}+triangle':    L((3,4),(0,1),(0,2),(1,2)),
}
def with_mu(base, extra):
    d = dict(base)
    for l in extra: d[tuple(sorted(l))] = 'mu'
    return d
TWO = {   # {34} at lambda, extra links at mu
 'b2 {34}@lam + {23}@mu':       with_mu(L((3,4)), [(2,3)]),
 'c2 {34}@lam + {01}@mu':       with_mu(L((3,4)), [(0,1)]),
 'f2 {34}@lam + triangle@mu':   with_mu(L((3,4)), [(0,1),(0,2),(1,2)]),
}
def dist_graph(S):
    INF = 99
    d = [[INF]*5 for _ in range(5)]
    for i in range(5): d[i][i] = 0
    for (p, q) in S: d[p][q] = d[q][p] = 1
    for k in range(5):
        for i in range(5):
            for j in range(5): d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d

MU = 10
def strength(t, w):
    return mp.mpf(0) if w is None else t ** w
def mats(link_w, t, up_sym=False):
    """link_w: dict link -> integer exponent w (strength t^w); returns up (5x5), down (5x10) mpmath matrices."""
    s = {l: strength(t, w) for l, w in link_w.items()}
    g = lambda p, q: s.get(tuple(sorted((p, q))), mp.mpf(0))
    U = mp.zeros(5, 5)
    for p in range(5):
        for q in range(5):
            if p != q: U[p, q] = g(p, q) * (1 if (up_sym or p < q) else -1)
    Dn = mp.zeros(5, 10)
    for p in range(5):
        for j, T in enumerate(PAIRS):
            if p in T: continue
            Tc = tuple(x for x in range(5) if x != p and x not in T)
            Dn[p, j] = perm_sign((p,) + T + Tc) * g(*Tc)
    return U, Dn
def sv_exps(M, t1=mp.mpf('1e-5'), t2=mp.mpf('1e-7'), builder=None):
    """exponents of the singular values (powers of t), via M M^T at two t; 'inf' for exact zero. builder(t)->matrix"""
    res = []
    for t in (t1, t2):
        A = builder(t); G = A * A.T
        ev = sorted([mp.re(x) for x in mp.eigsy(G, eigvals_only=True)])
        res.append([mp.sqrt(max(x, mp.mpf(0))) for x in ev])
    out = []
    for a, b in zip(*res):
        if a < mp.mpf('1e-150') and b < mp.mpf('1e-150'): out.append(math.inf); continue
        out.append(float(mp.log(a / b) / mp.log(t1 / t2)))
    return sorted(out)   # ascending exponent = heaviest first
def decode(e):
    if e == math.inf: return ('0',)
    b = round(e / MU); a = round(e - MU * b)
    ok = abs(e - (a + MU * b)) < 0.15
    return (a, b, ok)
def fmt(ex):
    parts = []
    for e in ex:
        d = decode(e)
        if d == ('0',): parts.append('0')
        else:
            a, b, ok = d
            s = (f"l^{a}" if a else "") + (f"u^{b}" if b else "")
            parts.append((s or "1") + ("" if ok else "?"))
    return parts
def rule_exps_total(ex, mu_exp):
    """convert decoded (a,b) to a single exponent a + mu_exp*b in one eps; inf for 0"""
    out = []
    for e in ex:
        d = decode(e)
        if d == ('0',): out.append(math.inf)
        else: out.append(d[0] + mu_exp * d[1])
    return out

def stage1():
    say("== run 1875, stage 1: orders from the graph (no measured number touched)")
    say("tree matrices: up M[p,q] (Q_p u^c_q, p!=q) = link {p,q}, antisymmetric (bracket) or symmetric variant; "
        "down/lepton M[p,T] (ten at p, five-bar on pair T) = eps(p,T,Tc) * link on Tc = complement of {p} u T. One colour block.")
    say("lambda = t, mu = t^10 (decoded: exponent a + 10 b -> lambda^a mu^b); singular values; '0' = exactly zero.")
    tables = {}
    say("\n-- A. equal strength lambda on all links of S (tree level; 'integrating out' adds nothing: see lab notes)")
    for nm, S in SETS.items():
        B = lambda t, S=S, sym=False: mats(S, t, sym)
        up = sv_exps(None, builder=lambda t: B(t)[0]); ups = sv_exps(None, builder=lambda t: mats(S, t, True)[0])
        dn = sv_exps(None, builder=lambda t: B(t)[1].T * 1 if False else B(t)[1])
        say(f"S = {nm}: up(antisym) {[round(x,2) if x!=math.inf else '0' for x in up]} | up(sym) {[round(x,2) if x!=math.inf else '0' for x in ups]} | down=lepton {[round(x,2) if x!=math.inf else '0' for x in dn]}")
        tables['A ' + nm] = {'up_antisym': up, 'up_sym': ups, 'down': dn}
    say("\n-- B. two strengths: {34} at lambda, the extra links at mu (mu << lambda): leading orders lambda^a mu^b, heaviest first")
    for nm, S in TWO.items():
        w = {l: (1 if v == 1 else MU) for l, v in S.items()}
        up = sv_exps(None, builder=lambda t: mats(w, t, False)[0]); ups = sv_exps(None, builder=lambda t: mats(w, t, True)[0])
        dn = sv_exps(None, builder=lambda t: mats(w, t, False)[1])
        say(f"S = {nm}: up(antisym) {fmt(up)} | up(sym) {fmt(ups)} | down=lepton {fmt(dn)}")
        tables['B ' + nm] = {'up_antisym': up, 'up_sym': ups, 'down': dn}
    say("\n-- C. chained ties: effective link {p,q} = lambda^(graph distance of p, q in S), 0 if not connected (a DEFINITION, a put-in: no intermediate state exists at tree level)")
    chain_ex = {}
    for nm, S in SETS.items():
        d = dist_graph(S)
        w = {l: d[l[0]][l[1]] for l in PAIRS if d[l[0]][l[1]] < 99}
        up = sv_exps(None, builder=lambda t: mats(w, t, False)[0]); ups = sv_exps(None, builder=lambda t: mats(w, t, True)[0])
        dn = sv_exps(None, builder=lambda t: mats(w, t, False)[1])
        say(f"S = {nm}: dist matrix row0 {d[0]}; up(antisym) {[round(x,2) if x!=math.inf else '0' for x in up]} | up(sym) {[round(x,2) if x!=math.inf else '0' for x in ups]} | down=lepton {[round(x,2) if x!=math.inf else '0' for x in dn]}")
        chain_ex[nm] = {'up_antisym': up, 'up_sym': ups, 'down': dn}
        tables['C ' + nm] = chain_ex[nm]
    return tables, chain_ex

def ring_d(a, b): return min((a - b) % 5, (b - a) % 5)
def build_rules(tables):
    """Pre-registered candidate list. Each rule -> exponents (light -> heavy order not assumed; sorted descending = lightest first)
    for kinds up, down, lepton, three observed generations each; None = fails (massless observed state)."""
    rules = []
    def add(rid, fam, desc, up, dn, note=""):
        def fin(v):
            if v is None or any((x is None) or x == math.inf for x in v): return None
            return sorted([round(float(x), 6) for x in v], reverse=True)   # lightest first
        rules.append({'id': rid, 'family': fam, 'desc': desc, 'note': note,
                      'up': fin(up), 'down': fin(dn), 'lepton': fin(dn)})
    # (i) graph distance of the generation's place to the nearest node touched by S (ring of five), hands (g,g) up; (g, min over pair) down
    T = (0, 1, 2)
    nodes = {'a {34}': {3,4}, 'b {34}+{23}': {2,3,4}, 'c {34}+{01}': {0,1,3,4}}
    for nm, nd in nodes.items():
        dd = lambda p: min(ring_d(p, x) for x in nd)
        up = [2 * dd(g) for g in T]
        dn = [dd(g) + min(dd(x) for x in T if x != g) for g in T]
        add(f"i-{nm[0]}", 'i', f"ring distance to nearest node of S = {nm}", up, dn)
    for nm in ['d path 0-1-2-3-4', 'e star at 4', 'f {34}+triangle']:
        add(f"i-{nm[0]}", 'i', f"flat: every place touched by S = {nm}: n = 0", [0,0,0], [0,0,0], note="excluded: no hierarchy by construction (not counted live)")
        rules[-1]['flat'] = True
    # (ii) orders from step 1; observed three = the three LIGHTEST of the five states; fail if massless
    def three_light(ex):
        ex = sorted(ex)            # ascending exponent = heaviest first
        return ex[2:]              # drop the two heaviest
    for nm in SETS:
        for var in ('up_antisym', 'up_sym'):
            t = tables['C ' + nm]
            add(f"ii-C{nm[0]}-{var[3:]}", 'ii', f"chained ties, S = {nm}, up {var}", three_light(t[var]), three_light(t['down']))
    for nm in TWO:
        for var in ('up_antisym', 'up_sym'):
            t = tables['B ' + nm]
            tu = rule_exps_total(t[var], 2); td = rule_exps_total(t['down'], 2)   # mu = lambda^2
            add(f"ii-B{nm[0]}-{var[3:]}", 'ii', f"two strengths mu = lambda^2, S = {nm}, up {var}", three_light(sorted(tu)), three_light(sorted(td)))
    # (iii) SU(5)-type charges
    for a in [(0,1,2),(0,1,3),(0,2,3),(0,2,4),(1,2,4)]:
        for n5nm in ('sum-others', 'const0'):
            up = [2 * a[g] for g in range(3)]
            if n5nm == 'sum-others': dn = [a[g] + sum(a[h] for h in range(3) if h != g) for g in range(3)]
            else: dn = [a[g] for g in range(3)]
            add(f"iii-{''.join(map(str,a))}-{n5nm}", 'iii', f"n10 = {a} on the triple, n5bar = {n5nm}; up eps^(2 n10), down/lepton eps^(n10+n5)", up, dn)
    return rules

if __name__ == '__main__':
    st = sys.argv[1] if len(sys.argv) > 1 else 'stage1'
    if st == 'stage1':
        tables, chain_ex = stage1()
        rules = build_rules(tables)
        live = [r for r in rules if not r.get('flat')]
        fin = [r for r in live if r['up'] is not None and r['down'] is not None]
        say(f"\n== pre-registered candidate rules: {len(rules)} listed, {len(live)} live (3 flat excluded), {len(fin)} give a finite exponent triple for all kinds, {len(live)-len(fin)} fail by a massless observed state")
        for r in rules:
            say(f"  {r['id']:24s} {r['desc']} | up {r['up']} down/lepton {r['down']} {r['note']}")
        json.dump({'rules': rules}, open(D / 'rules.json', 'w'), indent=1, default=str)
        json.dump({k: {kk: [None if x == math.inf else x for x in vv] for kk, vv in v.items()} for k, v in tables.items()}, open(D / 'tables.json', 'w'), indent=1)
        save('out_stage1.txt')

# ======================================================================= stage 2
KINDS = ['up', 'down', 'lepton']
NODES = {'u': 'Q002M', 'c': 'Q004M', 't': 'Q007TP', 'd': 'Q001M', 's': 'Q003M', 'b': 'Q005M', 'e': 'S003M', 'mu': 'S004M', 'tau': 'S035M'}
ORDER = ['u', 'c', 't', 'd', 's', 'b', 'e', 'mu', 'tau']
SCALE = {'u': 'MSbar at 2 GeV', 'd': 'MSbar at 2 GeV', 's': 'MSbar at 2 GeV', 'c': 'MSbar m_c(m_c)', 'b': 'MSbar m_b(m_b)',
         't': 'direct measurement (pole-like, not MSbar)', 'e': 'pole', 'mu': 'pole', 'tau': 'pole'}
# MARKED FROM MEMORY (Xing, Zhang, Zhou type values; MSbar at M_Z; leptons running with QED): GeV
MZ_MEM = {'u': 1.27e-3, 'c': 0.619, 't': 171.7, 'd': 2.90e-3, 's': 55e-3, 'b': 2.89, 'e': 0.48657e-3, 'mu': 102.718e-3, 'tau': 1.74624}
def fetch():
    out = {}
    for k, node in NODES.items():
        r = urllib.request.Request(f"https://pdgapi.lbl.gov/summaries/{node}", headers={'User-Agent': 'generic-client'})
        j = json.load(urllib.request.urlopen(r, timeout=30))
        v = j['pdg_values'][0]; unit = v['unit']
        out[k] = v['value'] * {'MeV': 1e-3, 'GeV': 1.0}[unit]
    return out
def spacings(m):
    ly = [math.log(m[k]) for k in ORDER]
    return [[ly[3*i+1]-ly[3*i], ly[3*i+2]-ly[3*i+1]] for i in range(3)]
LO, HI = math.log(0.01), math.log(0.9)
def fit_batch(n9, Y, mode):
    """n9: (9,) exponents; Y: (N,9) ln masses; returns rms residual (N,), eps (N,)"""
    n = np.array(n9, float); G = np.array([0]*3 + [1]*3 + [2]*3)
    nt = n.copy(); Yt = Y.copy()
    if mode == 'perkind':
        for g in range(3):
            s = G == g; nt[s] -= n[s].mean(); Yt[:, s] -= Y[:, s].mean(axis=1, keepdims=True)
    else:
        nt -= n.mean(); Yt -= Y.mean(axis=1, keepdims=True)
    den = (nt ** 2).sum()
    Lh = (Yt * nt).sum(axis=1) / den if den > 1e-12 else np.full(len(Y), LO)
    L = np.clip(Lh, LO, HI)
    res = Yt - np.outer(L, nt)
    return np.sqrt((res ** 2).mean(axis=1)), np.exp(L)
def int_score(S, grid):
    """S (N,6) spacings; score = min over eps grid of rms distance to the nearest integer of S/ln(1/eps)"""
    best = np.full(len(S), 9.0); be = np.zeros(len(S))
    for e in grid:
        x = S / math.log(1 / e); sc = np.sqrt(((x - np.round(x)) ** 2).mean(axis=1))
        m = sc < best; best[m] = sc[m]; be[m] = e
    return best, be
def stage2():
    rules = json.load(open(D / 'rules.json'))['rules']
    live = [r for r in rules if not r.get('flat') and r['up'] is not None and r['down'] is not None]
    say(f"== stage 2. rules loaded from rules.json (written before any fetch): {len(rules)} listed, {len(live)} live with finite exponents")
    m = fetch()
    say("\n-- measured masses (Particle Data Group, plain GET pdgapi.lbl.gov/summaries/<node>; a GUIDE), GeV, with the scale/scheme")
    for k in ORDER: say(f"  {k:4s} {NODES[k]:7s} {m[k]:.6g} GeV  [{SCALE[k]}]")
    res = {'masses_pdg_GeV': m, 'masses_MZ_memory_GeV': MZ_MEM}
    rng = np.random.default_rng(1875)
    sets = {'PDG as quoted': m, 'common scale M_Z (FROM MEMORY)': MZ_MEM}
    for nm, mm in sets.items():
        say(f"\n==== mass set: {nm}")
        sp = spacings(mm); res[nm] = {'spacings': sp}
        say("-- S1 model-independent shape checks (stated before the fetch): spacing s1 = ln(m2/m1), s2 = ln(m3/m2) per kind")
        for kd, (a, b) in zip(KINDS, sp):
            say(f"   {kd:7s} s1 = {a:.3f}  s2 = {b:.3f}  mean {(a+b)/2:.3f}  curvature (s2-s1)/(s1+s2) = {(b-a)/(a+b):+.3f}")
        mean = [sum(s) / 2 for s in sp]
        say(f"   mean spacing ratio up/down = {mean[0]/mean[1]:.3f} (about twice means 1.5 to 2.5); lepton/down = {mean[2]/mean[1]:.3f}; lepton between down and up: {mean[1] < mean[2] < mean[0]}")
        say("   log mass linear in generation within a kind (|curvature| < 0.2 for all three kinds)? " + str(all(abs((b-a)/(a+b)) < 0.2 for a, b in sp)))
        res[nm]['mean_spacing'] = mean
        # whole-number scan
        obs = np.array([[x for s in sp for x in s]])
        grid = np.arange(0.10, 0.601, 0.002)
        sc, be = int_score(obs, grid)
        lows = [(float(int_score(obs, np.array([g]))[0][0]), round(float(g), 3)) for g in grid]
        lows.sort(); top = lows[:4]
        N = 10000
        lo = [min(math.log(mm[k]) for k in ORDER[3*i:3*i+3]) for i in range(3)]; hi = [max(math.log(mm[k]) for k in ORDER[3*i:3*i+3]) for i in range(3)]
        draws = np.zeros((N, 9))
        for i in range(3): draws[:, 3*i:3*i+3] = np.sort(rng.uniform(lo[i], hi[i], size=(N, 3)), axis=1)
        Sn = np.stack([draws[:, [3*i+1 for i in range(3)]*0 + [1]] [:, 0] * 0 for _ in range(1)], axis=1) if False else None
        S = np.stack([draws[:, 1]-draws[:, 0], draws[:, 2]-draws[:, 1], draws[:, 4]-draws[:, 3], draws[:, 5]-draws[:, 4], draws[:, 7]-draws[:, 6], draws[:, 8]-draws[:, 7]], axis=1)
        scn, _ = int_score(S, grid)
        p = float((scn <= sc[0]).mean())
        say(f"-- S3 whole-number scan, eps in [0.10, 0.60], six spacings: best eps = {be[0]:.3f}, rms distance to integers {sc[0]:.3f} (a random spacing gives about 0.29); next best (score, eps): {top}; null (10,000 random log-uniform triples with the same per-kind range) P(score <= observed) = {p:.4f}")
        res[nm]['int_scan'] = {'best_eps': float(be[0]), 'rms': float(sc[0]), 'p_null': p, 'top': top}
        # rule fits
        y = np.array([[math.log(mm[k]) for k in ORDER]])
        rows = []
        for r in live:
            n9 = r['up'] + r['down'] + r['lepton']
            for mode in ('perkind', 'overall'):
                rm, ep = fit_batch(n9, y, mode)
                rows.append((float(rm[0]), r['id'], mode, float(ep[0])))
        res[nm]['fits'] = {}
        for mode in ('perkind', 'overall'):
            R = sorted([x for x in rows if x[2] == mode])
            say(f"-- S4 fits, mode {mode}: rms residual (ln units; factor = exp) and best eps; all {len(R)} live finite rules ranked")
            for rm, rid_, _, ep in R:
                say(f"     {rid_:24s} rms {rm:.3f} (x{math.exp(rm):.2f})  eps {ep:.3f}")
            res[nm]['fits'][mode] = [(a, b, c) for a, b, c, _ in [(x[1], x[0], x[3], 0) for x in R]]
            # null
            best_obs = R[0][0]
            nb = np.full(N, 99.0)
            for r in live:
                n9 = r['up'] + r['down'] + r['lepton']
                rm, _ = fit_batch(n9, draws, mode); nb = np.minimum(nb, rm)
            p = float((nb <= best_obs).mean())
            say(f"   best rule {R[0][1]} rms {best_obs:.3f}; null (10,000 random log-uniform triples per kind, best over the same {len(live)} rules): P(best <= observed) = {p:.4f}; null median best {np.median(nb):.3f}, 5th percentile {np.percentile(nb,5):.3f}")
            res[nm]['fits'][mode + '_null'] = {'best': R[0][1], 'rms': best_obs, 'p': p, 'null_median': float(np.median(nb))}
            # by family
            for fam in ('i', 'ii', 'iii'):
                Rf = [x for x in R if x[1].startswith(fam + '-') or (fam == 'ii' and x[1].startswith('ii-'))]
                Rf = [x for x in R if next(r for r in live if r['id'] == x[1])['family'] == fam]
                if Rf: say(f"   best of family ({fam}): {Rf[0][1]} rms {Rf[0][0]:.3f}")
    # SU(5) regularity: exponents implied by best per-kind (iii) rules for reference
    json.dump(res, open(D / 'results.json', 'w'), indent=1, default=str)
    prior = (D / 'out_stage1.txt').read_text()
    (D / 'out.txt').write_text(prior + "\n\n" + "\n".join(OUT) + "\n")
if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'stage2':
    stage2()
