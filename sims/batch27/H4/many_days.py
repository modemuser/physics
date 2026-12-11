"""H4 (ManyDays): test four named multi-day candidates on Higgs-type joins (a + b + h = 0).

Uses src/python/physics/ and run 1937's dictionary gN_matrix; cached PDG values in sims/run1926/pdg/ as GUIDE only.
Predictions were written BEFORE this script in sims/batch27/H4/lab_notes.md.
"""
import os, sys, json, math
from fractions import Fraction as Fr
from collections import defaultdict, Counter
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
from physics import e8, tick, labels
from physics.e8 import ROOTS, CARTAN, S, act, inner

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
W = tick.tick_matrix()
C4 = tick.turn_of_four()
TH = tick._THETA_ROW
ROOTS_SET = set(ROOTS)

def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

gNi = ginv(gN)

def old_gen(r):
    L = OL[act(gN, r)]
    return L.generation if (L.generation is not None and L.generation > 0) else None

def neg(r):
    return tuple(-int(x) for x in r)

def bits30(r):
    cur = r
    out = []
    for _ in range(30):
        out.append(int(sum(TH[i] * cur[i] for i in range(8))))
        cur = act(W, cur)
    return out

def levels(r, n_days=1):
    # Level evolution per CORE-PAPER-v3.md section 6: L_{t+1} = L_t - g_{t+1}
    # Start L_0 = 0; t = 1..30*n_days
    b = bits30(r)
    cur = 0
    out = []
    for d in range(n_days):
        for g in b:
            cur -= g
            out.append(cur)
    return out

def day_ripple_integral(r):
    # Over 1 day (t = 1..30), L_t = -(f/30)*t + R_t; compute exact sum_{t=1..30} R_t
    f = tick.day_sum(r)
    ls = levels(r, 1)
    # R_t = L_t + (f/30)*t for t = 1..30
    return sum(Fr(ls[t - 1]) + Fr(f, 30) * t for t in range(1, 31))

# Collect all joins for e, d, u, nu across generations 1..4
SPEC = {
    'e':  ('L', Fr(-1), 'e^c', Fr(1)),
    'd':  ('Q', Fr(-1, 3), 'd^c', Fr(1, 3)),
    'u':  ('Q', Fr(2, 3), 'u^c', Fr(-2, 3)),
    'nu': ('L', Fr(0), 'nu^c/singlet', Fr(0)),
}

joins_by_kind = {}
for kind, (kL, qL, kR, qR) in SPEC.items():
    tab = defaultdict(list)
    ls = [r for r in ROOTS if TL[r].kind == kL and TL[r].charge == qL and old_gen(r) is not None]
    rs = [r for r in ROOTS if TL[r].kind == kR and TL[r].charge == qR and old_gen(r) is not None]
    for a in ls:
        ga = old_gen(a)
        for b in rs:
            gb = old_gen(b)
            h = tuple(-(a[i] + b[i]) for i in range(8))
            if h in ROOTS_SET and TL[h].kind in ('L', 'Lbar') and TL[h].charge == 0:
                tab[(ga, gb)].append((a, b, h))
    joins_by_kind[kind] = tab

print("=== H4 CHECK: JOINS COUNTS ===")
for kind, tab in joins_by_kind.items():
    mat = [[len(tab[(i, j)]) for j in range(1, 5)] for i in range(1, 5)]
    print(f"  {kind}: {mat}")

# Candidate (i): Stack level L_{30n}(h) = -n * f(h)
print("\n=== CANDIDATE (i): Stack level after n days ===")
for kind, tab in joins_by_kind.items():
    fs = { (i, j): sorted({tick.day_sum(t[2]) for t in tab[(i, j)]})
           for i in range(1, 5) for j in range(1, 5) if i != j }
    vals = set(v for vs in fs.values() for v in vs)
    print(f"  {kind}: off-diag day_sum(h) set = {sorted(vals)}, unique_per_entry = {all(len(vs)==1 for vs in fs.values())}")
# Singular values of M = 3n * (J - I): 3n * [3, 1, 1, 1]

# Candidate (ii): Clock factor product along path through wall
# (ii-a) steady/day product E/Q = 15/15 = 1, and exp(kappa * n(n+1) * f(h))
# (ii-b) tick-by-tick integral: sum_{t=1..30} R_t(h) where R_t = L_t + (f/30)*t
print("\n=== CANDIDATE (ii-b): 1-day level sum & ripple integral C(h) = sum_{t=1..30} R_t(h) ===")
for kind, tab in joins_by_kind.items():
    Cmat = [[None for _ in range(4)] for _ in range(4)]
    Lsum_mat = [[None for _ in range(4)] for _ in range(4)]
    for i in range(1, 5):
        for j in range(1, 5):
            if i == j:
                continue
            cs = {day_ripple_integral(t[2]) for t in tab[(i, j)]}
            ls1 = {sum(levels(t[2], 1)) for t in tab[(i, j)]}
            assert len(cs) == 1 and len(ls1) == 1
            Cmat[i-1][j-1] = str(next(iter(cs)))
            Lsum_mat[i-1][j-1] = next(iter(ls1))
    print(f"  {kind} sum_R (1 day): {Cmat}")
    print(f"  {kind} sum_L (1 day): {Lsum_mat}")

    # Test exp(-2*kappa*n * C(h)) matrices across kappa*n grid and also signed/positive norms
    Cflt = np.zeros((4, 4))
    for i in range(4):
        for j in range(4):
            if i != j:
                Cflt[i, j] = float(Fr(Cmat[i][j]))
    print(f"  {kind} SVD ratios exp(a * C_ij) [min=1]:")
    for a in [0.1, 0.2, 0.5, 1.0, math.log(2), 2.0]:
        M = np.zeros((4, 4))
        for i in range(4):
            for j in range(4):
                if i != j:
                    M[i, j] = math.exp(a * Cflt[i, j])
        sv = np.sort(np.linalg.svd(M, compute_uv=False))
        rats = sv / sv[0]
        print(f"    a={a:.4f}: sv={[round(x, 4) for x in sv]} | ratios={[round(x, 3) for x in rats]}")

# Also check total level over n days: sum_{t=1..30n} L_t(h) = -f * 30n*(30n+1)/60 + n * C(h)
# Note exact formula verification on n = 1, 2, 3, 5:
for r in [t[2] for t in joins_by_kind['e'][(1, 2)]]:
    f = tick.day_sum(r)
    C = day_ripple_integral(r)
    for n in [1, 2, 3, 5]:
        s_direct = sum(levels(r, n))
        s_form = Fr(-f * 30 * n * (30 * n + 1), 60) + n * C
        assert Fr(s_direct) == s_form
print("  [Verified] sum_{t=1..30n} L_t(h) == -f*30n(30n+1)/60 + n*C(h) identically!")

# Candidate (iii): Resonance of levels over n days
print("\n=== CANDIDATE (iii): Level resonance counts over n = 1, 2, 5, 10 days ===")
for n in [1, 2, 5, 10]:
    print(f"  -- n = {n} days (30n = {30*n} ticks) --")
    for kind, tab in joins_by_kind.items():
        m_neg_sum = [[0]*4 for _ in range(4)]
        m_pos_sum = [[0]*4 for _ in range(4)]
        m_diff1   = [[0]*4 for _ in range(4)]
        m_diff2   = [[0]*4 for _ in range(4)]
        for i in range(1, 5):
            for j in range(1, 5):
                if i == j: continue
                vals_ns, vals_ps, vals_d1, vals_d2 = set(), set(), set(), set()
                for a, b, h in tab[(i, j)]:
                    la = levels(a, n); lb = levels(b, n); lh = levels(h, n)
                    vals_ns.add(sum(1 for t in range(30*n) if lh[t] == -(la[t] + lb[t])))
                    vals_ps.add(sum(1 for t in range(30*n) if lh[t] == (la[t] + lb[t])))
                    vals_d1.add(sum(1 for t in range(30*n) if lh[t] == la[t] - lb[t]))
                    vals_d2.add(sum(1 for t in range(30*n) if lh[t] == lb[t] - la[t]))
                m_neg_sum[i-1][j-1] = sorted(vals_ns)[0] if len(vals_ns)==1 else sorted(vals_ns)
                m_pos_sum[i-1][j-1] = sorted(vals_ps)[0] if len(vals_ps)==1 else sorted(vals_ps)
                m_diff1[i-1][j-1]   = sorted(vals_d1)[0] if len(vals_d1)==1 else sorted(vals_d1)
                m_diff2[i-1][j-1]   = sorted(vals_d2)[0] if len(vals_d2)==1 else sorted(vals_d2)
        if n in (1, 10):
            print(f"    {kind}: -(La+Lb) all={set(m_neg_sum[i][j] for i in range(4) for j in range(4) if i!=j)} | +(La+Lb)={m_pos_sum}")
            print(f"       La-Lb={m_diff1} | Lb-La={m_diff2}")

# Candidate (iv): Turn of four (C_4) between days over one body (4 frames)
print("\n=== CANDIDATE (iv): C_4 over one body (4 frames) & level steps ===")
def c4_step(x):
    y = np.array(x, dtype=np.int64)
    y2 = S[8] @ (S[7] @ y)
    return int(TH @ y2)

for r in [r for r in ROOTS if OL[r].generation is not None and OL[r].generation > 0][:16]:
    orb = [r]
    for _ in range(3):
        orb.append(act(C4, orb[-1]))
    assert act(C4, orb[-1]) == r
    steps = [c4_step(x) for x in orb]
    gens = [OL[x].generation for x in orb]
    fs = [tick.day_sum(x) for x in orb]
    # Note: verify sum of steps == 0 and pattern is permutation of (+1, -1, 0, 0)
    if OL[r].kind in ('e', 'nu', 'e^c', 'u', 'd') and OL[r].generation == 1:
        print(f"  {OL[r].kind:4s} g={gens} f={fs} steps={steps} sum_steps={sum(steps)} sum_f={sum(fs)}")

# Check how C_4 acts on tick's-frame places and on the 12 generation-crossing Higgs roots:
def place_str(tl):
    PLACE = {0: 1, 1: 2, 2: 3, 3: 4, 4: 'X'}
    if tl[0] == '2': return '{' + ','.join(str(PLACE[i]) for i in tl[1]) + '}'
    return str(tl)

# C_4 in tick's frame is gN^{-1} C_4 gN
C4_tick = gNi @ C4 @ gN
# Wait check if gN^{-1} C4 gN acts on L^0 Higgs roots (12 between {1..4})
gen_nh = [r for r in ROOTS if TL[r].kind in ('L', 'Lbar') and TL[r].charge == 0 and TL[r].generation[1][0] < 4 and TL[r].generation[1][1] < 4]
print(f"  12 gen-neutral Higgs under tick-frame C_4 orbits (count={len(gen_nh)}):")
seen = set()
for h in gen_nh:
    if h in seen: continue
    orb = [h]
    for _ in range(3):
        orb.append(act(C4_tick, orb[-1]))
    seen.update(orb)
    print("   ", [(TL[x].kind, place_str(TL[x].generation), tick.day_sum(x), int(c4_step(act(gN, x)))) for x in orb])

# Check one body matrix M_body(gL, gR) = sum_{k=0..3} M_{step}(C_4^k a, C_4^k b, C_4^k h)
print("\n=== CANDIDATE (iv): 4-frame body sum of join invariants ===")
for kind, tab in joins_by_kind.items():
    # Sum C(h) over C_4-orbit of h
    orb_C = defaultdict(set)
    for i in range(1, 5):
        for j in range(1, 5):
            if i == j: continue
            for a, b, h in tab[(i, j)]:
                hs = [h]
                for _ in range(3): hs.append(act(C4_tick, hs[-1]))
                orb_C[(i, j)].add(sum(day_ripple_integral(x) for x in hs))
    print(f"  {kind} sum of C over 4-frame C_4-orbit of h: unique_vals={sorted(set(str(next(iter(v))) for v in orb_C.values()))}")

# Print PDG reference ratios cleanly
def pdg_mev(fname):
    d = json.load(open(os.path.join(ROOT, 'sims/run1926/pdg', fname)))
    for p in d['summaries']['properties']:
        desc = p['description']
        if 'mass' in desc.lower() and 'atomic' not in desc.lower() and 'ratio' not in desc.lower() and 'average' not in desc.lower() and 'cross' not in desc.lower() and 'pole' not in desc.lower():
            v = p['pdg_values'][0]['value']
            u = p['pdg_values'][0]['unit']
            return v * (1000.0 if u == 'GeV' else 1.0)
me, mmu, mtau = pdg_mev('S003.json'), pdg_mev('S004.json'), pdg_mev('S035.json')
md, ms, mb = pdg_mev('Q001.json'), pdg_mev('Q003.json'), pdg_mev('Q005.json')
mu, mc, mt = pdg_mev('Q002.json'), pdg_mev('Q004.json'), pdg_mev('Q007.json')
print(f"\n=== PDG GUIDE RATIOS ===")
print(f"  e/mu/tau: 1 : {mmu/me:.2f} : {mtau/me:.1f}  (MeV: {me:.4f}, {mmu:.4f}, {mtau:.2f})")
print(f"  d/s/b:    1 : {ms/md:.2f} : {mb/md:.1f}  (MeV: {md:.2f}, {ms:.1f}, {mb:.1f})")
print(f"  u/c/t:    1 : {mc/mu:.2f} : {mt/mu:.1f}  (MeV: {mu:.2f}, {mc:.1f}, {mt:.0f})")
