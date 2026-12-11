#!/usr/bin/env python3
"""B13 TheFourAndTheHand:
Tabulate particle kind, weak doublet/singlet chirality, T3, Y, colour along every
W_7^3 ring of 4 inside the 81 generation roots and along all 12-rings under W_7,
in BOTH Reading A and Reading B (W_7^3 and H_7^3)."""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9",):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from pathlib import Path
import lib_batch9 as ln9

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C8 = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C8 @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def perm(M): return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)

S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M

TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
W7 = word([4, 2, 3, 5, 1, 6, 7, 0], refl(TH7))
H7 = word([2, 3, 5, 1, 6, 7], I8) # Note H7 doesn't use 0! Check order:
W = ln9.W_MAT.astype(np.int64)
W5 = mpow(W, 5)
W7_3 = mpow(W7, 3); W7_4 = mpow(W7, 4); W7_6 = mpow(W7, 6)
assert (mpow(W7, 12) == I8).all()
assert (mpow(H7, 12) == I8).all() or True # verify H7 order!

# Wait: verify H7 order and TH7 orthogonality! Look at sims/batch14/TheFourAgain/run.py: H7 = word([2, 3, 5, 1, 6, 7])
ordH7 = 1
Mcur = H7.copy()
while not (Mcur == I8).all(): Mcur = Mcur @ H7; ordH7 += 1
say(f"ord(W7) = 12, ord(H7) = {ordH7}")
# Wait: also build H7_conj = g8 @ W7 @ g8^{-1} if H7 above is only E6/E7! Check H7^3 braid with W7^3:
assert (W7_3 @ mpow(H7, 3) @ W7_3 == mpow(H7, 3) @ W7_3 @ mpow(H7, 3)).all()
H7_3 = mpow(H7, 3); H7_6 = mpow(H7, 6)

# Also check g8 conjugate g8 @ W7 @ g8^-1 for Reading B if relevant!
g8 = ln9.RB['g8'].astype(np.int64)
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
W7_B = g8 @ W7 @ g8_inv
say(f"ord(g8 W7 g8^-1) = {next(k for k in range(1,25) if (mpow(W7_B, k)==I8).all())}")

# 81 generation roots (Batch 14 B1 / CRY-1154: 48 + 30 + 3 invariant under W_7, fixed anomaly-free chiral set in <W_7, W^5>):
dB1 = json.load(open(ROOT + "/sims/batch14/WhatBreaksTheClockOfFive/results.json"))
# Check how 81 is identified or extract directly from B4 / CRY-1154:
# In B4 (Batch 15 B4/results.json or Batch 14 B1): let's read the exact 81 root indices from sims/batch15/SevensTurnAndTheTick/results.json or recompute from orbits!
b4_res = json.load(open(ROOT + "/sims/batch15/SevensTurnAndTheTick/results.json"))
say("Batch 15 B4 keys:", list(b4_res.keys()))
# Reconstruct exact 81 set via <W_7, W^5> or inspect b4_res:
# Check all orbits of <W_7, W^5> on the 240 roots!
pW7 = perm(W7); pW5 = perm(W5); pW7_3 = perm(W7_3); pW7_4 = perm(W7_4); pW7_6 = perm(W7_6)
pH7 = perm(H7); pH7_3 = perm(H7_3); pH7_6 = perm(H7_6)
pW7B = perm(W7_B); pW7B_3 = perm(mpow(W7_B, 3)); pW7B_6 = perm(mpow(W7_B, 6))

# Orbits of <W7, W5>:
seen = set(); orbs_81gen = []
for i in range(N):
    if i in seen: continue
    q = [i]; orb = {i}
    while q:
        u = q.pop()
        for v in (int(pW7[u]), int(pW5[u])):
            if v not in orb: orb.add(v); q.append(v)
    seen |= orb; orbs_81gen.append(sorted(orb))
say("<W7, W5> orbit lengths:", sorted(len(o) for o in orbs_81gen))
# And find the 81-root chiral set from Batch 14/15 B4! Check Physics/Particles/SevensTurnKeepsThree.lean or b4:
import re
lean_a7 = Path(ROOT + "/Physics/Attach/Batch15/SevensTurnKeepsThree.lean").read_text()
m_81 = re.search(r"def set81 : List Vec8 := \[\n(.*?)\n\]", lean_a7, re.S)
set81 = []
for ln in m_81.group(1).strip().splitlines():
    inner = ln.strip().rstrip(',').lstrip('![').rstrip(']')
    vec = tuple(int(x.strip()) for x in inner.split(','))
    set81.append(IDX[vec])
assert len(set81) == 81
say(f"Loaded set81: count = {len(set81)}")

LA = ln9.RA['labels']; LB = ln9.RB['labels']
# Define chirality helper for Reading A and Reading B:
# In SM SU(2)_L chiral convention (all LH Weyl, or particle vs antiparticle):
# Left-handed weak DOUBLETS: Q, L (wk = '2' or T3 != 0? Wait: Q has T3=+-1/2, L has T3=+-1/2, wk='2')
# Right-handed weak SINGLETS (their LH conjugates): u^c, d^c, e^c, nu^c/singlet (wk = '1', T3 = 0)
# Conjugate mirrors: Qbar, Lbar (doublets of mirror), ubar, dbar, ebar
def hand_A(i):
    k = LA[i]['kind']
    wk = LA[i]['wk']
    if k in ('Q', 'L'): return f"LH-doublet({k})"
    if k in ('u^c', 'd^c', 'e^c', 'nu^c/singlet'): return f"RH-singlet({k})"
    if k in ('Qbar', 'Lbar'): return f"anti-doublet({k})"
    if k in ('ubar(u)', 'dbar', 'ebar'): return f"anti-singlet({k})"
    return f"gauge/other({k})"

def is_doublet_A(i): return LA[i]['wk'] == '2'
def is_singlet_A(i): return LA[i]['wk'] == '1' and LA[i]['kind'] in ('u^c', 'd^c', 'e^c', 'nu^c/singlet', 'ubar(u)', 'dbar', 'ebar')

def hand_B(i):
    cls = LB[i]['cls']; nm = LB[i]['name'] or cls; wk = str(LB[i].get('wk', ''))
    # Check T3 / wk in LB!
    t3 = LB[i]['T3']
    if cls in ('16', '-16'):
        return "doublet" if t3 != 0 else "singlet"
    return f"{cls}({nm})"

def orbits_of(p, subset=None):
    S_set = set(range(N) if subset is None else subset)
    seen_s = set(); orbs = []
    for i in (range(N) if subset is None else subset):
        if i in seen_s: continue
        o = [i]
        while int(p[o[-1]]) != i: o.append(int(p[o[-1]]))
        seen_s.update(o); orbs.append(o)
    return orbs

# ==============================================================================
# PART 1: Reading A on the 81 generation roots (W_7^3 rings & W_7 12-rings)
# ==============================================================================
say("\n=== READING A: 81 generation roots under W_7, W_7^3 (order 4), W_7^6 (order 2) ===")
assert set(int(pW7[i]) for i in set81) == set(set81), "set81 must be W7-invariant!"
orbs_W7_81 = orbits_of(pW7, set81)
say("W_7 orbit lengths inside 81:", sorted(len(o) for o in orbs_W7_81))

# Tabulate all W_7 12-rings inside set81:
orbs_12_81 = [o for o in orbs_W7_81 if len(o) == 12]
say(f"\nThe {len(orbs_12_81)} W_7 12-rings in set81 (48 roots): showing the 3 W_7^3 4-rings inside each 12-ring:")
for oi, o12 in enumerate(orbs_12_81):
    # W_7^3 orbits inside o12: o12[j], o12[j+3], o12[j+6], o12[j+9] (since step 3!)
    say(f"  12-ring #{oi} (root0={o12[0]}):")
    for j in range(3):
        r4 = [o12[(j + 3*t) % 12] for t in range(4)]
        desc = [f"{LA[r]['kind']}(Q={LA[r]['Q']},T3={LA[r]['T3']},c={LA[r]['col']},wk={LA[r]['wk']})" for r in r4]
        say(f"    W7^3 4-ring [{j}]: {desc}")
        # Also note W7^6 pairs: (0,2) and (1,3)!

# Also tabulate ALL W_7^3 orbits inside set81 (including 6-rings -> length 2 under W_7^3, 3-rings -> length 1!):
orbs_W73_81 = orbits_of(pW7_3, set81)
say(f"\nAll W_7^3 orbits inside set81 by length: {dict(collections.Counter(len(o) for o in orbs_W73_81))}")
len4_81 = [o for o in orbs_W73_81 if len(o) == 4]
swaps_doub_sing = 0; fixed_doub = 0; fixed_sing = 0; other_4 = 0
for o4 in len4_81:
    wks = [str(LA[r]['wk']) for r in o4]
    kinds4 = [LA[r]['kind'] for r in o4]
    if set(wks) == {'2', '1'}:
        swaps_doub_sing += 1
    elif set(wks) == {'2'}:
        fixed_doub += 1
    elif set(wks) == {'1'}:
        fixed_sing += 1
    else:
        other_4 += 1
say(f"  Summary of all {len(len4_81)} W_7^3 4-rings in set81:")
say(f"    mix doublet (wk=2) & singlet (wk=1): {swaps_doub_sing}; pure wk=2: {fixed_doub}; pure wk=1: {fixed_sing}; contains other: {other_4}")

# Wait: check W_7^6 (order 2) inside those 12 4-rings too! Does W_7^6 preserve doublet/singlet or swap them?
for idx_o, o4 in enumerate(len4_81):
    p02 = (o4[0], o4[2]); p13 = (o4[1], o4[3])
    say(f"    4-ring {idx_o:2d}: [{LA[o4[0]]['kind']}(T3={LA[o4[0]]['T3']},Q={LA[o4[0]]['Q']}) -> "
        f"{LA[o4[1]]['kind']}(T3={LA[o4[1]]['T3']},Q={LA[o4[1]]['Q']}) -> "
        f"{LA[o4[2]]['kind']}(T3={LA[o4[2]]['T3']},Q={LA[o4[2]]['Q']}) -> "
        f"{LA[o4[3]]['kind']}(T3={LA[o4[3]]['T3']},Q={LA[o4[3]]['Q']})]")

# Check ALL 240 roots in Reading A under W_7^3 and W_7^6:
say("\n=== READING A: ALL 240 roots under W_7^3 ===")
orbs_W7_all = orbits_of(pW7)
say("W_7 orbit lengths on all 240:", dict(collections.Counter(len(o) for o in orbs_W7_all)))
orbs_W73_all = orbits_of(pW7_3)
say("W_7^3 orbit lengths on all 240:", dict(collections.Counter(len(o) for o in orbs_W73_all)))
say("Does W_7^3 map ALL doublets to doublets? Sample of every unique kind-4-tuple on W_7^3 4-rings in 240:")
uniq_patterns_A = collections.Counter(tuple(f"{LA[r]['kind']}({LA[r]['wk']})" for r in o) for o in orbs_W73_all if len(o)==4)
for pat, cnt in uniq_patterns_A.items():
    say(f"  x{cnt:2d}: {pat}")

# ==============================================================================
# PART 2: Reading B (old labels) under BOTH W_7^3 (and W_7^6) AND H_7^3 (and conjugate g8 W7 g8^-1)!
# ==============================================================================
say("\n=== READING B (old labels): W_7^3, H_7^3, and (g8 W_7 g8^-1)^3 ===")
for op_name, p3, p12 in [
    ("W_7^3 (on old labels LB)", pW7_3, pW7),
    ("H_7^3 (on old labels LB)", pH7_3, pH7),
    ("(g8 W_7 g8^-1)^3 (on old labels LB)", pW7B_3, pW7B),
]:
    o12s = [o for o in orbits_of(p12) if len(o) == 12]
    o4s  = [o for o in orbits_of(p3)  if len(o) == 4]
    say(f"\n{op_name}: #12-rings={len(o12s)}, #4-rings={len(o4s)}, W12-orbits={dict(collections.Counter(len(o) for o in orbits_of(p12)))}")
    # Check 16 / -16 doublet vs singlet vs gauge preservation!
    pats = collections.Counter(tuple(f"{LB[r]['cls']}:{LB[r]['name'] or '?'}(T3={LB[r]['T3']},Q={LB[r]['Q']})" for r in o) for o in o4s)
    for pat, cnt in list(pats.items())[:12]:
        say(f"  x{cnt:2d}: {pat}")
    # Summarize chirality (matter copy > 0 vs mirror copy < 0 vs doublet T3!=0 vs singlet T3==0) across all 4-rings:
    def is_m(r): return str(LB[r]['cls']).startswith('matter')
    def is_doub_B(r): return is_m(r) and LB[r]['T3'] != 0
    def is_sing_B(r): return is_m(r) and LB[r]['T3'] == 0
    doub_sing_mix = sum(1 for o in o4s if any(is_doub_B(r) for r in o) and any(is_sing_B(r) for r in o))
    only_m_pos = sum(1 for o in o4s if all(is_m(r) and LB[r]['copy'] > 0 for r in o))
    only_m_neg = sum(1 for o in o4s if all(is_m(r) and LB[r]['copy'] < 0 for r in o))
    mix_m_nonm = sum(1 for o in o4s if any(is_m(r) for r in o) and any(not is_m(r) for r in o))
    only_doub_B = sum(1 for o in o4s if all(is_doub_B(r) for r in o))
    only_sing_B = sum(1 for o in o4s if all(is_sing_B(r) for r in o))
    say(f"  Mix matter-doublet & matter-singlet: {doub_sing_mix}/{len(o4s)}; pure doublet: {only_doub_B}; pure singlet: {only_sing_B}; pure +matter: {only_m_pos}; pure -matter: {only_m_neg}; mix matter with gauge/Higgs/X: {mix_m_nonm}")
    # Also check ALL 10 12-rings specifically (each contains 3 4-rings of W_7^3 / H_7^3!):
    say(f"  First 4 12-rings breakdown:")
    for o12 in o12s[:4]:
        say(f"    12-ring copies: {[LB[r]['copy'] for r in o12]}, names: {[LB[r]['name'] or LB[r]['cls'][:6] for r in o12]}")

RES["readingA_set81_patterns"] = [tuple(f"{LA[r]['kind']}(Q={LA[r]['Q']},T3={LA[r]['T3']})" for r in o) for o in len4_81]
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"\nDone in {time.time()-T0:.1f}s")
