"""Part H2:
1. Score all 10 pre-registered gluon-intermediate amplitude candidates (H2_01..H2_10) with both
   exact fixed-mass CKM scoring and lib84.py mode P.
2. Inspect the exact E8 leptoquark-intermediate paths (6 per side for leptons vs 4 for quarks)
   in paths.json: intermediates x, <x, u>, frames (f1, f2) on T and T'.
3. Score all 8 pre-registered lepton-side constructions (H2L_01..H2L_08) for PMNS mixing
   against sin^2 = (0.307, 0.546, 0.0220) (from memory / queue H2, flagged).
"""
import sys
import json
import math
import cmath
from collections import Counter
from fractions import Fraction as Fr
import numpy as np

sys.path.insert(0, '<local-path>')
from base import pair8, roots, kind, name, Mpset, neg, copy_of, colour, Tvec, Q3, Y6, T2
from common import C8

from scorer import score_both_methods, score_polished_scaled, F_U, F_D, electron_checks, sides_to_edges
from lib83 import Mz, lb, ratios, SR_E, RAT_E
from lib import pmns, SR

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)

def ip(v, w):
    return sum(Fr(v[i]) * C8[i][j] * Fr(w[j]) for i in range(8) for j in range(8) if C8[i][j])

u_vec = (0, Fr(1, 2), 0, 0, Fr(-1, 2), 0, 0, 0)
Tp = [5, 6, 10, 15, 10, 6, 3, 1]
def fp(v):
    return int(pair8(Tp, tuple(v)))

D = json.load(open('<local-path>'))
SD = ['(1, 2)', '(1, 3)', '(2, 3)']

tau = 2 * math.pi / 30
chord_arc = (1 - cmath.exp(-1j * tau)) / tau  # (1 - e^{-i tau})/tau

# ==============================================================================
# PART H2a: Gluon-intermediate paths (quarks have 2 per side, leptons have 0)
# ==============================================================================
say("=== H2a: Gluon-intermediate paths on T' and T ===")

def gluon_sum(X, sd, day, path_val_fn):
    tot = []
    for key, v in D.items():
        x, s, col = key.split('|')
        if x != X or s != sd:
            continue
        rows = [q for q in v['rows'] if (not q['boson']) and q['x'] == 'gluon']
        tot.append(sum(path_val_fn(q) for q in rows))
    return sum(tot) / len(tot)

def val_chord(q, day='fp'):
    f1 = fp(q['r1']) if day == 'fp' else q['f1']
    f2 = fp(q['r2']) if day == 'fp' else q['f2']
    return chord_arc * (f1 + f2)

h2a_cands = [
    ("H2_01_tri6_side", 1 / (2 * math.sqrt(6))),
    ("H2_02_tri6_each", 1 / math.sqrt(6)),
    ("H2_03_tri18_side", 1 / (2 * math.sqrt(18))),
    ("H2_04_tri18_each", 1 / math.sqrt(18)),
    ("H2_05_u_overlap_x", 0.0),  # <gluon, u> = 0 exact
    ("H2_06_u12_side", 1 / (2 * math.sqrt(12))),
    ("H2_07_u12_each", 1 / math.sqrt(12)),
    ("H2_08_side2", 1 / (2 * math.sqrt(2))),
    ("H2_09_matter16", 1 / (2 * math.sqrt(16))),
    ("H2_10_all28", 1 / (2 * math.sqrt(28))),
]

# Verify <gluon, u> = 0 on all gluons in E8
gluon_u_vals = sorted(set(ip(u_vec, r) for r in roots if kind(r) == 'gluon'))
say("Check <gluon, u> over all gluons in E8:", gluon_u_vals)

# Verify f1 + f2 == F on both T' and T for gluon paths
for X in ('u', 'd'):
    for sd in SD:
        for key, v in D.items():
            x, s, col = key.split('|')
            if x == X and s == sd:
                grows = [q for q in v['rows'] if (not q['boson']) and q['x'] == 'gluon']
                assert len(grows) == 2
                for q in grows:
                    assert q['f1'] + q['f2'] == v['F']
                    assert fp(q['r1']) + fp(q['r2']) == v['F']
say("Verified: all gluon-x paths (both T and T') have f1 + f2 == F exactly (2 paths/side for quarks, 0 for leptons).")

h2a_results = []
for nm, amp in h2a_cands:
    hu = sides_to_edges([1 + amp * gluon_sum('u', sd, 'fp', lambda q: val_chord(q, 'fp')) for sd in SD])
    hd = sides_to_edges([1 + amp * gluon_sum('d', sd, 'fp', lambda q: val_chord(q, 'fp')) for sd in SD])
    he = sides_to_edges([1 + amp * gluon_sum('e', sd, 'fp', lambda q: val_chord(q, 'fp')) for sd in SD])
    hnu = sides_to_edges([1 + amp * gluon_sum('nu', sd, 'fp', lambda q: val_chord(q, 'fp')) for sd in SD])
    assert np.allclose(he, 1.0) and np.allclose(hnu, 1.0)
    slope = amp * 2 * chord_arc
    ex, p1 = score_both_methods(hu, hd)
    say(f"  {nm:20s}: amp={amp:.6f}, net slope={slope.real:+.6f}{slope.imag:+.6f}i (|c|={abs(slope):.6f})"
        f" | EXACT: feasible={ex['exact']} chi2={ex['chi2']:.3f} max={ex['maxres']:.3f} hit={ex['hit']}"
        f" | LIB84-P: chi2={p1['chi2']:.3f} max={p1['maxres']:.3f} hit={p1['hit']}")
    h2a_results.append(dict(name=nm, amp=amp, net_slope=[slope.real, slope.imag],
                            exact_chi2=ex['chi2'], exact_max=ex['maxres'], exact_hit=ex['hit'],
                            p_chi2=p1['chi2'], p_max=p1['maxres'], p_hit=p1['hit']))

# ==============================================================================
# PART H2b: Inspect E8 leptoquark-intermediate paths (6 for leptons vs 4 for quarks)
# ==============================================================================
say("\n=== H2b: Inspecting E8 leptoquark-intermediate paths (leptons vs quarks) ===")
lq_u_vals = sorted(set(ip(u_vec, r) for r in roots if kind(r) == 'leptoquark'))
say("Values of <leptoquark, u> over all leptoquarks in E8:", lq_u_vals)

# Reconstruct exact paths to get intermediate x vector and <x, u>
def partner(e1, b):
    X = name(e1)
    c = [w for w in roots if w in Mpset and copy_of(w) == b and name(w) == {'u': 'uc', 'd': 'dc', 'e': 'ec', 'nu': 'nuc'}[X]
         and tuple(x + y for x, y in zip(e1, w)) in set(r for r in roots if kind(r) in ('higgs0', 'higgs+-') and Q3(r) == 0)]
    return c[0]

def get_lq_paths_exact():
    from base import add, sub, Mp, RS, Hset, SIDES
    out_paths = {}
    for X in ('u', 'd', 'e', 'nu'):
        for (a, b) in SIDES:
            for e1 in [v for v in Mp if name(v) == X and copy_of(v) == a]:
                e2 = partner(e1, b)
                r = add(e1, e2)
                Fval = int(pair8(Tvec, r))
                rows = []
                for r1 in roots:
                    r2 = sub(r, r1)
                    if r2 not in RS:
                        continue
                    x = sub(e1, r1)
                    if x != (0,)*8 and x in RS:
                        boson = (r1 not in Mpset and neg(r1) not in Mpset and r2 not in Mpset and neg(r2) not in Mpset)
                        if not boson and kind(x) == 'leptoquark':
                            rows.append(dict(
                                r1=r1, r2=r2, x=x,
                                n1=(name(r1) if r1 in Mpset else '-' + name(neg(r1))),
                                n2=(name(r2) if r2 in Mpset else '-' + name(neg(r2))),
                                f1=int(pair8(Tvec, r1)), f2=int(pair8(Tvec, r2)),
                                fp1=fp(r1), fp2=fp(r2),
                                fx=int(pair8(Tvec, x)), fpx=fp(x),
                                xu=float(ip(u_vec, x)),
                                r1u=float(ip(u_vec, r1)), r2u=float(ip(u_vec, r2)),
                                Qx=float(Fr(Q3(x), 3)), Yx=float(Fr(Y6(x), 6)), T3x=float(Fr(T2(x), 2)),
                            ))
                out_paths[(X, (a, b), colour(e1))] = (Fval, rows)
    return out_paths

LQP = get_lq_paths_exact()
for X in ('u', 'nu', 'd', 'e'):
    sd = (1, 2)
    cols = sorted(k[2] for k in LQP if k[0] == X and k[1] == sd)
    c0_col = cols[0]
    Fval, rows = LQP[(X, sd, c0_col)]
    say(f"  {X:2s} side (1,2) col={c0_col} F={Fval:+d}: {len(rows)} lq-x paths:")
    for q in sorted(rows, key=lambda t: (t['n1'], t['fp1'], t['xu'])):
        say(f"    {q['n1']:>4s} -> x(Q={q['Qx']:+.2f},T3={q['T3x']:+.1f},<x,u>={q['xu']:+.1f},f={q['fx']:+d},f'={q['fpx']:+d}) -> {q['n2']:>4s} "
            f"f=({q['f1']:+d},{q['f2']:+d}) f'=({q['fp1']:+d},{q['fp2']:+d})")

# Compare lepton vs colour-averaged quark leptoquark-x paths on each side
say("\n--- Lepton minus colour-averaged quark on leptoquark-x paths ---")
for (Q, L) in (('u', 'nu'), ('d', 'e')):
    for sd in [(1, 2), (1, 3), (2, 3)]:
        cq_T = Counter(); cq_Tp = Counter()
        for k, (Fv, rows) in LQP.items():
            if k[0] == Q and k[1] == sd:
                for q in rows:
                    cq_T[(q['f1'], q['f2'], q['xu'], q['n1'], q['n2'])] += Fr(1, 3)
                    cq_Tp[(q['fp1'], q['fp2'], q['xu'], q['n1'], q['n2'])] += Fr(1, 3)
        cl_T = Counter(); cl_Tp = Counter()
        _, lrows = LQP[(L, sd, (0, 0))]
        for q in lrows:
            cl_T[(q['f1'], q['f2'], q['xu'], q['n1'], q['n2'])] += 1
            cl_Tp[(q['fp1'], q['fp2'], q['xu'], q['n1'], q['n2'])] += 1
        # Also compare just (fp1, fp2, xu)
        cq_fp = Counter(); cl_fp = Counter()
        for k, (Fv, rows) in LQP.items():
            if k[0] == Q and k[1] == sd:
                for q in rows:
                    cq_fp[(q['fp1'], q['fp2'], q['xu'])] += Fr(1, 3)
        for q in lrows:
            cl_fp[(q['fp1'], q['fp2'], q['xu'])] += 1
        diff_fp = {k: cl_fp[k] - cq_fp[k] for k in set(cl_fp) | set(cq_fp) if cl_fp[k] != cq_fp[k]}
        # Also ignore xu, just (fp1, fp2)
        cq_f = Counter(); cl_f = Counter()
        for k, (Fv, rows) in LQP.items():
            if k[0] == Q and k[1] == sd:
                for q in rows:
                    cq_f[(q['fp1'], q['fp2'])] += Fr(1, 3)
        for q in lrows:
            cl_f[(q['fp1'], q['fp2'])] += 1
        diff_f = {k: cl_f[k] - cq_f[k] for k in set(cl_f) | set(cq_f) if cl_f[k] != cq_f[k]}
        say(f"  {L} - {Q} side {sd}: diff in (fp1,fp2,<x,u>): { {k: str(v) for k, v in sorted(diff_fp.items())} }")
        say(f"           diff in (fp1,fp2) only: { {k: str(v) for k, v in sorted(diff_f.items())} }")

# ==============================================================================
# PART H2b: Compute PMNS mixing for all 8 pre-registered lepton candidates
# ==============================================================================
import itertools
from lib83 import SR_from_masses, ME, MMU, MTAU, sector_solutions, zs
from lib84 import BRANCHES

# Targets and uncertainties below are FROM MEMORY / UNVERIFIED (flagged explicitly per rules):
#   central values (0.307, 0.546, 0.0220) from QUEUE.md H2 (from memory);
#   uncertainties (0.013, 0.020, 0.0007) and dm21/dm31 ~ 0.0296 from memory (unverified).
PMNS_TARGET = (0.307, 0.546, 0.0220)
PMNS_SIG_MEM = (0.013, 0.020, 0.0007)
DM_RATIO_MEM = 0.0296

say("\n=== H2b: PMNS Lepton Mixing ===")
say("  FLAGGED (from memory, unverified): targets sin^2 = (0.307, 0.546, 0.0220),"
    " sigmas = (0.013, 0.020, 0.0007), dm21/dm31 ~ 0.0296")

ca = (1 - cmath.exp(-1j * tau)) / (tau * math.sqrt(12))
BR_SIGNS = {'+++': (1, 1, 1), '-++': (-1, 1, 1), '+-+': (1, -1, 1), '--+': (-1, -1, 1)}
SR_E_BR = {br: SR_from_masses([ME/MTAU, MMU/MTAU, 1], BR_SIGNS[br])[:2] for br in BRANCHES}
PERMS = list(itertools.permutations([0, 1, 2]))

def fit_e_on_hd(hd):
    """Find (A_e, delta_e) holding exact charged-lepton mass ratios on Koide branch +++ nearest 2/9."""
    SS = float(np.sum(np.abs(hd)**2))
    Pp = complex(np.prod(hd))
    sE = math.sqrt(SR_E[0] / SS)
    xx = SR_E[1] / (sE**3 * abs(Pp))
    if abs(xx) > 1:
        return None
    dE = min(
        ((cmath.phase(Pp) - sg * math.acos(xx) + 2 * math.pi * k) / 3 for sg in (1, -1) for k in range(3)),
        key=lambda d: abs(((d - 2/9 + math.pi) % (2 * math.pi)) - math.pi)
    )
    return 2 * sE, dE, Mz(sE * cmath.exp(-1j * dE) * hd)

def all_e_matrices(he):
    """All exact-mass charged-lepton matrices across the 4 sign branches and 6 (s, delta) solutions."""
    out_e = []
    for br in BRANCHES:
        S0, R0 = SR_E_BR[br]
        for (se, de, ex) in sector_solutions(he, S0, R0):
            if ex:
                Me = Mz(zs(se, de, he))
                Ue, me = lb(Me)
                out_e.append((br, 2 * se, de, Ue, me))
    return out_e

def batch_mn_grid(hnu, A_grid, d_grid):
    """Batched eigendecomposition of M_nu over (len(A_grid)*len(d_grid)) grid."""
    AA, DD = np.meshgrid(A_grid, d_grid, indexing='ij')
    aa = AA.ravel(); dd = DD.ravel()
    z = (aa / 2.0 * np.exp(-1j * dd))[:, None] * hnu[None, :]
    N = len(aa)
    M = np.zeros((N, 3, 3), dtype=complex)
    M[:, 0, 0] = 1.0; M[:, 1, 1] = 1.0; M[:, 2, 2] = 1.0
    M[:, 0, 1] = z[:, 0]; M[:, 1, 0] = np.conj(z[:, 0])
    M[:, 1, 2] = z[:, 1]; M[:, 2, 1] = np.conj(z[:, 1])
    M[:, 2, 0] = z[:, 2]; M[:, 0, 2] = np.conj(z[:, 2])
    ev, Un = np.linalg.eigh(M @ np.conj(M.transpose(0, 2, 1)))
    return aa, dd, ev, Un

A_SCAN = np.linspace(0.2, 2.2, 41)
D_SCAN = np.linspace(-math.pi/3, math.pi/3, 181)

def scan_pmns(Ue, hnu):
    """Batched scan over (A_SCAN x D_SCAN): returns best NO and best-with-dm21/dm31."""
    aa, dd, ev, Un = batch_mn_grid(hnu, A_SCAN, D_SCAN)
    U = np.einsum('ji,njk->nik', Ue.conj(), Un)
    s13 = np.abs(U[:, 0, 2])**2
    denom = np.maximum(1.0 - s13, 1e-15)
    s12 = np.abs(U[:, 0, 1])**2 / denom
    s23 = np.abs(U[:, 1, 2])**2 / denom
    dm_rat = (ev[:, 1] - ev[:, 0]) / np.maximum(ev[:, 2] - ev[:, 0], 1e-15)
    dist = np.sqrt(
        ((s12 - PMNS_TARGET[0]) / PMNS_SIG_MEM[0])**2
        + ((s23 - PMNS_TARGET[1]) / PMNS_SIG_MEM[1])**2
        + ((s13 - PMNS_TARGET[2]) / PMNS_SIG_MEM[2])**2
    )
    i0 = int(np.argmin(dist))
    b0 = (float(dist[i0]), float(aa[i0]), float(dd[i0]), float(s12[i0]), float(s23[i0]), float(s13[i0]), float(dm_rat[i0]))
    mask_dm = np.abs(dm_rat - DM_RATIO_MEM) < 0.005
    if np.any(mask_dm):
        idxs = np.where(mask_dm)[0]
        idm = idxs[int(np.argmin(dist[idxs]))]
        bd = (float(dist[idm]), float(aa[idm]), float(dd[idm]), float(s12[idm]), float(s23[idm]), float(s13[idm]), float(dm_rat[idm]))
    else:
        bd = None
    return b0, bd, aa, dd, ev, Un

def scan_pmns_all_perms_branches(he, hnu):
    """Unrestricted scan over all 4 electron branches x all 6 neutrino permutations x (A_SCAN x D_SCAN)."""
    e_list = all_e_matrices(he)
    aa, dd, ev, Un = batch_mn_grid(hnu, A_SCAN, D_SCAN)
    best = None
    for br, Ae, de, Ue, _ in e_list:
        U0 = np.einsum('ji,njk->nik', Ue.conj(), Un)
        for perm in PERMS:
            Up = U0[:, :, perm]
            s13 = np.abs(Up[:, 0, 2])**2
            denom = np.maximum(1.0 - s13, 1e-15)
            s12 = np.abs(Up[:, 0, 1])**2 / denom
            s23 = np.abs(Up[:, 1, 2])**2 / denom
            dist = np.sqrt(
                ((s12 - PMNS_TARGET[0]) / PMNS_SIG_MEM[0])**2
                + ((s23 - PMNS_TARGET[1]) / PMNS_SIG_MEM[1])**2
                + ((s13 - PMNS_TARGET[2]) / PMNS_SIG_MEM[2])**2
            )
            i0 = int(np.argmin(dist))
            d0 = float(dist[i0])
            if best is None or d0 < best[0]:
                best = (d0, br, perm, float(aa[i0]), float(dd[i0]), float(s12[i0]), float(s23[i0]), float(s13[i0]))
    return best

def eval_pmns_case(label, hnu, he, e_mode='fit'):
    """Evaluate PMNS at fixed neutrino forms, NO +++ scan, and all-branch/all-perm unrestricted scan."""
    say(f"\n--- {label} ---")
    say(f"  h_nu = {np.round(hnu, 5)}, h_e = {np.round(he, 5)}")
    if e_mode == 'koide_exact':
        Ae, de = math.sqrt(2), 2/9
        Me = Mz((Ae/2) * cmath.exp(-1j * de) * he)
        say(f"  e exact Koide (sqrt2, 2/9): ratios={np.round(ratios(lb(Me)[1]), 7)} (target {np.round(RAT_E, 7)})")
    else:
        fit = fit_e_on_hd(he)
        if fit is None:
            say("  e cannot fit Koide branch exact masses (|x|>1)!")
            return None
        Ae, de, Me = fit
        say(f"  e mass-fitted Koide branch: (A_e, delta_e)=({Ae:.5f}, {de:.5f}), ratios={np.round(ratios(lb(Me)[1]), 7)}")

    out_entry = dict(label=label, Ae=Ae, de=de)
    for nm, (An, dn) in [("dossier (sqrt2, 0.4783)", (math.sqrt(2), 0.4783)), ("Koide (sqrt2, 2/9)", (math.sqrt(2), 2/9))]:
        Mn = Mz((An/2) * cmath.exp(-1j * dn) * hnu)
        r = pmns(Me, Mn)
        dm_rat = (r['mn'][1] - r['mn'][0]) / max(r['mn'][2] - r['mn'][0], 1e-15)
        say(f"  nu {nm:24s}: sin^2=({r['s12']:.4f}, {r['s23']:.4f}, {r['s13']:.5f}), dm21/dm31={dm_rat:.5f}")
        out_entry[nm] = [r['s12'], r['s23'], r['s13'], dm_rat]

    Ue, _ = lb(Me)
    b0, bd, _, _, _, _ = scan_pmns(Ue, hnu)
    say(f"  NO +++ scan (41x181) nearest PMNS: dist={b0[0]:.2f} sig (memory) at (A={b0[1]:.3f}, d={b0[2]:.4f}):"
        f" sin^2=({b0[3]:.4f}, {b0[4]:.4f}, {b0[5]:.5f}), dm21/dm31={b0[6]:.4f}")
    if bd is not None:
        say(f"  NO +++ scan w/ dm21/dm31 in [0.0246,0.0346]: dist={bd[0]:.2f} sig at (A={bd[1]:.3f}, d={bd[2]:.4f}):"
            f" sin^2=({bd[3]:.4f}, {bd[4]:.4f}, {bd[5]:.5f}), dm21/dm31={bd[6]:.4f}")
    else:
        say("  NO +++ scan w/ dm21/dm31 in [0.0246,0.0346]: NONE found in grid")

    bu = scan_pmns_all_perms_branches(he, hnu)
    say(f"  unrestricted (all 4 e-branches x all 6 nu-perms): dist={bu[0]:.2f} sig at br={bu[1]}, perm={bu[2]},"
        f" (A={bu[3]:.3f}, d={bu[4]:.4f}) sin^2=({bu[5]:.4f}, {bu[6]:.4f}, {bu[7]:.5f})")
    out_entry['scan_best'] = list(b0)
    out_entry['scan_best_dm'] = list(bd) if bd is not None else None
    out_entry['unrestricted_best'] = [bu[0], bu[1], list(bu[2]), bu[3], bu[4], bu[5], bu[6], bu[7]]
    return out_entry

hnu_ca = 1 + ca * F_U
he_ca = 1 + ca * F_D
h_one = np.ones(3, complex)

pmns_results = []
# H2L_01: both get 1 + ca F, e at (sqrt2, 2/9) (note: breaks e masses!)
pmns_results.append(eval_pmns_case("H2L_01_both_ca_koide (e masses broken)", hnu_ca, he_ca, e_mode='koide_exact'))
# H2L_02: both get 1 + ca F, e mass-fitted
pmns_results.append(eval_pmns_case("H2L_02_both_ca_efit", hnu_ca, he_ca, e_mode='fit'))
# H2L_03: ONLY nu gets 1 + ca F_u, e stays at 1 (Koide exact!)
pmns_results.append(eval_pmns_case("H2L_03_only_nu_ca (e stays 1, Koide exact)", hnu_ca, h_one, e_mode='koide_exact'))
# H2L_04: ONLY e gets 1 + ca F_d (mass-fitted), nu stays at 1
pmns_results.append(eval_pmns_case("H2L_04_only_e_ca (nu stays 1)", h_one, he_ca, e_mode='fit'))

# H2L_05: actual (lepton - <quark>) difference on leptoquark-x paths on T', weight 1/(2 sqrt12) * chord_arc * (fp1 + fp2)
def lq_diff_amount(L, Q, val_fn, amp=1/(2*math.sqrt(12)), use_u_weight=False):
    res = []
    for sd in [(1, 2), (1, 3), (2, 3)]:
        _, lrows = LQP[(L, sd, (0, 0))]
        sl = sum((q['xu'] if use_u_weight else 1.0) * val_fn(q) for q in lrows)
        q_cols = [k[2] for k in LQP if k[0] == Q and k[1] == sd]
        sq = sum(sum((q['xu'] if use_u_weight else 1.0) * val_fn(q) for q in LQP[(Q, sd, col)][1]) for col in q_cols) / len(q_cols)
        res.append(1 + amp * (sl - sq))
    return sides_to_edges(res)

hnu_l5 = lq_diff_amount('nu', 'u', lambda q: chord_arc * (q['fp1'] + q['fp2']))
he_l5 = lq_diff_amount('e', 'd', lambda q: chord_arc * (q['fp1'] + q['fp2']))
pmns_results.append(eval_pmns_case("H2L_05_lq_diff_exact_chord (fp1+fp2)", hnu_l5, he_l5, e_mode='fit'))

# H2L_06: full scan over ALL 36 (phase x value x amp) rules on T' and 36 on T, scanning (A_nu, delta_nu) for each!
PH = {
    'tick': lambda f: cmath.exp(-1j * tau * f),
    'half': lambda f: cmath.exp(-1j * tau / 2 * f),
    'kappa': lambda f: cmath.exp(-1j * (2/3) * f),
}
best_l6_no = []
best_l6_unr = []
for day_lbl, k1, k2 in [("T'", 'fp1', 'fp2'), ("T", 'f1', 'f2')]:
    for ph_n, pfn in PH.items():
        for vn, vfn in [
            ('prod', lambda q, k1=k1, k2=k2, pfn=pfn: pfn(q[k1]) * pfn(q[k2])),
            ('first', lambda q, k1=k1, pfn=pfn: pfn(q[k1])),
            ('second', lambda q, k2=k2, pfn=pfn: pfn(q[k2])),
            ('diff', lambda q, k1=k1, k2=k2, pfn=pfn: pfn(q[k1] - q[k2])),
        ]:
            for an, amp in [('1/(2sqrt12)', 1/(2*math.sqrt(12))), ('1/sqrt12', 1/math.sqrt(12)), ('1/2', 0.5)]:
                hnu_t = lq_diff_amount('nu', 'u', vfn, amp=amp)
                he_t = lq_diff_amount('e', 'd', vfn, amp=amp)
                fit = fit_e_on_hd(he_t)
                if fit is not None:
                    _, _, Me_t = fit
                    Ue_t, _ = lb(Me_t)
                    b0_t, _, _, _, _, _ = scan_pmns(Ue_t, hnu_t)
                    best_l6_no.append((b0_t[0], day_lbl, ph_n, vn, an, b0_t, hnu_t, he_t))
                bu_t = scan_pmns_all_perms_branches(he_t, hnu_t)
                if bu_t is not None:
                    best_l6_unr.append((bu_t[0], day_lbl, ph_n, vn, an, bu_t, hnu_t, he_t))

best_l6_no.sort(key=lambda x: x[0])
best_l6_unr.sort(key=lambda x: x[0])
say("\n--- H2L_06_lq_diff_tick: full (A_nu, delta_nu) scan across ALL 36 rules on T' and 36 on T ---")
say("  Top 5 under NO +++ electron:")
for row in best_l6_no[:5]:
    b0_t = row[5]
    say(f"    day={row[1]} {row[2]} {row[3]} a={row[4]}: dist={row[0]:.2f} sig (A={b0_t[1]:.3f},d={b0_t[2]:.4f}) sin^2=({b0_t[3]:.4f}, {b0_t[4]:.4f}, {b0_t[5]:.5f})")
say("  Top 5 unrestricted (all 4 e-branches x all 6 nu-perms):")
for row in best_l6_unr[:5]:
    bu_t = row[5]
    say(f"    day={row[1]} {row[2]} {row[3]} a={row[4]}: dist={row[0]:.2f} sig br={bu_t[1]} perm={bu_t[2]} sin^2=({bu_t[5]:.4f}, {bu_t[6]:.4f}, {bu_t[7]:.5f})")
if best_l6_no:
    b6 = best_l6_no[0]
    pmns_results.append(eval_pmns_case(f"H2L_06_best_NO ({b6[1]} {b6[2]} {b6[3]} a={b6[4]})", b6[6], b6[7], e_mode='fit'))

# H2L_07: <x, u> weighted on leptoquark-x path difference
hnu_l7 = lq_diff_amount('nu', 'u', lambda q: chord_arc * (q['fp1'] + q['fp2']), use_u_weight=True)
he_l7 = lq_diff_amount('e', 'd', lambda q: chord_arc * (q['fp1'] + q['fp2']), use_u_weight=True)
say("\nCheck H2L_07 <x,u> weighted (lq diff): h_nu =", np.round(hnu_l7, 5), ", h_e =", np.round(he_l7, 5))
pmns_results.append(eval_pmns_case("H2L_07_lq_diff_u_weight", hnu_l7, he_l7, e_mode='fit'))

# H2L_08: opposite / conjugate signs (1 + ca F_u, 1 - ca F_d) and (1 + conj(ca) F_u, 1 + ca F_d)
pmns_results.append(eval_pmns_case("H2L_08a_opp_sign (nu: 1+ca F, e: 1-ca F)", 1 + ca * F_U, 1 - ca * F_D, e_mode='fit'))
pmns_results.append(eval_pmns_case("H2L_08b_conj_nu (nu: 1+conj(ca) F, e: 1+ca F)", 1 + ca.conjugate() * F_U, 1 + ca * F_D, e_mode='fit'))
pmns_results.append(eval_pmns_case("H2L_08c_both_minus (nu: 1-ca F, e: 1-ca F)", 1 - ca * F_U, 1 - ca * F_D, e_mode='fit'))

with open('<local-path>', 'w') as f:
    json.dump(dict(h2a=h2a_results, h2b=[x for x in pmns_results if x is not None]), f, indent=2)
with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
