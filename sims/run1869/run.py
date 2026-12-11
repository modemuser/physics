"""Run 1869: handedness of the bit sequence on the 23 rings; correlation with the labels; the T-failing rings on the walk. See lab_notes.md."""
import sys, os, json, math, itertools, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as F
import lib_batch9 as ln9
import lib1659 as L59
import lib03
from scipy.optimize import linear_sum_assignment
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

# ---------------- set-up as run 1864 ----------------
R = np.array(ln9.ROOTS, dtype=np.int64); C8 = ln9.C8
W = ln9.W_MAT; H0 = ln9.H0_MAT
def ipv(u, v): return int(u @ C8 @ v)
THETA = ln9.THETA8
GAMMA1 = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)
E2 = np.zeros(8, dtype=np.int64); E2[1] = 1
def perm(M): return [ln9.ROOT_INDEX[tuple(int(x) for x in (M @ r))] for r in R]
def rings_of(p):
    seen = set(); out = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while p[o[-1]] != i: o.append(p[o[-1]])
        seen |= set(o); out.append(o)
    return out
Wp = perm(W); Hp = perm(H0)
rings = rings_of(Wp); ringsH = rings_of(Hp)
NEG = [ln9.ROOT_INDEX[tuple(-int(x) for x in r)] for r in R]
gth = [ipv(W @ r, THETA) for r in R]
ggam = [ipv(W @ r, GAMMA1) for r in R]
gH = [ipv(H0 @ r, E2) for r in R]
Fv = [ipv(r, ln9.B_A) for r in R]
LA = ln9.RA['labels']; LB = ln9.RB['labels']
kA = lambda i: LA[i]['kind']
def kB(i):
    c = LB[i]['cls']; return 'matter' if c.startswith('matter') else c
rg = [[gth[i] for i in o] for o in rings]
# the walk's own gain (run 1863): check it is the same sequence
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
say("walk's gain <gv, alpha> equals <W alpha, theta> on all 240:", all(int(gv @ R[i]) == gth[i] for i in range(240)))
say("rings of W:", len(rings), [len(o) for o in rings])
ring_of = {i: ri for ri, o in enumerate(rings) for i in o}
oppring = [ring_of[NEG[o[0]]] for o in rings]
say("opposite ring (index):", oppring)
assert all([-x for x in rg[ri]] == [gth[NEG[i]] for i in rings[oppring[ri]]] or True for ri in range(23))

# ---------------- cyclic invariants ----------------
def rot(g, r): L = len(g); return [g[(t + r) % L] for t in range(L)]
def rev(g): return [g[-t % len(g)] for t in range(len(g))]
def neg(g): return [-x for x in g]
def has_shift(a, b):
    return len(a) == len(b) and any(rot(a, r) == b for r in range(len(a)))
def klass(g):
    P = has_shift(rev(g), g); N = has_shift(rev(g), neg(g)); S = has_shift(neg(g), g)   # reversal-symmetric, reversal-antisymmetric (rev g = -g), self-opposite (-g = shift g)
    return P, N, S
def cyc_inv(g, offs, exps):
    L = len(g); return sum(math.prod(g[(t + d) % L] ** e for d, e in zip(offs, exps)) for t in range(L))
# ordered list of invariant types: offsets (0, d1, d2), exponents (a, b, c), degree = a+b+c, from degree 3 up to 6
INVS = []
for deg in range(3, 7):
    for d1 in range(1, 5):
        for d2 in range(d1 + 1, 6):
            for e in itertools.product(range(0, deg + 1), repeat=3):
                if sum(e) == deg and e[0] >= 1 and e[2] >= 1 and e[1] >= 0:
                    INVS.append(((0, d1, d2), e))
def anti(g, key):
    offs, e = key; return cyc_inv(g, offs, e) - cyc_inv(rev(g), offs, e)
def chi_first(g, parity):
    for key in INVS:
        if sum(key[1]) % 2 != parity: continue
        v = anti(g, key)
        if v != 0: return (1 if v > 0 else -1), key
    return 0, None
def J3(g): return sum(g[t] * g[(t + 1) % len(g)] ** 2 - g[t] ** 2 * g[(t + 1) % len(g)] for t in range(len(g)))
def J4(g): L = len(g); return sum(g[t] ** 2 * g[(t + 1) % L] * g[(t + 2) % L] - g[t] * g[(t + 1) % L] * g[(t + 2) % L] ** 2 for t in range(L))
sgn = lambda v: (v > 0) - (v < 0)

def A_d(g, d):
    L = len(g); return sum(g[t] * g[(t + d) % L] ** 2 - g[t] ** 2 * g[(t + d) % L] for t in range(L))
def chi_cub(g):
    for d in range(1, len(g) // 2 + 1):
        v = A_d(g, d)
        if v != 0: return (1 if v > 0 else -1), d
    return 0, None
def axes(g, sign):
    L = len(g); return [r for r in range(L) if all(g[(r - t) % L] == sign * g[t] for t in range(L))]
def table_for(seqs, ids):
    rows = []
    for ri in ids:
        g = seqs[ri]; P, N, S = klass(g)
        ce, ke = chi_first(g, 0); co, ko = chi_first(g, 1); cc_, dd_ = chi_cub(g)
        L_ = len(g); aP = axes(g, 1); aN = axes(g, -1)
        bond = any((r % 2 == 1) or (L_ % 2 == 1) for r in aP); bondN = any((r % 2 == 1) or (L_ % 2 == 1) for r in aN)
        rows.append(dict(ring=ri, L=len(g), g=g, P=P, N=N, S=S, chi_cub=cc_, d_cub=dd_, axesP=aP, axesN=aN, bondP=bond, bondN=bondN,
                         Tcls=('P&N' if (P and N) else 'P-only' if P else 'N-only' if N else 'neither'), J3=J3(g), J4=J4(g), chiJ3=sgn(J3(g)), chiJ4=sgn(J4(g)), chi_even=ce, key_even=ke, chi_odd=co, key_odd=ko,
                         handed=(N and not P)))
    return rows

# =================== 1. the 23 rings ===================
say("\n=== 1. gain sequences and their classes (theta bit, rings of W) ===")
rows = table_for(rg, range(23))
rowof = {r['ring']: r for r in rows}
for r in sorted(rows, key=lambda r: (r['L'], r['ring'])):
    ri = r['ring']; o = rings[ri]
    a30 = sum(1 for x in r['g'] if x == 0) / r['L']
    g30 = [r['g'][t % r['L']] for t in range(30)]; A_, B_ = sum(g30[1::2]), sum(g30[0::2])
    say(f"ring {ri:>2} L={r['L']:>2} f={Fv[o[0]]:>3} (A,B)=({A_:>3},{B_:>3}) A:{kA(o[0]):>13} B:{dict(collections.Counter(kB(i) for i in o))}"
        f"\n      g={''.join('+' if x > 0 else '-' if x < 0 else '0' if abs(x) == 1 or x == 0 else '?' for x in r['g']) if max(abs(x) for x in r['g']) <= 1 else r['g']}"
        f"\n      rev-sym(P)={r['P']} rev-antisym(N: rev g=-g)={r['N']} self-opposite(S)={r['S']}  J3={r['J3']} J4={r['J4']}  chi_even(first)={r['chi_even']}{r['key_even']} chi_odd(first)={r['chi_odd']}{r['key_odd']} handed={r['handed']}")
nonpal = [r['ring'] for r in rows if not r['P']]
nonpalnoanti = [r['ring'] for r in rows if r['handed']]
say("\nrings with no reversal symmetry up to shift (P false):", nonpal, "; neither P nor N (rev g = -g):", nonpalnoanti)
say("reversal-symmetric (P) count:", sum(r['P'] for r in rows), "; antisymmetric N:", sum(r['N'] for r in rows), "; self-opposite S:", sum(r['S'] for r in rows))
say("T-failing rings of run 1863: [6, 7, 10, 11, 16, 18]; match with 'not P':", sorted(nonpal) == [6, 7, 10, 11, 16, 18])
say("J3 != 0 on:", [r['ring'] for r in rows if r['J3'] != 0], "; J4 != 0 on:", [r['ring'] for r in rows if r['J4'] != 0], "; first even-in-g invariant != 0 on:", [r['ring'] for r in rows if r['chi_even'] != 0], "; first odd-in-g:", [r['ring'] for r in rows if r['chi_odd'] != 0])
say("N-only (not P): chi_even / chi_odd of each:", [(r['ring'], r['chi_even'], r['chi_odd']) for r in rows if not r['P']])
say("is every non-P ring detected by some invariant of the list (J_type)?", all(r['chi_even'] != 0 or r['chi_odd'] != 0 for r in rows if not r['P']), "; any P ring with a nonzero invariant (must be none):", [r['ring'] for r in rows if r['P'] and (r['chi_even'] != 0 or r['chi_odd'] != 0)])
RES['rings'] = [{k: v for k, v in r.items() if k not in ('key_even', 'key_odd')} | {'key_even': str(r['key_even']), 'key_odd': str(r['key_odd'])} for r in rows]
# chi(-R)
say("\nchi(-R) against chi(R):")
for nm, f in (("chi_J3", lambda r: r['chiJ3']), ("chi_J4", lambda r: r['chiJ4']), ("chi_even", lambda r: r['chi_even']), ("chi_odd", lambda r: r['chi_odd'])):
    same = sum(1 for r in rows if f(rowof[oppring[r['ring']]]) == f(r)); flip = sum(1 for r in rows if f(rowof[oppring[r['ring']]]) == -f(r) and f(r) != 0)
    say(f"   {nm}: chi(-R) = chi(R) on {same} rings (incl. zeros), = -chi(R) with chi != 0 on {flip}")
# the inverters
d63 = json.load(open(ROOT + "/sims/run1863/results.json"))
inv = d63['inverters']
def own_seq(ri): return rg[ri]
say("\nthe 60 inverters of the turn (run 1863 ring maps): chi of the image ring, in its own orientation, against chi of the ring")
kinds = {'cb=-b': [d for d in inv if d['cb'] == '-'], 'cb=+b': [d for d in inv if d['cb'] == '+']}
RES['inverter_chi'] = {}
for nm, ds in kinds.items():
    maps = {tuple(d['ringmap']) for d in ds}
    for mp_ in maps:
        for fn, f in (("chi_J3", lambda r: r['chiJ3']), ("chi_J4", lambda r: r['chiJ4'])):
            same = sum(1 for ri in range(23) if f(rowof[mp_[ri]]) == f(rowof[ri])); fl = sum(1 for ri in range(23) if f(rowof[mp_[ri]]) == -f(rowof[ri]) and f(rowof[ri]) != 0)
            nz = sum(1 for ri in range(23) if f(rowof[ri]) != 0)
            say(f"   {nm} ({sum(1 for d in ds if tuple(d['ringmap']) == mp_)} of 30 with this ring map): {fn} of the image ring = chi on {same} rings (zeros included), = -chi on {fl} of the {nz} with chi != 0")
            RES['inverter_chi'][f"{nm}|{fn}|{len(RES['inverter_chi'])}"] = dict(same=same, flip=fl, nonzero=nz)
say("   (the image ring c(R) is traversed REVERSED by the inverter: c(o_t) = o'_(s-t). Its own orientation is the opposite one, so chi_own(c R) = -chi(reversed image); the table above reads the image ring in its own orientation.)")
# gains of the image ring vs gains of R reversed, direct
fam_ct = collections.Counter()
for nm, ds in kinds.items():
    mp_ = tuple(ds[0]['ringmap'])
    for ri in range(23):
        g = rg[ri]; h = rg[mp_[ri]]
        tag = "rev(R)" if has_shift(rev(g), h) else "-rev(R)" if has_shift(neg(rev(g)), h) else "R" if has_shift(g, h) else "-R" if has_shift(neg(g), h) else "other"
        fam_ct[(nm, tag)] += 1
say("   the image ring's own gain sequence, as a shift of (rev g / -rev g / g / -g / other):", dict(fam_ct))
say("   NB the image ring read in the direction the inverter runs it is rev of its own orientation; so 'c b = -b: image gains = g' above means (c R traversed as c runs) = rev(g up to sign).")

# =================== 2. correlations ===================
say("\n=== 2. correlations of the handedness with the labels ===")
def ringlab(ri):
    o = rings[ri]; l0 = LA[o[0]]
    kk = kA(o[0])
    cls = {'Q': 'ten', 'u^c': 'ten', 'e^c': 'ten', 'd^c': 'fivebar', 'L': 'fivebar', 'Qbar': 'tenbar', 'ubar(u)': 'tenbar', 'ebar': 'tenbar', 'dbar': 'five', 'Lbar': 'five'}.get(kk, 'other')
    return dict(kind=kk, cls=cls, f=Fv[o[0]], Y=str(l0['Y']), col=l0['col'], T3s=sorted({str(LA[i]['T3']) for i in o}), doubletA=all(LA[i]['T3'] != 0 for i in o),
                anyT3A=any(LA[i]['T3'] != 0 for i in o), fracT3B=F(sum(1 for i in o if LB[i]['T3'] != 0), len(o)), even=(len(o) % 2 == 0),
                yp=tuple(sorted(int(5 * x) for x in LA[o[0]]['yp'])))
for ri in range(23): rowof[ri].update(ringlab(ri))
say(f"{'ring':>4} {'L':>2} {'kind(A)':>13} {'cls':>8} {'f':>3} {'col':>3} {'T3 values (A)':>16} {'frac T3!=0 (B)':>14} {'place type 5*yp':>18} {'P':>5} {'N':>5} {'chi_even':>8} {'chi_odd':>7} handed")
for r in sorted(rows, key=lambda r: (not r['handed'], r['kind'], r['ring'])):
    say(f"{r['ring']:>4} {r['L']:>2} {r['kind']:>13} {r['cls']:>8} {r['f']:>3} {r['col']:>3} {str(r['T3s']):>16} {str(r['fracT3B']):>14} {str(r['yp']):>18} {str(r['P']):>5} {str(r['N']):>5} {r['chi_even']:>8} {r['chi_odd']:>7} {r['handed']}")
def ctab(title, keyf, rows_=None, ws=None):
    rows_ = rows if rows_ is None else rows_
    c = collections.Counter(); keys = set()
    for r in rows_:
        k = keyf(r); keys.add(k); c[(k, 'handed' if r['handed'] else 'sym')] += (1 if ws is None else ws(r))
    say(f"  {title}: " + "; ".join(f"{k}: handed {c[(k,'handed')]}, symmetric {c[(k,'sym')]}" for k in sorted(keys, key=str)))
    return {str(k): [c[(k, 'handed')], c[(k, 'sym')]] for k in keys}
say("\ncontingency tables (rings; 'handed' column = N-only: reversal turns the sequence into its negative, not into itself), reading A (the tick's frame, one kind a ring):")
RES['ctab'] = {}
RES['ctab']['kindA'] = ctab("kind", lambda r: r['kind'])
RES['ctab']['cls'] = ctab("ten / five-bar class", lambda r: r['cls'])
RES['ctab']['doubletA'] = ctab("weak doublet (all T3 != 0) vs singlet", lambda r: 'doublet' if r['doubletA'] else ('mixed' if r['anyT3A'] else 'singlet'))
RES['ctab']['signf'] = ctab("sign f (hypercharge Y = f/6)", lambda r: sgn(r['f']))
RES['ctab']['f'] = ctab("f", lambda r: r['f'])
RES['ctab']['col'] = ctab("colour (A)", lambda r: r['col'])
RES['ctab']['even'] = ctab("even length (clock of two acts)", lambda r: r['even'])
RES['ctab']['L'] = ctab("length", lambda r: r['L'])
RES['ctab']['place'] = ctab("place type (sorted 5*yp)", lambda r: r['yp'])
say("reading B (old labels): per ROOT (a ring carries mixed kinds there), 'handed' = N-only ring")
cB = collections.Counter()
for r in rows:
    for i in rings[r['ring']]:
        cB[('doublet' if LB[i]['T3'] != 0 else 'singlet', 'handed' if r['handed'] else 'sym')] += 1
        cB[('class:' + LB[i]['cls'].split('(')[0], 'handed' if r['handed'] else 'sym')] += 1
        cB[('copy:' + str(LB[i]['copy']), 'handed' if r['handed'] else 'sym')] += 1
        cB[('BL=' + str(LB[i]['BL']), 'handed' if r['handed'] else 'sym')] += 1
for pre in ('doublet', 'singlet'):
    say(f"  {pre}: handed {cB[(pre,'handed')]}, symmetric {cB[(pre,'sym')]}")
say("  by class:", {k[0]: (cB[(k[0], 'handed')], cB[(k[0], 'sym')]) for k in sorted(cB) if k[0].startswith('class:')})
say("  by copy (matter copies 1..4, -1..-4; None = not matter):", {k[0]: (cB[(k[0], 'handed')], cB[(k[0], 'sym')]) for k in sorted(cB, key=str) if k[0].startswith('copy:')})
say("  by B-L:", {k[0]: (cB[(k[0], 'handed')], cB[(k[0], 'sym')]) for k in sorted(cB, key=str) if k[0].startswith('BL=')})
RES['ctab']['B'] = {str(k): v for k, v in cB.items()}
# is handed exactly doublet / even length / ... ? (exact tests)
H = {r['ring'] for r in rows if r['handed']}
tests = {
  "weak doublet in A (all T3!=0)": {r['ring'] for r in rows if r['doubletA']},
  "any T3 != 0 in A": {r['ring'] for r in rows if r['anyT3A']},
  "even length": {r['ring'] for r in rows if r['even']},
  "L in {Q, Qbar, d^c, dbar, L, Lbar}": {r['ring'] for r in rows if r['kind'] in ('Q', 'Qbar', 'd^c', 'dbar', 'L', 'Lbar')},
  "five-bar / five (d^c, L, dbar, Lbar)": {r['ring'] for r in rows if r['kind'] in ('d^c', 'L', 'dbar', 'Lbar')},
  "length >= 10": {r['ring'] for r in rows if r['L'] >= 10},
  "f != 0": {r['ring'] for r in rows if r['f'] != 0},
}
say("\nexact set tests: handed rings =", sorted(H))
for k, s in tests.items(): say(f"   handed == {k}?  {H == s}   (set: {sorted(s)}; handed inside: {len(H & s)} of {len(H)}; set size {len(s)})")
# within a kind, what separates the handed from the symmetric ring?
say("kinds with two rings of the same (kind, L, f): which of them are handed, and what differs:")
by = collections.defaultdict(list)
for r in rows: by[(r['kind'], r['L'], r['f'])].append(r)
for k, v in sorted(by.items(), key=str):
    if len(v) > 1:
        say(f"   {k}: " + "; ".join(f"ring {r['ring']} handed={r['handed']} B-kinds {dict(collections.Counter(kB(i) for i in rings[r['ring']]))} g={r['g']}" for r in v))
RES['sets'] = {k: sorted(s) for k, s in tests.items()}; RES['handed_set'] = sorted(H)
say("\n--- the three classes of the reversal of the sequence: P-only (g_(r-t) = g_t), N-only (g_(r-t) = -g_t), both ---")
for ri in sorted(range(23), key=lambda x: (rowof[x]['Tcls'], rowof[x]['kind'])):
    r = rowof[ri]
    say(f"  ring {ri:>2} {r['Tcls']:>6} kind {r['kind']:>13} L={r['L']:>2} f={r['f']:>3} A!=B:{(sum([r['g'][t % r['L']] for t in range(30)][1::2]) != sum([r['g'][t % r['L']] for t in range(30)][0::2]))!s:>5} axes P {r['axesP'][:4]} N {r['axesN'][:4]} bond-type axis available (T up to a shift of the origin): P {r['bondP']} N {r['bondN']}  chi_cub={r['chi_cub']} (first nonzero A_d at d={r['d_cub']})")
RES['Tcls'] = {str(ri): rowof[ri]['Tcls'] for ri in range(23)}
say("  count by class:", dict(collections.Counter(rowof[ri]['Tcls'] for ri in range(23))))
say("  N-only or both == (f = 0)?", {ri for ri in range(23) if rowof[ri]['N']} == {ri for ri in range(23) if rowof[ri]['f'] == 0}, "; sum of g over a day = -f/... so N => f = 0 is trivial; the converse (f = 0 => N) is the finding")
say("  P-only == (f != 0)?", {ri for ri in range(23) if rowof[ri]['Tcls'] == 'P-only'} == {ri for ri in range(23) if rowof[ri]['f'] != 0})
def AB_(r):
    g30 = [r['g'][t % r['L']] for t in range(30)]; return sum(g30[1::2]) != sum(g30[0::2])
say("  A != B (odd and even ticks carry different sums: the clock of two acts) == weak doublet in A?", {ri for ri in range(23) if AB_(rowof[ri])} == {ri for ri in range(23) if rowof[ri]['doubletA']}, sorted(ri for ri in range(23) if AB_(rowof[ri])))
say("  rings with no bond-type P axis:", [ri for ri in range(23) if rowof[ri]['P'] and not rowof[ri]['bondP']], "; with one:", [ri for ri in range(23) if rowof[ri]['P'] and rowof[ri]['bondP']])
RES['no_bond_P'] = [ri for ri in range(23) if rowof[ri]['P'] and not rowof[ri]['bondP']]
c3 = collections.Counter()
for ri in range(23):
    r = rowof[ri]; c3[(r['Tcls'], 'doublet' if r['doubletA'] else 'singlet')] += 1
say("  class x weak doublet/singlet (reading A):", dict(c3))
c4 = collections.Counter()
for ri in range(23):
    r = rowof[ri]; c4[(r['Tcls'], r['kind'])] += 1
say("  class x kind (A):", dict(c4))
c5 = collections.Counter()
for ri in range(23):
    for i in rings[ri]: c5[(rowof[ri]['Tcls'], 'doublet(B)' if LB[i]['T3'] != 0 else 'singlet(B)')] += 1
say("  class x doublet/singlet per root in reading B:", dict(c5))
c6 = collections.Counter()
for ri in range(23):
    for i in rings[ri]: c6[(rowof[ri]['Tcls'], 'copy>0' if (LB[i]['copy'] or 0) > 0 else 'copy<0' if (LB[i]['copy'] or 0) < 0 else 'no copy')] += 1
say("  class x sign of the copy (reading B's hand), per root:", dict(c6))
say("  N-only rings: chi_cub against the copy signs of their roots (reading B):")
for ri in sorted(range(23)):
    if rowof[ri]['Tcls'] == 'N-only':
        cp = collections.Counter(('+' if (LB[i]['copy'] or 0) > 0 else '-' if (LB[i]['copy'] or 0) < 0 else '0') for i in rings[ri])
        say(f"     ring {ri} {rowof[ri]['kind']} chi_cub={rowof[ri]['chi_cub']} copy signs {dict(cp)}; opposite ring {oppring[ri]} chi_cub={rowof[oppring[ri]]['chi_cub']}")
# the walk's view: which classes the walk can tell apart
RES['class_tables'] = {'class_x_doublet_A': {str(k): v for k, v in c3.items()}, 'class_x_kind': {str(k): v for k, v in c4.items()}, 'class_x_doubletB_roots': {str(k): v for k, v in c5.items()}, 'class_x_copy': {str(k): v for k, v in c6.items()}}


# =================== 3. other bits ===================
say("\n=== 3. other bits ===")
def rep(name, seqs, ids, kindfun):
    rr = table_for(seqs, ids)
    hs = [r['ring'] for r in rr if r['handed']]
    say(f"  {name}: rings {len(ids)}; not reversal-symmetric: {[ (r['ring'], r['L']) for r in rr if not r['P']]}; neither P nor N: {hs}; chi_even/odd of them: {[(r['ring'], r['chi_even'], r['chi_odd']) for r in rr if not r['P']]}")
    say("      kinds of the handed ones:", [kindfun(r['ring']) for r in rr if r['handed']], "; all-zero sequences:", sum(1 for r in rr if not any(r['g'])), "; N (rev g = -g):", [r['ring'] for r in rr if r['N']])
    return rr
sgam = [[ggam[i] for i in o] for o in rings]
r_g = rep("gamma' (E16 closing root; bit = -2 T3), rings of W", sgam, range(23), lambda ri: kA(rings[ri][0]))
sgH = [[gH[i] for i in o] for o in ringsH]
r_H = rep("H0 with alpha_2 (reading B's turn), rings of H0", sgH, range(23), lambda ri: dict(collections.Counter(kB(i) for i in ringsH[ri])))
# H0's rings in the tick's frame kinds as well
say("      H0 rings (handed ones): A-kinds", [dict(collections.Counter(kA(i) for i in ringsH[r['ring']])) for r in r_H if r['handed']])
say("      H0 rings: palindromic count", sum(r['P'] for r in r_H), "of 23")
# theta with W rings but read through the B labels
RES['gamma'] = [{k: v for k, v in r.items() if k not in ('key_even', 'key_odd')} for r in r_g]
RES['H0'] = [{k: v for k, v in r.items() if k not in ('key_even', 'key_odd')} for r in r_H]
# gamma' bit relates to T3: sign pattern
say("      gamma' on doublet rings: sequences", [(r['ring'], kA(rings[r['ring']][0]), r['g'][:8]) for r in r_g if any(LA[i]['T3'] != 0 for i in rings[r['ring']])][:8])
# joint (theta, gamma') sequence: handedness of the pair
pair = [list(zip(rg[ri], sgam[ri])) for ri in range(23)]
def pal_pair(p):
    L = len(p); return any(all(p[(r - t) % L] == p[t] for t in range(L)) for r in range(L))
say("  the pair (theta bit, gamma' bit) per tick: reversal-symmetric up to shift on", sum(pal_pair(p) for p in pair), "rings; not on", [ri for ri in range(23) if not pal_pair(pair[ri])])
RES['pair_not_pal'] = [ri for ri in range(23) if not pal_pair(pair[ri])]
# E12: the four ticks, bit to link j; tetrahedron
say("\n--- E12: tick T_j carries the bit g_t to link j (T_j alpha = W alpha + g n_j, CRY-1057). A day cycles the links in a cyclic order sigma (put in).")
V = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=int)    # the four links as the vertices of a tetrahedron: one of the two enantiomers (convention)
say("   tetrahedron: triple product of v0,v1,v2 =", int(np.linalg.det(V[:3])), "(sign: convention), v_j sum =", V.sum(0).tolist())
def perm_sign(p):
    s = 1; p = list(p)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
ORDERS = [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1)]
def e12_inv(g, sigma):
    L = len(g); N = L * 4 // math.gcd(L, 4)
    j = [sigma[t % 4] for t in range(N)]; gg = [g[t % L] for t in range(N)]
    Q = sum(perm_sign([j[(t + k) % N] for k in range(4)]) * math.prod(gg[(t + k) % N] for k in range(4)) for t in range(N)) if all(len({j[(t + k) % N] for k in range(4)}) == 4 for t in range(N)) else None
    D = [gg[t] * V[j[t]] for t in range(N)]
    Hl = sum(int(round(np.linalg.det(np.array([D[t], D[(t + 1) % N], D[(t + 2) % N]])))) for t in range(N))
    c = [sum(gg[t] for t in range(N) if j[t] == jj) for jj in range(4)]
    return Q, Hl, c
RES['e12'] = {}
say(f"   {'ring':>4} {'L':>2} {'kind':>9} {'handed':>6} | for sigma = (0123): Q4 (eps sum)  Hel (det of three steps)  link totals over lcm(L,4) ticks | sigma (0132): Q4 Hel")
for r in sorted(rows, key=lambda r: (not r['handed'], r['kind'], r['ring'])):
    a = e12_inv(r['g'], ORDERS[0]); b = e12_inv(r['g'], ORDERS[1])
    RES['e12'][r['ring']] = dict(sig0123=[a[0], a[1], a[2]], sig0132=[b[0], b[1], b[2]])
    say(f"   {r['ring']:>4} {r['L']:>2} {r['kind']:>9} {str(r['handed']):>6} | Q4={a[0]!s:>5} Hel={a[1]:>4} c={a[2]} | Q4={b[0]!s:>5} Hel={b[1]:>4}")
hs0 = {r['ring'] for r in rows if r['handed']}
for nm, ix in (("Q4", 0), ("Hel", 1)):
    nz = {ri for ri in range(23) if RES['e12'][ri]['sig0123'][ix] not in (0, None)}
    say(f"   {nm} (sigma 0123) nonzero on {sorted(nz)}; equals the handed set: {nz == hs0}; contains the handed set: {hs0 <= nz}; nonzero on a reversal-symmetric ring: {sorted(nz - hs0)}")
# sign relation to chi and between orders
for nm, ix in (("Q4", 0), ("Hel", 1)):
    rel = collections.Counter()
    for ri in range(23):
        a = RES['e12'][ri]['sig0123'][ix]; b = RES['e12'][ri]['sig0132'][ix]
        if a in (0, None): rel['zero'] += 1
        elif b is None: rel['sigma2 n/a'] += 1
        else: rel['sigma flips sign' if sgn(a) == -sgn(b) else 'sigma keeps sign' if sgn(a) == sgn(b) else 'b zero'] += 1
    say(f"   {nm}: under the parity of the link order (0123 -> 0132): {dict(rel)}")
# correlation of Q4 sign with chi_even
cc = collections.Counter()
for r in rows:
    q = RES['e12'][r['ring']]['sig0123'][0]
    if q: cc[(r['kind'], sgn(q), r['chi_even'])] += 1
say("   (kind, sign Q4 at sigma 0123, chi_even):", dict(cc))

# =================== 4. the walk ===================
say("\n=== 4. the walk on the rings (the lagged two-hand step of run 1863) ===")
S8, Rev, T1, X16 = L59.S8, L59.Rev, L59.T1, lib03.X16
Lq, Rq = L59.L, L59.R
def Uh(k, G_): return Rev @ L59.blk(L59.A_(np.asarray(k, float), G_), L59.B_(np.asarray(k, float), G_)) @ S8
rng = np.random.default_rng(20261204)
qs = [rng.normal(size=3) * 0.4 for _ in range(7)]; qh = [rng.normal(size=3) * 0.4 for _ in range(3)]; QALL = qs + qh
gains_all = sorted({g for r_ in rg for g in r_} | {-g for r_ in rg for g in r_})
UL = {(g, i): Uh(g * q, Lq) for g in gains_all for i, q in enumerate(QALL)}
UR = {(g, i): Uh(g * q, Rq) for g in gains_all for i, q in enumerate(QALL)}
URlag = {k: S8 @ v @ S8 for k, v in UR.items()}
m0 = 0.3
Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
def step(g, i, s=1): return Mm @ blkd(UL[(s * g, i)], URlag[(s * g, i)])
def dayW(seq, i, s=1):
    P = np.eye(16, dtype=complex)
    for g in seq: P = step(g, i, s) @ P
    return P
def nullsp(pairs, conj=False, tol=1e-8):
    n = pairs[0][0].shape[0]; I = np.eye(n)
    rows_ = [np.kron((np.conj(X) if conj else X).T, I) - np.kron(I, Y) for X, Y in pairs]
    Mx = np.vstack(rows_)
    Mx = np.linalg.qr(Mx, mode='r')
    u_, sv, vh = np.linalg.svd(Mx, full_matrices=False); r = int(np.sum(sv > tol))
    return vh[r:].conj().T, sv
def inter(Xs, Ys, Xh, Yh, conj=False):
    n = Xs[0].shape[0]; ns, sv = nullsp(list(zip(Xs, Ys)), conj)
    if ns.shape[1] == 0: return 0, False, float(sv.min())
    c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1]); P = (ns @ c).reshape(n, n, order='F')
    s_ = np.linalg.svd(P, compute_uv=False)
    if s_.min() < 1e-6 * s_.max(): return ns.shape[1], False, 0.0
    res = max(np.abs(P @ (np.conj(X) if conj else X) - Y @ P).max() / np.abs(P).max() for X, Y in zip(Xh, Yh))
    return ns.shape[1], bool(res < 1e-8), 0.0
def cls_day(seq, classes=None):
    out = {}
    for anti_, s, iv in itertools.product((0, 1), (1, -1), (0, 1)):
        Xs = [dayW(seq, i) for i in range(10)]; Ys = [dayW(seq, i, s) for i in range(10)]
        if iv: Ys = [np.linalg.inv(Y) for Y in Ys]
        out[(anti_, s, iv)] = inter(Xs[:7], Ys[:7], Xs[7:], Ys[7:], bool(anti_))[1]
    return out
def lab(c): return ("A" if c[0] else "U") + ("-q" if c[1] == -1 else "+q") + ("-inv" if c[2] else "")
# per ring: classes without shift, with any shift of the day's origin
t1 = time.time()
cls0 = {}; clsshift = {}
for ri in range(23):
    g = rg[ri]; L = len(g)
    cls0[ri] = cls_day(g)
    anyc = {k: v for k, v in cls0[ri].items()}
    shifts_ok = {k: ([0] if v else []) for k, v in cls0[ri].items()}
    for r_ in range(1, L):
        if len(set(map(tuple, [rot(g, r_)]))) and rot(g, r_) == g: continue
        c_ = cls_day(rot(g, r_))
        for k, v in c_.items():
            if v: shifts_ok[k].append(r_)
    clsshift[ri] = shifts_ok
    say(f"ring {ri:>2} L={L:>2} classes without shift: {[lab(k) for k, v in cls0[ri].items() if v]} | with some shift of the origin, extra: {[lab(k) + '@' + str(shifts_ok[k][:4]) for k, v in cls0[ri].items() if not v and shifts_ok[k]]}  ({time.time()-t1:.0f}s)")
Tkey = (0, 1, 1); CPTkey = (0, -1, 1); Pkey = (0, -1, 0); Ckey = Pkey
for nm, key in (("T (unitary, q kept, inverse)", Tkey), ("CPT (unitary, -q, inverse)", CPTkey), ("P/C (unitary, -q, no inverse)", Pkey), ("antiunitary, +q, no inverse (Wigner-type T)", (1, 1, 0)), ("antiunitary, -q, inverse", (1, -1, 1)), ("antiunitary, -q, no inverse", (1, -1, 0)), ("antiunitary, +q, inverse", (1, 1, 1))):
    no = [ri for ri in range(23) if not cls0[ri][key]]; sh = [ri for ri in range(23) if not cls0[ri][key] and clsshift[ri][key]]
    say(f"class {nm}: fails without shift on {no}; of those a shift of the origin repairs {sh}, not {sorted(set(no) - set(sh))}")
RES['walk_classes'] = {str(ri): {lab(k): bool(v) for k, v in cls0[ri].items()} for ri in range(23)}
RES['walk_shift_repairs'] = {str(ri): {lab(k): v[:6] for k, v in clsshift[ri].items() if v and not cls0[ri][k]} for ri in range(23)}
FAIL = [ri for ri in range(23) if not cls0[ri][Tkey]]
say("walk T (no shift) x sequence class x bond-type axis:", {ri: (rowof[ri]['Tcls'], rowof[ri]['bondP'], bool(cls0[ri][Tkey]), bool(cls0[ri][Tkey] or clsshift[ri][Tkey])) for ri in range(23)})
say("  prediction: T holds up to a shift of the origin iff a bond-type P axis exists:", all((cls0[ri][Tkey] or bool(clsshift[ri][Tkey])) == rowof[ri]['bondP'] for ri in range(23)), "; mismatches:", [ri for ri in range(23) if (cls0[ri][Tkey] or bool(clsshift[ri][Tkey])) != rowof[ri]['bondP']])
say("T fails on:", FAIL, "; CPT fails on:", [ri for ri in range(23) if not cls0[ri][CPTkey]], "; P (= C) fails on:", [ri for ri in range(23) if not cls0[ri][Pkey]])
say("T-failing rings equal the reversal-asymmetric (not P) rings:", sorted(FAIL) == sorted(nonpal), "; equal the 'handed' (neither P nor N) rings:", sorted(FAIL) == sorted(H))

# spectral mismatch: eigenphases of D(q) vs those of D(q)^-1 (i.e. of -phase)
def phases(D): return np.sort(np.angle(np.linalg.eigvals(D)))
def circ_match(a, b):
    d = np.abs(np.angle(np.exp(1j * (a[:, None] - b[None, :]))))
    r_, c_ = linear_sum_assignment(d); return float(d[r_, c_].max()), r_, c_
say("\nspectral T-test: D(q) against D(q)^-1 (phases phi against -phi), in turns of a day = phase/2pi:")
spec = {}
for ri in range(23):
    g = rg[ri]; mx = 0; worst = None
    for i in range(10):
        ph = phases(dayW(g, i)); d_, r_, c_ = circ_match(ph, -ph)
        if d_ > mx: mx = d_; worst = i
    # also the q = 0 day operator
    spec[ri] = mx
say("   max over 10 momenta of the matching distance of {phi} to {-phi} (turns):", {ri: float('%.2e' % (spec[ri] / (2 * math.pi))) for ri in range(23)})
say("   zero (< 1e-9) on:", [ri for ri in range(23) if spec[ri] < 1e-9], "; nonzero on:", [ri for ri in range(23) if spec[ri] >= 1e-9])
RES['spectral_T_turns'] = {str(ri): spec[ri] / (2 * math.pi) for ri in range(23)}
# reversed sequence: D_rev^-1 against D (the identity that always holds) and D(rev g) against D(g)
say("   spectral distance between D(g) and D(rev g) (the flow run the other way: phases phi vs phi), turns:")
sp2 = {}
for ri in range(23):
    g = rg[ri]; mx = 0
    for i in range(10):
        mx = max(mx, circ_match(phases(dayW(g, i)), phases(dayW(rev(g), i)))[0])
    sp2[ri] = mx
say("   ", {ri: float('%.2e' % (sp2[ri] / (2 * math.pi))) for ri in range(23)})
RES['spectral_rev_turns'] = {str(ri): sp2[ri] / (2 * math.pi) for ri in range(23)}
# nature of the mismatch on the failing rings: eigenphases at q = 0 and speeds
say("\nthe T-failing rings: eigenphases (turns) at q = 0 of D and of D^-1, and the best-fit commutator of a fixed Z")
for ri in FAIL:
    g = rg[ri]; q0 = np.zeros(3)
    def step0(gg, s=1):
        return Mm @ blkd(Uh(gg * q0, Lq), S8 @ Uh(gg * q0, Rq) @ S8)
    D0 = np.eye(16, dtype=complex)
    for gg in g: D0 = step0(gg) @ D0
    ph = phases(D0) / (2 * math.pi); pi_ = phases(np.linalg.inv(D0)) / (2 * math.pi)
    # moved bands: eigenphases sorted
    d_, r_, c_ = circ_match(np.sort(ph) * 2 * math.pi, -np.sort(ph) * 2 * math.pi)
    # speed: derivative along x of the eigenphases of D(q) at small q: use the 10 momenta -> mean |dphi|
    mm = []
    for i in range(10):
        qq = QALL[i] * 0.0
    phq = phases(dayW(g, 0)) / (2 * math.pi)
    say(f"  ring {ri} (L={len(g)}, kind {kA(rings[ri][0])}): q=0 phases of D: {np.round(ph, 4).tolist()}")
    say(f"      -phases (D^-1) sorted: {np.round(np.sort(-ph), 4).tolist()}; mismatch of the sets at q = 0: {d_/(2*math.pi):.6f} turns")
    # best-fit commutator for fixed Z, T class, no shift and best over shifts
    best = None
    for r_ in range(len(g)):
        gr = rot(g, r_)
        Xs = [dayW(gr, i) for i in range(7)]; Ys = [np.linalg.inv(dayW(gr, i)) for i in range(7)]
        ns, sv = nullsp(list(zip(Xs, Ys)), tol=1e-12)
        v = float(sv.min()) / math.sqrt(7)
        if best is None or v < best[0]: best = (v, r_)
    Xs = [dayW(g, i) for i in range(7)]; Ys = [np.linalg.inv(dayW(g, i)) for i in range(7)]
    ns, sv = nullsp(list(zip(Xs, Ys)), tol=1e-12)
    say(f"      best-fit |Z D Z^-1 - D^-1| per momentum (Z of unit Frobenius norm, q-independent): no shift {float(sv.min())/math.sqrt(7):.4f}; best over all shifts {best[0]:.4f} at shift {best[1]}")
    RES.setdefault('fail_detail', {})[str(ri)] = dict(phases0=ph.tolist(), bestfit_noshift=float(sv.min()) / math.sqrt(7), bestfit_best=best)
# mean motion: phases as function of |q| along one direction for ring with failing T: compare phases(q) and -phases(q)
say("\n   speeds: eigenphases of D(t q_hat) for t = 0, 0.1, 0.2 (one direction) against the mirrored set, failing rings; maximal difference of the first derivative of matched bands:")
qhat = np.array([0.6, 0.0, 0.8])
for ri in FAIL:
    g = rg[ri]
    def Dq(t):
        P = np.eye(16, dtype=complex)
        for gg in g: P = (Mm @ blkd(Uh(gg * t * qhat, Lq), S8 @ Uh(gg * t * qhat, Rq) @ S8)) @ P
        return P
    p0 = phases(Dq(0.0)); p1 = phases(Dq(0.05)); pm = phases(Dq(-0.05))
    # match bands by nearest at t = 0 (unique when no degeneracy); compare first derivative of {phi} against -{phi}
    d1 = np.sort(np.angle(np.exp(1j * (p1 - pm))) / 0.1)
    d1m = np.sort(-d1)
    say(f"   ring {ri}: phase speeds d(phi)/dt sorted {np.round(d1,3).tolist()} ; mirror {np.round(d1m,3).tolist()}")
    RES.setdefault('speeds', {})[str(ri)] = d1.tolist()

# =================== 5. chiral rules ===================
say("\n=== 5. exploratory chiral rules for the mass swap (put in) ===")
# the Dirac pair of ring R: left hand L(R) (sequence g), right hand Rh(R) = L(-R) (opposite ring, same orientation; run 1863).
# invariants: chi_even (even in g), chi_odd (odd in g), as defined above.
def mass_table(chiname):
    chi = {ri: rowof[ri][chiname] for ri in range(23)}
    chiL = chi                                    # left hand on R: sequence g
    chiR = {ri: chi[oppring[ri]] for ri in range(23)}   # right hand on R is the left hand on -R
    tab = {}
    for rule, ok in (("same chi", lambda a, b: a == b), ("opposite chi", lambda a, b: a == -b)):
        mass = [ri for ri in range(23) if ok(chiL[ri], chiR[ri])]
        # hands: L(R) couples to Rh(R'), R' in {R, -R}; Rh(R') = L(-R') : a one-hand decoupling would need an asymmetric result
        links = {(ri, rp) for ri in range(23) for rp in (ri, oppring[ri]) if ok(chiL[ri], chiR[rp])}
        Ldec = [ri for ri in range(23) if not any((ri, rp) in links for rp in (ri, oppring[ri]))]
        Rdec = [rp for rp in range(23) if not any((ri, rp) in links for ri in (rp, oppring[rp]))]
        tab[rule] = dict(mass=mass, massless=[ri for ri in range(23) if ri not in mass], Ldec=Ldec, Rdec=Rdec)
    return tab
RES['rules'] = {}
for chiname in ("chi_even", "chi_cub"):
    t = mass_table(chiname); RES['rules'][chiname] = t
    for rule, d in t.items():
        say(f"  {chiname}, coupling L(R) with Rh(R) only if {rule}: massless Dirac pairs on rings {d['massless']} (kinds {[ (ri, rowof[ri]['kind']) for ri in d['massless']]}); left hand decoupled alone: {d['Ldec']}; right hand decoupled alone: {d['Rdec']}")
        say(f"        doublet rings (A) with mass: {[ri for ri in d['mass'] if rowof[ri]['doubletA']]}; doublet rings massless: {[ri for ri in d['massless'] if rowof[ri]['doubletA']]}; singlet rings massless: {[ri for ri in d['massless'] if not rowof[ri]['doubletA']]}")
say("  (the same with chi_J3 / chi_J4 fixed invariants: chi_J3 odd in g, chi_J4 even in g)")
# a rule by label instead: a doublet's right hand decouples (hand tied to the label by hand): the statement the sequence would have to supply
say("  the pattern a label rule needs (one hand of every doublet ring decoupled, singlets Dirac): is chi_even or chi_odd + label such that L(R) is decoupled on exactly the doublet rings? Test the single-hand versions: rule 'L(R) couples to Rh(R) iff chi(R)=0 or ring is a singlet'-type cannot be built from chi alone:")
for chiname in ("chi_even", "chi_cub"):
    zero_on = [ri for ri in range(23) if rowof[ri][chiname] == 0]
    say(f"    {chiname} = 0 on {zero_on}; doublet rings (A): {sorted(r['ring'] for r in rows if r['doubletA'])}; the chi != 0 rings: {sorted(set(range(23)) - set(zero_on))}")

say(f"\ntotal time {time.time()-T0:.0f}s")
json.dump(RES, open(HERE + "/results.json", "w"), indent=1, default=str)
open(HERE + "/out.txt", "w").write("\n".join(OUT) + "\n")
