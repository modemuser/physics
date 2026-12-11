#!/usr/bin/env python3
"""Run 1873: is a rest mass linear (|<a,c>|) or quadratic (a^T K a) in the eight charges of a root? Exact.
Reading A (tick's frame) and B (old labels, four copies). Writes only inside sims/run1873.
Imports libraries read-only (no bytecode). No Lean, no git, no registry."""
import sys, json, itertools, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

C8 = [[int(x) for x in r] for r in ln9.C8]
ROOTS = [tuple(int(x) for x in r) for r in ln9.ROOTS]; N = 240
IDX = {r: i for i, r in enumerate(ROOTS)}
def add(u, v): return tuple(a + b for a, b in zip(u, v))
def neg(u): return tuple(-a for a in u)
def sub(u, v): return tuple(a - b for a, b in zip(u, v))
def ip(u, v): return sum(u[i] * C8[i][j] * v[j] for i in range(8) for j in range(8) if C8[i][j])
def dot(u, v): return sum(a * b for a, b in zip(u, v))
# a linear functional is f in Q^8 (values on simple roots): f(a) = a . f ; c = C^-1 f (so <a,c> = f(a))
CINV = sp.Matrix(C8).inv()

# ---------------- exact rref of constraint rows
def rref(rows):
    M = [list(map(Fr, r)) for r in rows]; out = []; piv = []
    for r in M:
        for (p, o) in zip(piv, out):
            if r[p] != 0:
                c = r[p]; r = [a - c * b for a, b in zip(r, o)]
        nz = next((i for i, x in enumerate(r) if x != 0), None)
        if nz is None: continue
        c = r[nz]; r = [x / c for x in r]
        for k, o in enumerate(out):
            if o[nz] != 0:
                c2 = o[nz]; out[k] = [a - c2 * b for a, b in zip(o, r)]
        out.append(r); piv.append(nz)
    order = sorted(range(len(out)), key=lambda k: piv[k])
    return tuple(tuple(out[k]) for k in order)
def inspan(rows, v):
    v = [Fr(x) for x in v]
    for r in rows:
        p = next(i for i, x in enumerate(r) if x != 0)
        if v[p] != 0:
            c = v[p]; v = [a - c * b for a, b in zip(v, r)]
    return all(x == 0 for x in v)
def nullspace(rows):
    if not rows: return [tuple(Fr(int(i == j)) for j in range(8)) for i in range(8)]
    M = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows])
    return [tuple(Fr(int(x.p), int(x.q)) for x in v) for v in M.nullspace()]

def maximal_families(cons, base=()):
    """cons: list of (h, d): family = {f : f.h = 0 or f.d = 0 for each}. Returns maximal constraint-row sets (rank < 8)."""
    states = {rref(base)}
    for (h, d) in cons:
        new = set()
        for S in states:
            h0 = inspan(S, h); d0 = inspan(S, d)
            if h0 or d0: new.add(S); continue
            for v in (h, d):
                T = rref(list(S) + [v])
                if len(T) < 8: new.add(T)
        states = new
        if not states: break
    # keep maximal solution sets = minimal constraint spans
    L = sorted(states, key=len); keep = []
    for S in L:
        if not any(all(inspan(S, r) for r in T) for T in keep):   # S contained in T's solutions iff T's rows in span(S)
            keep.append(S)
    return keep

# ---------------- reading A data
RA = ln9.RA; LA = RA['labels']; KA = [l['kind'] for l in LA]; QA = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    for m in (5, 4, 3):
        if m in a: return tuple(i for i in range(5) if abs(v5[i]) == m)
PLA = [involved(y) for y in Y5]
MATA = [i for i in range(N) if KA[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
HIGA = [i for i in range(N) if KA[i] in ('L', 'Lbar')]
def triples_A():
    T = []
    for x, a in enumerate(MATA):
        for b in MATA[x:]:
            h = IDX.get(neg(add(ROOTS[a], ROOTS[b])))
            if h is not None and KA[h] in ('L', 'Lbar'): T.append((a, b, h))
    return T
TA = triples_A()
# ---------------- reading B data
RB = ln9.RB; LB = RB['labels']
CLS = [l['cls'] for l in LB]
MATB = [i for i in range(N) if LB[i]['name'] is not None and not LB[i]['name'].startswith('-')]   # M_PLUS, 64
HIGB = [i for i in range(N) if CLS[i] == 'Higgs_10_6']
def triples_B(allowed_h=None):
    T = []
    for x, a in enumerate(MATB):
        for b in MATB[x:]:
            h = IDX.get(neg(add(ROOTS[a], ROOTS[b])))
            if h is not None and CLS[h] == 'Higgs_10_6': T.append((a, b, h))
    return T
TB = triples_B()
if __name__ == '__main__' and 'explore' in sys.argv:
    say("A: matter", len(MATA), "Higgs-type", len(HIGA), "triples", len(TA), collections.Counter((KA[a], KA[b], KA[h], str(QA[h])) for a, b, h in TA))
    say("B: matter(M_PLUS)", len(MATB), "Higgs_10_6", len(HIGB), "triples", len(TB), collections.Counter((LB[h]['Q'], LB[h]['Y']) for a,b,h in TB))
    say(collections.Counter(CLS))
    say(collections.Counter((LB[i]['name'], LB[i]['copy']) for i in MATB).most_common(5))

def cons_of(trs):
    s = {}
    for a, b, h in trs:
        d = sub(ROOTS[a], ROOTS[b])
        if next(x for x in d if x) < 0: d = neg(d)
        hh = ROOTS[h]
        if next(x for x in hh if x) < 0: hh = neg(hh)
        s[(hh, d)] = 1
    return list(s)
def fam_info(fams):
    out = []
    for S in fams:
        ns = nullspace(S)
        out.append(dict(rank=len(S), dim=8 - len(S), basis=ns))
    return out
def cvec(f):
    c = CINV * sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in f]); return [Fr(int(x.p), int(x.q)) for x in c]
gluA = [ROOTS[i] for i in range(N) if KA[i] == 'gluon']; gluB = [ROOTS[i] for i in range(N) if CLS[i] == 'gluon']
WA = [ROOTS[i] for i in range(N) if KA[i] == 'W']; WB = [ROOTS[i] for i in range(N) if CLS[i] == 'W_boson']
def fvec(cv):  # f = C c  for a c in simple-root coordinates
    return tuple(sum(C8[i][j] * Fr(cv[j]) for j in range(8)) for i in range(8))
NAMED_A = {'Q': fvec(RA['Qv']), 'Y': fvec(RA['Yv']), 'T3': fvec(RA['T3v']), 'col1': fvec(RA['col_wires'][0]), 'col2': fvec(RA['col_wires'][1])}
for j, c in enumerate(RA['c_still']): NAMED_A['still%d' % j] = fvec(c)
for j, c in enumerate(RA['c_turn']): NAMED_A['turn%d' % j] = fvec(c)
NAMED_B = {'Q': fvec(RB['Qv']), 'Y': fvec(RB['Yv']), 'T3': fvec(RB['T3v']), 'BL': fvec(RB['BLv']), 'col1': fvec(RB['col_wires'][0]), 'col2': fvec(RB['col_wires'][1]),
           'copy6': tuple(Fr(int(i == 5)) for i in range(8)), 'copy7': tuple(Fr(int(i == 6)) for i in range(8)), 'copy8': tuple(Fr(int(i == 7)) for i in range(8))}
def decompose(basis, names):
    """express each basis f in the named f-vectors if in their span (else None): returns list of dicts"""
    keys = list(names); M = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in names[k]] for k in keys]).T
    out = []
    for f in basis:
        b = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in f])
        try:
            sol, params = M.gauss_jordan_solve(b)
            sol = sol.subs({p: 0 for p in params})
            out.append({k: str(v) for k, v in zip(keys, sol) if v != 0})
        except ValueError:
            out.append(None)
    return out
def keyA(i): return (KA[i], str(QA[i]), PLA[i])
def keyB(i): return (LB[i]['name'], LB[i]['copy'])
def pattern(basis, roots, keyf):
    """for each particle key: the set of f(a) vectors (coordinates on the family's basis) over members, up to sign"""
    d = collections.defaultdict(set)
    for i in roots:
        v = tuple(sum(Fr(ROOTS[i][k]) * b[k] for k in range(8)) for b in basis)
        nz = next((x for x in v if x != 0), 0)
        if nz < 0: v = tuple(-x for x in v)
        d[keyf(i)].add(v)
    return d
def fmt(v): return "(" + ", ".join(str(x) for x in v) + ")"

def report(tag, trs, glu, wb, named, keyf, matroots, extra=(), show=True):
    cons = cons_of(trs)
    res = {}
    for label, base in (('no colour condition', []), ('gluon-orth', list(glu)), ('gluon+W-orth', list(glu) + list(wb))):
        fams = maximal_families(cons, base)
        info = fam_info(fams)
        res[label] = [dict(dim=x['dim'], basis=[[str(t) for t in b] for b in x['basis']]) for x in info]
        say("  [%s | %s] triples %d, distinct constraints %d: %d maximal famil%s, dims %s" % (tag, label, len(trs), len(cons), len(fams), 'y' if len(fams) == 1 else 'ies', sorted(collections.Counter(x['dim'] for x in info).items())))
        if show:
            for x in sorted(info, key=lambda x: -x['dim'])[:12]:
                dec = decompose(x['basis'], named)
                say("     dim", x['dim'], "basis f:", [fmt(b) for b in x['basis']], "in named dirs:", dec)
    return res, cons
if __name__ == '__main__' and 'p1' in sys.argv:
    neuA = [t for t in TA if QA[t[2]] == 0]; neuB = [t for t in TB if LB[t[2]]['Q'] == 0]
    say("== 1/2. Reading A")
    report('A all 360', TA, gluA, WA, NAMED_A, keyA, MATA)
    report('A neutral-h', neuA, gluA, WA, NAMED_A, keyA, MATA)
    linkA = lambda t: tuple(PLA[t[2]])
    for lk in [(3, 4), (0, 1), (0, 2), (1, 2)]:
        report('A link %s' % (lk,), [t for t in neuA if linkA(t) == lk], gluA, WA, NAMED_A, keyA, MATA)
    report('A triangle {012}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}], gluA, WA, NAMED_A, keyA, MATA)
    report('A triangle+{34}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2} or linkA(t) == (3, 4)], gluA, WA, NAMED_A, keyA, MATA)
    say("== Reading B")
    report('B all 192', TB, gluB, WB, NAMED_B, keyB, MATB)
    report('B neutral-h', neuB, gluB, WB, NAMED_B, keyB, MATB)
    cp = lambda t: tuple(sorted((LB[t[0]]['copy'], LB[t[1]]['copy'])))
    say(" B neutral-h triples by copy pair of (a,b):", dict(collections.Counter(cp(t) for t in neuB)))
    for lk in sorted(set(cp(t) for t in neuB)):
        report('B link %s' % (lk,), [t for t in neuB if cp(t) == lk], gluB, WB, NAMED_B, keyB, MATB)
    report('B triangle copies 1-3', [t for t in neuB if set(cp(t)) <= {1, 2, 3}], gluB, WB, NAMED_B, keyB, MATB)

def fform(basis, i):
    """f(a_i) as a vector over the family's basis, sign-normalised"""
    v = tuple(sum(Fr(ROOTS[i][k]) * b[k] for k in range(8)) for b in basis)
    nz = next((x for x in v if x != 0), 0)
    return tuple(-x for x in v) if nz < 0 else v
def classes_A(trs, basis):
    """per triple: type, forms; returns summary of the mass forms by type"""
    part = set(); typ = collections.defaultdict(set)
    for a, b, h in trs:
        part.add(a); part.add(b)
        fa, fb = fform(basis, a), fform(basis, b)
        t = 'up' if KA[h] == 'Lbar' else ('down' if 'Q' in (KA[a], KA[b]) else 'lept')
        typ[t].add((fa, fb))
    return part, typ
def rank_of(vs):
    if not vs: return 0
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in v] for v in vs]).rank()
def tens_table(basis, part, say_):
    tab = {}
    for p in range(5):
        row = {}
        for nm, kk, qq in (('Qu', 'Q', Fr(2, 3)), ('Qd', 'Q', Fr(-1, 3)), ('uc', 'u^c', None), ('ec', 'e^c', None)):
            ids = [i for i in range(N) if KA[i] == kk and PLA[i] == (p,) and (qq is None or QA[i] == qq)]
            forms = set(fform(basis, i) for i in ids)
            row[nm] = (sorted(forms), any(i in part for i in ids))
        tab[p] = row
    return tab
def describe_A(tag, trs, basis):
    part, typ = classes_A(trs, basis)
    say("   --", tag, "dim", len(basis))
    zero = lambda v: all(x == 0 for x in v)
    # for each type: the pair forms
    for t in ('up', 'down', 'lept'):
        forms = set()
        for fa, fb in typ.get(t, ()):
            assert fa == fb, "pair forms differ: " + str((fa, fb))
            forms.add(fa)
        nz = [f for f in forms if not zero(f)]
        say("      %s pairs: %d distinct |f| forms, %d massless, rank of forms %d" % (t, len(forms), len(forms) - len(nz), rank_of(nz)))
    tab = tens_table(basis, part, say)
    for p in range(5):
        r = tab[p]
        say("      ten at place %d: " % p + "; ".join("%s%s: %s" % (nm, '' if r[nm][1] else '(not in a triple)', [fmt(f) for f in r[nm][0]]) for nm in r))
if __name__ == '__main__' and 'p2' in sys.argv:
    neuA = [t for t in TA if QA[t[2]] == 0]
    linkA = lambda t: tuple(PLA[t[2]])
    for tag, trs in (('A all ten links', neuA), ('A link (3,4)', [t for t in neuA if linkA(t) == (3, 4)]),
                     ('A triangle {012}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}]),
                     ('A triangle+{34}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2} or linkA(t) == (3, 4)])):
        fams = maximal_families(cons_of(trs), list(gluA))
        for S in fams:
            describe_A(tag + ' | gluon-orth', trs, nullspace(S))

NAMES_B = ['u', 'd', 'e', 'nu', 'u^c', 'd^c', 'e^c', 'nu^c']
def describe_B(tag, trs, basis):
    part = set()
    for a, b, h in trs: part.add(a); part.add(b)
    say("   --", tag, "dim", len(basis))
    pairs = set()
    for a, b, h in trs:
        pairs.add((fform(basis, a), fform(basis, b)))
    say("      pairs (a,b) with different |f| forms: %d of %d distinct; massless pairs (both 0): %d" % (sum(1 for x, y in pairs if x != y), len(pairs), sum(1 for x, y in pairs if all(t == 0 for t in x) and all(t == 0 for t in y))))
    for c in (1, 2, 3, 4):
        row = []
        for nm in NAMES_B:
            ids = [i for i in range(N) if LB[i]['name'] == nm and LB[i]['copy'] == c]
            forms = sorted(set(fform(basis, i) for i in ids))
            row.append("%s%s:%s" % (nm, '' if any(i in part for i in ids) else '*', ",".join(fmt(f) for f in forms)))
        say("      copy %d: " % c + "  ".join(row))
if __name__ == '__main__' and 'p2b' in sys.argv:
    neuB = [t for t in TB if LB[t[2]]['Q'] == 0]
    cp = lambda t: tuple(sorted((LB[t[0]]['copy'], LB[t[1]]['copy'])))
    for tag, trs in (('B all six links', neuB), ('B link (1,2)', [t for t in neuB if cp(t) == (1, 2)]), ('B triangle 1-3', [t for t in neuB if set(cp(t)) <= {1, 2, 3}])):
        for S in maximal_families(cons_of(trs), list(gluB)):
            describe_B(tag + ' | gluon-orth', trs, nullspace(S))

# ================= Part 3: quadratic form m^2(a) = a^T K a
MON = [(i, j) for i in range(8) for j in range(i, 8)]
def monrow(a):
    return [Fr(a[i] * a[j]) * (1 if i == j else 2) / (1 if i == j else 2) for (i, j) in MON]   # coefficient of K_ij (i<=j) in a^T K a is a_i a_j (i==j) or 2 a_i a_j (i<j)
def monrow(a):
    return [Fr(a[i] * a[j] * (1 if i == j else 2)) for (i, j) in MON]
def qconstraints(trs, groups):
    rows = []
    for a, b, h in trs:
        rows.append([x - y for x, y in zip(monrow(ROOTS[a]), monrow(ROOTS[b]))])
    for g in groups:
        for i in g[1:]:
            rows.append([x - y for x, y in zip(monrow(ROOTS[g[0]]), monrow(ROOTS[i]))])
    return rref(rows) if rows else ()
def colour_groups_A():
    d = collections.defaultdict(list)
    for i in MATA: d[(KA[i], str(QA[i]), PLA[i])].append(i)
    return [g for g in d.values() if len(g) > 1]
def colour_groups_B():
    d = collections.defaultdict(list)
    for i in MATB: d[(LB[i]['name'], LB[i]['copy'], str(LB[i]['Q']))].append(i)
    return [g for g in d.values() if len(g) > 1]
def qanalysis(tag, trs, groups, mat, keyf):
    S = qconstraints(trs, groups)
    dimK = 36 - len(S)
    # forced-zero and forced-equal classes among the matter roots
    vec = {i: monrow(ROOTS[i]) for i in mat}
    zero = [i for i in mat if inspan(S, vec[i])]
    cls = []   # classes of forced equal (up to the constraint span), among non-forced-zero roots
    for i in mat:
        if i in zero: continue
        for c in cls:
            if inspan(S, [x - y for x, y in zip(vec[i], vec[c[0]])]): c.append(i); break
        else: cls.append([i])
    Cm = [Fr(0)] * 36
    for k, (i, j) in enumerate(MON): Cm[k] = Fr(C8[i][j])
    cin = inspan_dual(S, Cm)
    say("  [%s] triples %d, colour groups %d: solution space of K has dimension %d of 36; roots with m^2 forced 0: %d of %d; forced-equal classes among the rest: %d; K = Cartan matrix (all m^2 = 2) is a solution: %s" % (tag, len(trs), len(groups), dimK, len(zero), len(mat), len(cls), cin))
    return dict(dimK=dimK, forced_zero=len(zero), classes=len(cls), n=len(mat)), cls, zero
def inspan_dual(S, K):   # is K (a coefficient vector) orthogonal to every constraint row (so a solution)
    return all(sum(r[k] * K[k] for k in range(36)) == 0 for r in S)

# ================= Part 4: lattice norms of the mass pairs, and E12 realness of a + p
C12 = [[int(x) for x in r] for r in ln9.C12]
LINKS = [[int(x) for x in r] for r in ln9.LINKS_INT]
def e12vec(a, x):
    v = [0] * 12
    for k in range(8): v[k] = a[k]
    for i in range(4):
        for k in range(12): v[k] += x[i] * LINKS[i][k]
    return v
def e12norm(v): return sum(v[i] * C12[i][j] * v[j] for i in range(12) for j in range(12) if C12[i][j])
def is_real_root(v):
    v = list(v)
    if e12norm(v) != 2: return False
    if all(x <= 0 for x in v): v = [-x for x in v]
    if any(x < 0 for x in v): return False
    for _ in range(5000):
        if sum(v) == 1 and max(v) == 1: return True
        cv = [sum(C12[i][j] * v[j] for j in range(12)) for i in range(12)]
        i = next((k for k in range(12) if cv[k] > 0), None)
        if i is None: return False
        v[i] -= cv[i]
        if any(x < 0 for x in v): return False
    return False
def pnorm(x): return -2 * sum(x[i] * x[j] for i in range(4) for j in range(i + 1, 4))
def main_all():
    t00 = time.time()
    neuA = [t for t in TA if QA[t[2]] == 0]; neuB = [t for t in TB if LB[t[2]]['Q'] == 0]
    linkA = lambda t: tuple(PLA[t[2]])
    cp = lambda t: tuple(sorted((LB[t[0]]['copy'], LB[t[1]]['copy'])))
    say("run 1873: linear (|<a,c>|) and quadratic (a^T K a) mass forms on roots; exact. Reading A and B.")
    say("Counts: A matter roots %d (Q, u^c, d^c, L, e^c), Higgs-type %d, triples a+b+h=0: %d (neutral h: %d); B matter (M_PLUS, four copies) %d, Higgs_10_6 %d, triples %d (neutral h %d); gluon roots A %d B %d" % (len(MATA), len(HIGA), len(TA), len(neuA), len(MATB), len(HIGB), len(TB), len(neuB), len(gluA), len(gluB)))
    say("A linear functional f in Q^8 is the value of m-before-absolute-value on the simple roots: f(a) = a.f, c = C^-1 f, so <a,c> = f(a). A triple (a,b,h): |f(a)|=|f(b)| iff f(h)=0 or f(a-b)=0.")
    R = {}
    say("\n== 1/2. LINEAR: maximal families of c (union over the sign choices of every triple); dims by scenario")
    scen = [('A all 360 triples', TA, gluA, WA, 'A'), ('A neutral-h (the 180 mass terms)', neuA, gluA, WA, 'A')]
    for lk in [(3, 4), (0, 1), (0, 2), (1, 2)]: scen.append(('A one link %s' % (lk,), [t for t in neuA if linkA(t) == lk], gluA, WA, 'A'))
    scen.append(('A triangle {0,1,2}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}], gluA, WA, 'A'))
    scen.append(('A triangle+{3,4}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2} or linkA(t) == (3, 4)], gluA, WA, 'A'))
    scen.append(('B all 192 triples', TB, gluB, WB, 'B')); scen.append(('B neutral-h (96)', neuB, gluB, WB, 'B'))
    for lk in sorted(set(cp(t) for t in neuB)): scen.append(('B one link copies %s' % (lk,), [t for t in neuB if cp(t) == lk], gluB, WB, 'B'))
    scen.append(('B triangle copies 1-3', [t for t in neuB if set(cp(t)) <= {1, 2, 3}], gluB, WB, 'B'))
    for tag, trs, glu, wb, rd in scen:
        r, cons = report(tag, trs, glu, wb, {}, None, None, show=False)
        R['linear: ' + tag] = r
    # copy directions in B
    cop = [NAMED_B['copy6'], NAMED_B['copy7'], NAMED_B['copy8']]
    say("\n  Reading B: how the gluon-orthogonal families of the 96 neutral-h triples sit against the three copy directions (f = e6, e7, e8: mass depends on the copy only)")
    for S in maximal_families(cons_of(neuB), list(gluB)):
        bs = nullspace(S); inter = 8 - rank_of(list(S) + [tuple(Fr(int(i == k)) for i in range(8)) for k in range(5)])  # dim of family inside span(e6,e7,e8)
        # family subset of copy span <=> constraints e1..e5 (f_1..f_5=0) lie in row span
        insub = all(inspan(S, tuple(Fr(int(i == k)) for i in range(8))) for k in range(5))
        say("     family dim %d, contained in the copy directions: %s; dimension of its meet with them: %d" % (len(bs), insub, inter))
    say("\n== patterns (gluon-orth families; f(a) as a vector over the family's basis, mass = |.| times the parameters; * = root in no triple of the scenario)")
    for tag, trs in (('A all ten links', neuA), ('A one link (3,4)', [t for t in neuA if linkA(t) == (3, 4)]), ('A triangle {0,1,2}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}]), ('A triangle+{3,4}', [t for t in neuA if set(linkA(t)) <= {0, 1, 2} or linkA(t) == (3, 4)])):
        for S in maximal_families(cons_of(trs), list(gluA)): describe_A(tag, trs, nullspace(S))
    for tag, trs in (('B all six links', neuB), ('B one link (1,2)', [t for t in neuB if cp(t) == (1, 2)]), ('B triangle copies 1-3', [t for t in neuB if set(cp(t)) <= {1, 2, 3}])):
        for S in maximal_families(cons_of(trs), list(gluB)): describe_B(tag, trs, nullspace(S))
    # scan over link subsets of reading A
    say("\n== scan: all 1023 non-empty sets of the ten links (reading A), gluon-orthogonal families; best case of the number of distinct nonzero |f| forms per type")
    links = list(itertools.combinations(range(5), 2)); best = collections.Counter(); bestlep = None; nfam = collections.Counter(); sub_ok = 0
    best3 = []
    for mask in range(1, 1 << 10):
        ls = [links[k] for k in range(10) if mask >> k & 1]
        trs = [t for t in neuA if linkA(t) in ls]
        fams = maximal_families(cons_of(trs), list(gluA))
        if fams: sub_ok += 1
        for S in fams:
            bs = nullspace(S); part, typ = classes_A(trs, bs)
            cnt = {}
            for t in ('up', 'down', 'lept'):
                fs = set(); 
                for fa, fb in typ.get(t, ()):
                    if any(x != 0 for x in fa): fs.add(fa)
                cnt[t] = len(fs)
            for t in cnt: best[t] = max(best[t], cnt[t])
            if min(cnt.values()) >= 3: best3.append((mask, len(bs), cnt))
    say("  link sets with a gluon-orthogonal family: %d of 1023; max distinct nonzero mass forms: %s; (set, dim, counts) with at least 3 distinct masses in each of up, down, lepton: %d cases %s" % (sub_ok, dict(best), len(best3), best3[:5]))
    R['scan'] = dict(sets_with_family=sub_ok, best=dict(best), n3=len(best3))
    # ---- quadratic
    say("\n== 3. QUADRATIC: m^2(a) = a^T K a, K symmetric 8x8 (36 numbers): the equalities m^2(a) = m^2(b) are linear in K")
    cgA, cgB = colour_groups_A(), colour_groups_B()
    Q_ = {}
    for tag, trs, grp, mat, kf in (('A all 360', TA, [], MATA, keyA), ('A all 360 + colour', TA, cgA, MATA, keyA), ('A neutral 180', neuA, [], MATA, keyA), ('A neutral + colour', neuA, cgA, MATA, keyA),
                                   ('A link (3,4)', [t for t in neuA if linkA(t) == (3, 4)], [], MATA, keyA), ('A link (3,4) + colour', [t for t in neuA if linkA(t) == (3, 4)], cgA, MATA, keyA),
                                   ('A triangle', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}], cgA, MATA, keyA),
                                   ('B all 192', TB, [], MATB, keyB), ('B neutral 96', neuB, [], MATB, keyB), ('B neutral + colour', neuB, cgB, MATB, keyB), ('B link (1,2) + colour', [t for t in neuB if cp(t) == (1, 2)], cgB, MATB, keyB),
                                   ('B triangle + colour', [t for t in neuB if set(cp(t)) <= {1, 2, 3}], cgB, MATB, keyB)):
        res, cls, zero = qanalysis(tag, trs, grp, mat, kf); Q_[tag] = res
    R['quadratic'] = Q_
    # what is forced in the colour-invariant all-neutral case
    S = qconstraints(neuA, cgA)
    say("  detail, reading A, neutral triples + colour: forced-zero roots by kind:", dict(collections.Counter(KA[i] for i in MATA if inspan(S, monrow(ROOTS[i])))))
    # is the pair (Q_d,p) vs (e^c,p) forced equal?
    def forced_eq(i, j): return inspan(S, [x - y for x, y in zip(monrow(ROOTS[i]), monrow(ROOTS[j]))])
    def pick(kind, q, p): return next(i for i in MATA if KA[i] == kind and PLA[i] == (p,) and (q is None or QA[i] == q))
    say("  m^2(Q_d,p)=m^2(e^c,p) forced:", [forced_eq(pick('Q', Fr(-1, 3), p), pick('e^c', None, p)) for p in range(5)], "; m^2(Q_u,p)=m^2(u^c,p) forced:", [forced_eq(pick('Q', Fr(2, 3), p), pick('u^c', None, p)) for p in range(5)],
        "; Q_u,p = Q_d,p forced:", [forced_eq(pick('Q', Fr(2, 3), p), pick('Q', Fr(-1, 3), p)) for p in range(5)], "; place 0 vs place 1 (Q_d) forced:", forced_eq(pick('Q', Fr(-1, 3), 0), pick('Q', Fr(-1, 3), 1)))
    # ---- part 4
    say("\n== 4. THE LATTICE'S OWN STATEMENT: vector a + p of E12 (a in E8's lattice, p in M with Gram 0 on the diagonal, -1 off it: p.p = -2 sum_{i<j} x_i x_j), norm 2 <=> p.p = 2 - a.a, m^2 = -p.p = a.a - 2")
    ab = collections.Counter(); apb = collections.Counter(); amb = collections.Counter()
    for tr in TA + TB:
        pass
    for nm, TT, ROOTS_ in (('A', TA, None), ('B', TB, None)):
        ab = collections.Counter(ip(ROOTS[a], ROOTS[b]) for a, b, h in TT)
        say("  reading %s: mass pairs (a,b) with a+b+h=0 (%d): a.b = %s; |a+b|^2 = |h|^2 = 2 (a root, p null, m^2 = 0); |a-b|^2 = 2+2+2 = 6 (m^2 = 4)" % (nm, len(TT), dict(ab)))
    # tests of realness
    xs = [x for x in itertools.product(range(-3, 4), repeat=4)]
    bypn = collections.defaultdict(list)
    for x in xs: bypn[pnorm(x)].append(x)
    say("  p in M with small coordinates: p.p = -2 j exists for every j >= 1 (counts for |x_i| <= 3):", {k: len(v) for k, v in sorted(bypn.items()) if k <= 0 and k >= -8})
    # a + b (norm 2 = -h) and a - b (norm 6) for the first mass pair of each kind; realness over all p with the right norm
    res4 = {}
    for nm, TT, kd in (('A', neuA, KA), ('B', neuB, [LB[i]['name'] for i in range(N)])):
        cnt = collections.Counter(); samples = TT[::max(1, len(TT) // 40)]
        for a, b, h in samples:
            aa, bb = ROOTS[a], ROOTS[b]
            for lab, v in (('a+b', add(aa, bb)), ('a-b', sub(aa, bb))):
                n8 = ip(v, v); need = 2 - n8
                ps = bypn.get(need, [])
                nreal = sum(1 for x in ps if is_real_root(e12vec(v, x)))
                cnt[(lab, n8, need, len(ps) > 0, nreal > 0)] += 1
        say("  reading %s, 40 sampled neutral mass pairs: (state, norm in E8, needed p.p, p exists with |x_i|<=3, some a+p is a real root of E12): count" % nm, dict(cnt)); res4[nm] = {str(k): v for k, v in cnt.items()}
    # orthogonal pairs: the fusion statement
    cr = collections.Counter(); k = 0
    for i in range(0, N, 3):
        for j in range(i + 1, N, 7):
            ipv = ip(ROOTS[i], ROOTS[j])
            if ipv not in (0, -1, 1, -2, 2): continue
            v = add(ROOTS[i], ROOTS[j]); n8 = ip(v, v)
            if n8 != 4: continue
            need = -2
            nreal = [x for x in bypn[need] if is_real_root(e12vec(v, x))]
            cr[(ipv, len(nreal), len(bypn[need]))] += 1
    say("  sums of two roots with norm 4 (e1.e2 = 0; sample): (e1.e2, # of the p with p.p=-2, |x|<=3, that give a real root, # candidates): count", dict(cr))
    say("  the p of p.p = -2 that work, for one orthogonal pair:", end=" ") if False else None
    R['part4'] = res4
    # a.a = 0: only a = 0 in the lattice; Cartan directions are Lie-algebra, not lattice, directions
    nrm = collections.Counter(ip(ROOTS[i], ROOTS[i]) for i in range(N))
    say("  E8 lattice: a.a = 0 only for a = 0 (p.p = 2: the space-like A3 roots, no charge); a root: a.a = 2 (p null); norm 4: 2160 vectors, 6: 6720, 8: 17520 (CRY-645), m^2 = a.a - 2 = 2, 4, 6")
    say("\ntime %.0f s" % (time.time() - t00))
    return R
if __name__ == '__main__' and 'all' in sys.argv:
    R = main_all(); RES.update(R)
    (D / 'out.txt').write_text("\n".join(OUT) + "\n"); (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))

# ================= Step 6: the structure's own vectors
def candidates():
    cs = {}
    def put(n, c): cs[n] = tuple(Fr(x) for x in c)
    put('b (tick, b_A)', ln9.B_A.tolist()); put('omega_4', ln9.OMEGA4.tolist()); put('theta', ln9.THETA8.tolist()); put('gamma_0', ln9.GAMMA0.tolist())
    Winv = np.rint(np.linalg.inv(ln9.W_MAT)).astype(np.int64)
    put('v = W^-1 theta', (Winv @ ln9.THETA8).tolist())
    Cinv = CINV
    put('rho (f=1,..,1)', [Fr(int(x.p), int(x.q)) for x in Cinv * sp.Matrix([1] * 8)])
    for i in range(8): put('coweight w_%d' % (i + 1), [Fr(int(x.p), int(x.q)) for x in Cinv * sp.Matrix([int(i == k) for k in range(8)])])
    t8 = ln9.ln8.TAU8
    for j in (1, 2, 3, 4): put('tau_%d' % j, [Fr(x) for x in t8[j]])
    put('u = (1/2) sum tau', [sum(Fr(t8[j][k]) for j in (1, 2, 3, 4)) / 2 for k in range(8)])
    for a in range(5): put('turning c\'_%d' % a, [Fr(x) for x in RA['c_turn'][a]])
    for a in range(5): put('still c_%d' % a, [Fr(x) for x in RA['c_still'][a]])
    put('b + omega_4', [int(x) + int(y) for x, y in zip(ln9.B_A, ln9.OMEGA4)]); put('b - omega_4', [int(x) - int(y) for x, y in zip(ln9.B_A, ln9.OMEGA4)])
    return cs
def fall(c):
    f = [sum(Fr(C8[i][j]) * c[j] for j in range(8)) for i in range(8)]
    return [sum(Fr(ROOTS[r][k]) * f[k] for k in range(8)) for r in range(N)]
def step6():
    cs = candidates(); say("\n== 6. candidates (%d): the structure's own vectors as c" % len(cs))
    neuA = [t for t in TA if QA[t[2]] == 0]; neuB = [t for t in TB if LB[t[2]]['Q'] == 0]
    linkA = lambda t: tuple(PLA[t[2]]); cp = lambda t: tuple(sorted((LB[t[0]]['copy'], LB[t[1]]['copy'])))
    setsA = [('all360', TA), ('neutral180', neuA), ('link34', [t for t in neuA if linkA(t) == (3, 4)]), ('tri012', [t for t in neuA if set(linkA(t)) <= {0, 1, 2}])]
    setsB = [('all192', TB), ('neutral96', neuB), ('link12', [t for t in neuB if cp(t) == (1, 2)]), ('tri123', [t for t in neuB if set(cp(t)) <= {1, 2, 3}])]
    cgA, cgB = colour_groups_A(), colour_groups_B(); out = {}
    say("(i) triples passed |f(a)|=|f(b)|  [A: all360, neutral180, link{3,4} (18), triangle{012} (54) | B: all192, neutral96, link(1,2) (16), triangle 1-3 (48)]; massless counts (f=0 among the 240 roots); colour constancy (groups with equal |f|, of 25 A / 16 B groups)")
    for nm, c in cs.items():
        f = fall(c); row = {}
        pa = [sum(1 for a, b, h in T if abs(f[a]) == abs(f[b])) for _, T in setsA]; pb = [sum(1 for a, b, h in T if abs(f[a]) == abs(f[b])) for _, T in setsB]
        ca = sum(1 for g in cgA if len(set(abs(f[i]) for i in g)) == 1); cb = sum(1 for g in cgB if len(set(abs(f[i]) for i in g)) == 1)
        z = sum(1 for x in f if x == 0)
        full = [(s, p == len(T)) for (s, T), p in zip(setsA, pa)] + [(s, p == len(T)) for (s, T), p in zip(setsB, pb)]
        say("  %-18s A %s  colours %d/25 | B %s colours %d/16 | zero f: %d of 240 | passes whole: %s" % (nm, pa, ca, pb, cb, z, [s for s, ok in full if ok]))
        out[nm] = dict(A=pa, B=pb, colA=ca, colB=cb, zero=z, passes=[s for s, ok in full if ok])
    # tables
    say("\n(ii)/(iii) tables of |f|: reading A: tens at places 0..4: Qu | Qd | u^c | e^c (colour set shown if not constant); neutrino L^0 and the kinds with f = 0")
    for nm, c in cs.items():
        f = fall(c); sc = max([abs(x) for x in f] + [Fr(1)])
        def vals(kind, q, p):
            return sorted(set(abs(f[i]) for i in range(N) if KA[i] == kind and PLA[i] == (p,) and (q is None or QA[i] == q)))
        rows = []
        for p in range(5):
            rows.append("p%d " % p + "|".join(",".join(str(x) for x in vals(k, q, p)) for k, q in (('Q', Fr(2, 3)), ('Q', Fr(-1, 3)), ('u^c', None), ('e^c', None))))
        nu = sorted(set(abs(f[i]) for i in range(N) if KA[i] == 'L' and QA[i] == 0))
        zk = dict(collections.Counter(KA[i] for i in range(N) if f[i] == 0))
        gl = sorted(set(abs(f[i]) for i in range(N) if KA[i] == 'gluon')); ww = sorted(set(abs(f[i]) for i in range(N) if KA[i] == 'W'))
        say("  %-18s %s  nu(L0): %s  gluon %s W %s  zero kinds %s" % (nm, "  ".join(rows), [str(x) for x in nu], [str(x) for x in gl], [str(x) for x in ww], zk))
    say("\n  reading B: per copy 1..4: |f| of u d e nu | u^c d^c e^c nu^c (sets over colours)")
    for nm, c in cs.items():
        f = fall(c); cols = []
        for cpy in (1, 2, 3, 4):
            cols.append("c%d " % cpy + " ".join(",".join(str(x) for x in sorted(set(abs(f[i]) for i in range(N) if LB[i]['name'] == n_ and LB[i]['copy'] == cpy))) for n_ in NAMES_B))
        zk = dict(collections.Counter(CLS[i].split('(')[0] if not CLS[i].startswith('matter') else 'matter:' + str(LB[i]['name']) for i in range(N) if f[i] == 0))
        say("  %-18s %s | zero: %s" % (nm, " || ".join(cols), zk))
    return out
if __name__ == '__main__' and 'step6' in sys.argv:
    step6()

# ================= Step 5 fit stage (guide only): measured masses from the PDG service by plain GET
def pdg_masses():
    import urllib.request
    nodes = ['S003', 'S004', 'S035', 'Q001', 'Q002', 'Q003', 'Q004', 'Q005', 'Q006']
    out = {}
    for n in nodes:
        try:
            req = urllib.request.Request('https://pdgapi.lbl.gov/summaries/' + n, headers={'User-Agent': 'generic-client'})
            j = json.loads(urllib.request.urlopen(req, timeout=30).read())
            d = j['description']
            for p in j['summaries']['properties']:
                if p['pdgid'].endswith('M') and p['description'].strip().endswith('MASS') or p['pdgid'] == n + 'M':
                    if p['pdgid'] == n + 'M' or 'MASS' in p['description']:
                        v = p['pdg_values'][0]
                        out[n] = (d, p['description'], v['value'], v.get('unit'), v.get('type')); break
        except Exception as e:
            out[n] = ('error', str(e))
    try:
        req = urllib.request.Request('https://pdgapi.lbl.gov/summaries/Q007', headers={'User-Agent': 'generic-client'})
        j = json.loads(urllib.request.urlopen(req, timeout=30).read())
        for p in j['summaries']['properties']:
            if p['pdgid'] == 'Q007TP': out['Q006'] = ('t', p['description'], p['pdg_values'][0]['value'], 'GeV', 'direct')
    except Exception as e:
        out['Q006'] = ('error', str(e))
    return out
if __name__ == '__main__' and 'pdg' in sys.argv:
    for k, v in pdg_masses().items(): print(k, v)

def fit_stage():
    P = pdg_masses(); say("\n== 5. GUIDE ONLY: measured masses fetched from the PDG service by plain GET (pdgapi.lbl.gov/summaries/<node>); light quark masses are MS-bar values at 2 GeV, m_c, m_b at their own scale, m_t direct: scheme-dependent, a guide")
    M = {}
    for k, nm, mult in (('S003', 'e', 1), ('S004', 'mu', 1), ('S035', 'tau', 1), ('Q002', 'u', 1), ('Q004', 'c', 1000), ('Q006', 't', 1000), ('Q001', 'd', 1), ('Q003', 's', 1), ('Q005', 'b', 1000)):
        v = P[k]; M[nm] = float(v[2]) * mult; say("  ", nm, k, v, "-> MeV", M[nm])
    gen = [('e', 'd', 'u'), ('mu', 's', 'c'), ('tau', 'b', 't')]
    say("  generation by generation: m_d/m_e, m_u/m_e, m_u/m_d (the all-links charge family forces 1/3, 2/3, 2 in every generation):")
    for l, d, u in gen: say("    %s: %.3f  %.3f  %.3f   (m_b/m_tau-type Georgi-Jarlskog ratio m_d-type/m_lepton: %.3f)" % (l, M[d] / M[l], M[u] / M[l], M[u] / M[d], M[d] / M[l]))
    # one-link family: forms and relations
    neuA = [t for t in TA if QA[t[2]] == 0]; trs = [t for t in neuA if tuple(PLA[t[2]]) == (3, 4)]
    fam = [nullspace(S) for S in maximal_families(cons_of(trs), list(gluA))]; bs = next(b for b in fam if len(b) == 5)
    def pick(kind, q, p): return next(i for i in range(N) if KA[i] == kind and PLA[i] == (p,) and (q is None or QA[i] == q))
    rows = [('e0', 'ec', None, 0), ('e1', 'ec', None, 1), ('e2', 'ec', None, 2), ('d0', 'Q', Fr(-1, 3), 0), ('d1', 'Q', Fr(-1, 3), 1), ('d2', 'Q', Fr(-1, 3), 2)]
    F = [fform(bs, pick('e^c' if k == 'ec' else 'Q', q, p)) for (_, k, q, p) in rows]
    Fm = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in F]); rk = Fm.rank()
    rel = (Fm.T).nullspace(); say("  one link {3,4}, colour-invariant family (5 parameters): the six forms of (e0,e1,e2,d0,d1,d2) have rank %d; left-null relations (signed): %s" % (rk, [list(r.T) for r in rel]))
    # tau-like test: all place->generation assignments and signs
    best = []
    for sl in itertools.permutations(range(3)):
        for sd in itertools.permutations(range(3)):
            m = [M[gen[sl[0]][0]], M[gen[sl[1]][0]], M[gen[sl[2]][0]], M[gen[sd[0]][1]], M[gen[sd[1]][1]], M[gen[sd[2]][1]]]
            for sg in itertools.product((1, -1), repeat=5):
                v = [m[0]] + [s * x for s, x in zip(sg, m[1:])]
                res = max(abs(float(sum(r[i] * v[i] for i in range(6)))) / max(1e-30, sum(abs(float(r[i])) * m[i] for i in range(6))) for r in rel)
                best.append((res, sl, sd, sg))
    best.sort(key=lambda x: x[0]); shared = [b for b in best if b[1] == b[2]]
    say("  best residual of the two relations (sum |relation| / sum |terms|; 0 = exact) over 36 place-to-generation assignments and all signs: %.4f for leptons by place %s, downs by place %s, signs %s" % best[0])
    say("  best with the same generation for e_p and d_p (ten at place p = generation): %.4f %s" % (shared[0][0], shared[0][1:]))
    say("  number of assignment/sign choices with residual below 0.05: %d of %d" % (sum(1 for b in best if b[0] < 0.05), len(best)))
    RES['fit'] = dict(masses_MeV=M, rank=int(rk), best=[str(x) for x in best[:3]], shared=[str(x) for x in shared[:3]])
    # up forms in the same family
    Fu = [fform(bs, pick('Q', Fr(2, 3), p)) for p in (3, 4)] + [fform(bs, pick('u^c', None, p)) for p in (3, 4)]
    say("  up-type forms in the same family: Q_u at places 3, 4 and u^c at 4, 3:", [fmt(f) for f in Fu], "rank of all 8 forms (e,d,u):", rank_of(F + Fu[:2]))

if __name__ == '__main__' and 'full' in sys.argv:
    R = main_all(); RES.update(R); RES['step6'] = step6(); fit_stage()
    (D / 'out.txt').write_text("\n".join(OUT) + "\n"); (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
