"""Run 1863: the walk's reversal (right hand = left hand run backwards) against W -> W^-1 (the labels). See lab_notes.md."""
import sys, os, json, itertools, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/run1857", "sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
from common import *            # R, IDX, G, GI, Wm, Hm, perm_of, LA, LB (labels), RA, RB, ln9 names
import lib_batch9 as ln9
import lib1659 as L59
import lib03
import lib_hinge as LH
import numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
I8_ = np.eye(8, dtype=np.int64)
Cg = ln9.C8.astype(np.int64)
def inv8(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def eq(A, B): return bool((A == B).all())
def mp(M, k):
    if k < 0: M = inv8(M); k = -k
    return np.linalg.matrix_power(M, k)
def order8(M):
    P = M.copy(); k = 1
    while not eq(P, I8_): P = P @ M; k += 1
    return k
def ipv(u, v): return int(np.asarray(u) @ Cg @ np.asarray(v))
Winv = inv8(Wm)
bW = ln9.B_A.astype(np.int64)
THETA = np.array(ln9.THETA8, dtype=np.int64)
_W15 = mp(Wm, 15); _ng = [i for i in range(240) if eq(_W15 @ R[i], -R[i])]; gamma = R[_ng[0]].copy()
Wperm = perm_of(Wm)

# ---------------- gains and rings (as run 1859) ----------------
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
Fv = np.array([int(r @ Cg @ bW) for r in R])
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(int(Wperm[o[-1]]))
    seen |= set(o); rings.append(o)
ring_of = {}; pos_of = {}
for ri, o in enumerate(rings):
    for t, i in enumerate(o): ring_of[i] = ri; pos_of[i] = t
rg = [[int(GAIN[i]) for i in o] for o in rings]
def AB(g):
    L = len(g); g30 = [g[t % L] for t in range(30)]; return sum(g30[1::2]), sum(g30[0::2])
say("rings:", len(rings), "lengths", [len(o) for o in rings])

# =================== 1. the inverters ===================
say("\n=== 1. THE INVERTERS I = {c : c W c^-1 = W^-1} ===")
refl = lambda r: I8_ - np.outer(r, Cg @ r)
S = {k: refl(I8_[k - 1]) for k in range(1, 9)}
facs = [("t", refl(THETA))] + [(k, S[k]) for k in reversed(ln9.OUT_ORDER_8)]
Wchk = I8_
for _, f in facs: Wchk = Wchk @ f
assert eq(Wchk, Wm)
names = [n for n, _ in facs]; fm = dict(facs)
from collections import deque
start = tuple(names); seenb = {start: I8_}; dq = deque([start]); found = None
target = list(reversed(names))
def commute(x, y): return eq(fm[x] @ fm[y], fm[y] @ fm[x])
t0 = time.time()
while dq and found is None:
    st = dq.popleft(); u_ = seenb[st]; nxt = []
    x = st[0]; nxt.append((st[1:] + (x,), fm[x] @ u_))
    y = st[-1]; nxt.append(((y,) + st[:-1], fm[y] @ u_))
    for i in range(8):
        if commute(st[i], st[i + 1]):
            l = list(st); l[i], l[i + 1] = l[i + 1], l[i]; nxt.append((tuple(l), u_))
    for ns, nu in nxt:
        if ns not in seenb:
            seenb[ns] = nu; dq.append(ns)
            if list(ns) == target: found = nu; break
u0 = found; assert eq(u0 @ Wm @ inv8(u0), Winv)
say("base inverter u0 found (visited %d, %.0fs); u0 W u0^-1 = W^-1: True" % (len(seenb), time.time() - t0))
Iset = []   # (sign, j, matrix)
for sgn in (1, -1):
    for j in range(30):
        c = u0 @ (sgn * mp(Wm, j))
        assert eq(c @ Wm @ inv8(c), Winv)
        Iset.append((sgn, j, c))
assert len({c.tobytes() for _, _, c in Iset}) == 60
def detm(M): return int(round(np.linalg.det(M.astype(float))))
def vecrel(c, v):
    w = c @ v
    return "+" if eq(w, v) else "-" if eq(w, -v) else "moved"
# objects: ten readings as vectors v with y_i(r) = <r, v>
def solve_objs(key):
    Y = np.array([[float(x) for x in l[key]] for l in LA]); M = R.astype(float) @ Cg.astype(float)
    V, res, *_ = np.linalg.lstsq(M, Y, rcond=None)
    assert np.abs(M @ V - Y).max() < 1e-9
    return V.T          # rows: objects in root coordinates
Vs = solve_objs('y'); Vt = solve_objs('yp')
def perm_signs(c, V):
    """c v_i = s v_j  (as sets of +-v): returns list of (j, sign) or None"""
    out = []
    for v in V:
        w = c.astype(float) @ v; hit = None
        for j, u in enumerate(V):
            if np.allclose(w, u, atol=1e-9): hit = (j, 1)
            elif np.allclose(w, -u, atol=1e-9): hit = (j, -1)
        out.append(hit)
    return out
Wst = perm_signs(Wm, Vs); Wtn = perm_signs(Wm, Vt)
def cyc(perm):
    n = len(perm); seen_ = set(); cs = []
    for i in range(n):
        if i in seen_: continue
        o = [i]
        while perm[o[-1]][0] != i: o.append(perm[o[-1]][0])
        seen_ |= set(o); cs.append(o)
    return cs
say("W on the still five (y objects): cycles", cyc(Wst), "signs", [s for _, s in Wst], "; on the turning five (yp):", cyc(Wtn), [s for _, s in Wtn])
cyc3 = [c_ for c_ in cyc(Wst) if len(c_) == 3][0]; cyc2 = [c_ for c_ in cyc(Wst) if len(c_) == 2][0]

# labels
QA = [l['Q'] for l in LA]; T3A = [l['T3'] for l in LA]; YA = [l['Y'] for l in LA]; colA = [l['col'] for l in LA]; kindA = [l['kind'] for l in LA]
QB = [l['Q'] for l in LB]; T3B = [l['T3'] for l in LB]; YB = [l['Y'] for l in LB]; BLB = [l['BL'] for l in LB]; copyB = [l['copy'] for l in LB]; clsB = [l['cls'] for l in LB]
colwB = [l['col_w'] for l in LB]
kconj = {'Q': 'Qbar', 'Qbar': 'Q', 'L': 'Lbar', 'Lbar': 'L', 'd^c': 'dbar', 'dbar': 'd^c', 'u^c': 'ubar(u)', 'ubar(u)': 'u^c', 'e^c': 'ebar', 'ebar': 'e^c',
         'nu^c/singlet': 'nu^c/singlet', 'X': 'X', 'gluon': 'gluon', 'W': 'W'}
cconj = {'3': '3b', '3b': '3', '1': '1', '8': '8'}
Mplus = set(IDX[tuple(int(x) for x in v)] for v in LH.M_PLUS); Mminus = set(IDX[tuple(int(x) for x in v)] for v in LH.M_MINUS)
say("M_PLUS size", len(Mplus), "M_MINUS", len(Mminus), "; copy>0 on M_PLUS:", all((copyB[i] is not None and copyB[i] > 0) == (i in Mplus) for i in range(240)))
def lab_counts(P):
    d = {}
    for nm, lab in (("QA", QA), ("T3A", T3A), ("YA", YA), ("QB", QB), ("T3B", T3B), ("YB", YB), ("BL_B", BLB)):
        d[nm + "_neg"] = sum(1 for i in range(240) if lab[P[i]] == -lab[i]); d[nm + "_keep"] = sum(1 for i in range(240) if lab[P[i]] == lab[i])
        d[nm + "_flip_nonzero"] = sum(1 for i in range(240) if lab[i] != 0 and lab[P[i]] == -lab[i]); d[nm + "_kept_nonzero"] = sum(1 for i in range(240) if lab[i] != 0 and lab[P[i]] == lab[i])
    d["kindA_conj"] = sum(1 for i in range(240) if kindA[P[i]] == kconj[kindA[i]]); d["kindA_same"] = sum(1 for i in range(240) if kindA[P[i]] == kindA[i])
    d["colA_conj_(3<->3b)"] = sum(1 for i in range(240) if colA[P[i]] == cconj[colA[i]]); d["colA_same"] = sum(1 for i in range(240) if colA[P[i]] == colA[i])
    d["colwB_neg"] = sum(1 for i in range(240) if tuple(-x for x in colwB[i]) == tuple(colwB[P[i]])); d["colwB_keep"] = sum(1 for i in range(240) if tuple(colwB[i]) == tuple(colwB[P[i]]))
    mat = [i for i in range(240) if copyB[i] is not None]
    d["n_matter_B"] = len(mat)
    d["copyB_neg"] = sum(1 for i in mat if copyB[P[i]] is not None and copyB[P[i]] == -copyB[i]); d["copyB_keep"] = sum(1 for i in mat if copyB[P[i]] == copyB[i])
    d["handB_flip (M+<->M-)"] = sum(1 for i in range(240) if (i in Mplus and P[i] in Mminus) or (i in Mminus and P[i] in Mplus))
    d["handB_keep"] = sum(1 for i in range(240) if (i in Mplus and P[i] in Mplus) or (i in Mminus and P[i] in Mminus))
    d["clsB_same_coarse"] = sum(1 for i in range(240) if clsB[P[i]].split('(')[0] == clsB[i].split('(')[0])
    d["nameB_conj (name -> -name)"] = sum(1 for i in mat if LB[i]['name'] is not None and LB[P[i]]['name'] == ('-' + LB[i]['name'] if not LB[i]['name'].startswith('-') else LB[i]['name'][1:]))
    return d
negP = perm_of(-I8_)
say("reference: -1 itself:", json.dumps(lab_counts(negP)))
RES['minus_one_labels'] = lab_counts(negP)

def ring_action(P):
    """c maps ring R to ring R' reversed: c(o[t]) = o'[(s - t) mod L]; returns list per ring (R', s) and whether consistent"""
    out = []
    for ri, o in enumerate(rings):
        o2 = ring_of[int(P[o[0]])]; L = len(o); s = pos_of[int(P[o[0]])]
        ok = all(int(P[o[t]]) == rings[o2][(s - t) % L] for t in range(L))
        out.append((o2, s, ok))
    return out
negring = [ring_of[int(negP[o[0]])] for o in rings]
say("ring -> opposite ring (-1):", negring)
RES['ring_opposite'] = negring
info = []
for sgn, j, c in Iset:
    P = perm_of(c); ra = ring_action(P)
    d = dict(sgn=sgn, j=j, order=order8(c), det=detm(c), involution=eq(c @ c, I8_), cb=vecrel(c, bW), cgamma=vecrel(c, gamma), ctheta=vecrel(c, THETA), trace=int(np.trace(c)),
             ringmap=[r[0] for r in ra], ringshift=[r[1] for r in ra], reversed_ok=all(r[2] for r in ra))
    st = perm_signs(c, Vs); tn = perm_signs(c, Vt)
    d['still_perm'] = [(a, b) for a, b in st] if all(x is not None for x in st) else None
    d['turn_perm'] = [(a, b) for a, b in tn] if all(x is not None for x in tn) else None
    d['labels'] = lab_counts(P)
    d['c_to_gv'] = "+" if eq(c.T @ gv, gv) else "-" if eq(c.T @ gv, -gv) else "other"
    info.append(d)
say("orders:", dict(collections.Counter(d['order'] for d in info)), "dets:", dict(collections.Counter(d['det'] for d in info)), "involutions:", [(d['sgn'], d['j']) for d in info if d['involution']])
say("c b = +b:", sum(d['cb'] == '+' for d in info), " c b = -b:", sum(d['cb'] == '-' for d in info), "; c gamma:", dict(collections.Counter(d['cgamma'] for d in info)), "; c theta:", dict(collections.Counter(d['ctheta'] for d in info)), "; c^T gv:", dict(collections.Counter(d['c_to_gv'] for d in info)))
say("all ring images consistent as reversed shifts:", all(d['reversed_ok'] for d in info), "; distinct ring permutations among the 60:", len({tuple(d['ringmap']) for d in info}))
sig = collections.defaultdict(list)
keys = ["QA_neg", "QA_keep", "T3A_neg", "T3A_keep", "YA_neg", "YA_keep", "kindA_conj", "kindA_same", "colA_conj_(3<->3b)", "colA_same", "QB_neg", "QB_keep", "T3B_neg", "T3B_keep", "YB_neg", "YB_keep", "colwB_neg", "colwB_keep", "copyB_neg", "copyB_keep", "handB_flip (M+<->M-)", "handB_keep"]
for d in info: sig[tuple(d['labels'][k] for k in keys)].append((d['sgn'], d['j'], d['cb'], d['order'], d['det']))
say("label signatures over the 60 inverters (columns:", keys, ")")
for k, v in sorted(sig.items(), key=lambda kv: -len(kv[1])): say("  ", k, "x", len(v), "e.g.", v[:3])
RES['inverters'] = info; RES['label_signature_groups'] = {str(k): v for k, v in sig.items()}
# ring map: -1 composed
mpset = collections.Counter()
for d in info:
    mpset["ringmap=oppositeRing_all" if d['ringmap'] == negring else "ringmap=identity" if d['ringmap'] == list(range(23)) else "other"] += 1
say("ring maps: ", dict(mpset))
# the ring of the neg composed with inverter
for d in info:
    pass
# per inverter: fraction of rings sent to own / opposite / other
frac = collections.Counter()
for d in info:
    key = (sum(1 for r in range(23) if d['ringmap'][r] == r), sum(1 for r in range(23) if d['ringmap'][r] == negring[r]))
    frac[key] += 1
say("per inverter (rings to their own ring, rings to their opposite ring): histogram", dict(frac))
RES['ring_to_own_opposite_hist'] = {str(k): v for k, v in frac.items()}
# generations: action on turning five and still objects
say("action on the turning five (permutation, signs) and on the still three/two:")
ac = collections.Counter()
for d in info:
    if d['turn_perm'] is None: ac["no-turn-perm"] += 1; continue
    ac[(tuple(a for a, _ in d['turn_perm']), tuple(s for _, s in d['turn_perm']), tuple((d['still_perm'][i][0], d['still_perm'][i][1]) for i in range(5)) if d['still_perm'] else None)] += 1
for k, v in ac.items(): say("  ", k, "x", v)
RES['object_actions'] = {str(k): v for k, v in ac.items()}

# ---- the involution s (W -> H^-1) with the bridge Delta_5^3
a5 = mp(Wm, 6); b5 = mp(Hm, 6); D5 = a5 @ b5 @ a5; x3 = mp(D5, 3)
assert eq(x3 @ Wm @ inv8(x3), Hm)
Y0 = G @ u0
cands = []
for sgn in (1, -1):
    s_ = Y0 @ (sgn * mp(Wm, 3))
    if eq(s_ @ s_, I8_) and eq(s_ @ Wm @ s_, inv8(Hm)): cands.append((sgn, s_))
say("\ninvolutions s with s W s = H^-1 in Y0 C(W) (s = +-Y0 W^3):", [s for s, _ in cands])
Ilist = {c.tobytes(): (sg, j) for sg, j, c in Iset}
for sgn, s_ in cands:
    cp = inv8(x3) @ s_
    assert eq(cp @ Wm @ inv8(cp), Winv), "c' not an inverter"
    loc = Ilist.get(cp.tobytes())
    di = [d for d in info if (d['sgn'], d['j']) == loc][0]
    say(f"  s = {sgn}*Y0 W^3: c' = Delta_5^-3 s is an inverter: True; = u0 * ({loc[0]}) W^{loc[1]}; order", di['order'], "det", di['det'], "involution", di['involution'], "c b", di['cb'], "ringmap opposite?", di['ringmap'] == negring, "labels", {k: di['labels'][k] for k in keys})
    RES.setdefault('cprime', []).append(dict(s_sign=sgn, loc=loc, info=di))

# =================== 2/3. the walk ===================
say("\n=== 3. THE WALK: lagged right hand against partners, all 23 rings ===")
S8, Rev, T1, X16 = L59.S8, L59.Rev, L59.T1, lib03.X16
Lq, Rq = L59.L, L59.R
def Uh(k, G_): return Rev @ L59.blk(L59.A_(np.asarray(k, float), G_), L59.B_(np.asarray(k, float), G_)) @ S8
rng = np.random.default_rng(20261204)
def nullsp(pairs, tol=1e-8):
    n = pairs[0][0].shape[0]; I = np.eye(n); rows = [np.kron(X.T, I) - np.kron(I, Y) for X, Y in pairs]
    Mx = np.vstack(rows)
    u_, sv, vh = np.linalg.svd(Mx, full_matrices=False); r = int(np.sum(sv > tol)); return vh[r:].conj().T
def inter(Xs, Ys, Xh, Yh):
    n = Xs[0].shape[0]; ns = nullsp(list(zip(Xs, Ys)))
    if ns.shape[1] == 0: return 0, False, None
    c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1]); P = (ns @ c).reshape(n, n, order='F')
    sv = np.linalg.svd(P, compute_uv=False)
    if sv.min() < 1e-6 * sv.max(): return ns.shape[1], False, None
    res = max(np.abs(P @ X - Y @ P).max() / np.abs(P).max() for X, Y in zip(Xh, Yh))
    return ns.shape[1], bool(res < 1e-8), P
# Pi as in run 1859
ks = [rng.normal(size=3) for _ in range(6)]
ns = nullsp([(Uh(k, Lq), Uh(-k, Rq)) for k in ks])
Pi = ns[:, 0].reshape(8, 8, order='F'); i0 = np.argmax(abs(Pi)); Pi = Pi * np.exp(-1j * np.angle(Pi.flat[i0])); Pi = (Pi / np.linalg.norm(Pi) * np.sqrt(8)).real
Pi = np.round(Pi * 2) / 2
qs = [rng.normal(size=3) * 0.4 for _ in range(7)]; qh = [rng.normal(size=3) * 0.4 for _ in range(3)]; QALL = qs + qh
gains_all = sorted({g for r_ in rg for g in r_} | {-g for r_ in rg for g in r_})
UL = {(g, i): Uh(g * q, Lq) for g in gains_all for i, q in enumerate(QALL)}
UR = {(g, i): Uh(g * q, Rq) for g in gains_all for i, q in enumerate(QALL)}
URlag = {k: S8 @ v @ S8 for k, v in UR.items()}
say("Pi^T Pi = 1:", np.abs(Pi.T @ Pi - np.eye(8)).max() < 1e-12, "; per tick U_R'(g;k) = Pi U_L(g;k)^-1 Pi^T:", max(np.abs(URlag[(g, i)] - Pi @ np.linalg.inv(UL[(g, i)]) @ Pi.T).max() for g in gains_all for i in range(len(QALL))),
    "; per tick U_R'(g;k) = T1 U_L(-g;k) T1^T:", max(np.abs(URlag[(g, i)] - T1 @ UL[(-g, i)] @ T1.T).max() for g in gains_all for i in range(len(QALL))))
def day(seq, qi, tab, s=1):
    # s = -1 : momentum reversed. tab(g, i) uses momentum index; reversal via negated gain (gain * q): U(g*(-q)) = U((-g) q)
    P = np.eye(8, dtype=complex)
    for g in seq: P = tab[(s * g, qi)] @ P
    return P
def rot(g, r): L = len(g); return [g[(t + r) % L] for t in range(L)]
def revrot(g, r): L = len(g); return [g[(-t + r) % L] for t in range(L)]
exact_ii = []; exact_formula = []
fam_hits = collections.defaultdict(lambda: collections.defaultdict(list))
for ri, g in enumerate(rg):
    L = len(g)
    Dr = [day(g, i, URlag) for i in range(len(QALL))]
    # exact day-level identities
    h1 = revrot(g, -1)      # g_(-1-t)
    ok_f = max(np.abs(Dr[i] - Pi @ np.linalg.inv(day(h1, i, UL)) @ Pi.T).max() for i in range(len(QALL)))
    ok_ii = max(np.abs(Dr[i] - T1 @ day(g, i, UL, s=-1) @ T1.T).max() for i in range(len(QALL)))
    exact_formula.append(float(ok_f)); exact_ii.append(float(ok_ii))
    # operator-level search
    for fam in ("R", "inv"):
        seqs = {}
        for r in range(L):
            h = rot(g, r) if fam == "R" else revrot(g, r)
            seqs.setdefault(tuple(h), []).append(r)
        for hh, rs in seqs.items():
            for s in (1, -1):
                for iv in (0, 1):
                    Ys = []
                    for i in range(len(QALL)):
                        Y = day(hh, i, UL, s=s); Ys.append(np.linalg.inv(Y) if iv else Y)
                    dim, ok, P = inter(Dr[:7], Ys[:7], Dr[7:], Ys[7:])
                    if ok:
                        fam_hits[ri][(fam, s, iv)].append((rs, dim))
say("day level (exact up to 1e-12): R'_day(g;q) = Pi [L_day(g_(-1-t);q)]^-1 Pi^T, max err over 23 rings:", max(exact_formula))
say("day level: R'_day(g;q) = T1 L_day(g;-q) T1^T (the opposite ring at the same q, same tick order), max err over 23 rings:", max(exact_ii))
RES['exact_day_identity_inverse_of_reversed'] = max(exact_formula); RES['exact_day_identity_opposite'] = max(exact_ii)
cls_ct = collections.Counter(); per_ring = {}
for ri in range(23):
    per_ring[ri] = {f"{k[0]},s={k[1]},inv={k[2]}": [(v_[0][:3], v_[1]) for v_ in vs][:2] for k, vs in fam_hits[ri].items()}
    for k in fam_hits[ri]: cls_ct[k] += 1
say("number of rings (of 23) with a q-independent invertible intertwiner, by (family of partner sequence, q sign s, operator inverse?):")
for k, v in sorted(cls_ct.items()): say("  ", k, v)
RES['partner_class_counts'] = {str(k): v for k, v in cls_ct.items()}
say("rings with NO partner at all in these families:", [ri for ri in range(23) if not fam_hits[ri]])
# does the inverse-turn offset (r = -2) work? separately
inv_turn = {}
for ri, g in enumerate(rg):
    L = len(g); h = revrot(g, -2)
    ok_any = False; res = {}
    Dr = [day(g, i, URlag) for i in range(len(QALL))]
    for s in (1, -1):
        for iv in (0, 1):
            Ys = []
            for i in range(len(QALL)):
                Y = day(h, i, UL, s=s); Ys.append(np.linalg.inv(Y) if iv else Y)
            dim, ok, P = inter(Dr[:7], Ys[:7], Dr[7:], Ys[7:]); res[(s, iv)] = (dim, ok)
    inv_turn[ri] = res
say("inverse turn exactly (partner gains g_(-t-2), same ring read backwards), rings with an intertwiner by (s, inverse?):",
    {k: sum(1 for ri in range(23) if inv_turn[ri][k][1]) for k in [(1, 0), (1, 1), (-1, 0), (-1, 1)]})
RES['inverse_turn_exact_counts'] = {str(k): sum(1 for ri in range(23) if inv_turn[ri][k][1]) for k in [(1, 0), (1, 1), (-1, 0), (-1, 1)]}
# isospectrality of R'_day and the inverse turn's day (spectrum only)
def sd(z1, z2):
    used = set(); mx = 0
    for x in z1:
        d_ = [abs(x - y) if i not in used else 9 for i, y in enumerate(z2)]; i = int(np.argmin(d_)); used.add(i); mx = max(mx, d_[i])
    return mx
iso = []
for ri, g in enumerate(rg):
    h = revrot(g, -2); mxd = 0
    for i in range(3):
        mxd = max(mxd, sd(np.linalg.eigvals(day(g, i, URlag)), np.linalg.eigvals(np.linalg.inv(day(h, i, UL)))), sd(np.linalg.eigvals(day(g, i, URlag)), np.linalg.eigvals(day(h, i, UL))))
    iso.append(mxd)
say("spectra of R'_day against the inverse-turn day (either L_day or its inverse): max set distance over rings", max(iso))
RES['inverse_turn_spectral_distance'] = max(iso)
# cyclic shift between r=-1 and r=-2: conjugator = U_L(g_(L-1) q) ; constant on rings where g_(-1)=0
gm1 = [g[-1] for g in rg]; say("gain g_(-1) = g_(L-1) on the 23 rings:", gm1, "; U_L(0) = Rev S8 constant; rings with g_(-1) = 0:", [ri for ri, v in enumerate(gm1) if v == 0])
# which inverters send R's gain sequence to what family
say("\n--- images c(R) of the 23 rings under the 60 inverters: gain sequence of the image ring in its own orientation vs families of R ---")
def canon(seq):
    L = len(seq); return min(tuple(seq[(t + r) % L]) for t in range(1) for r in range(L))
def fam_of(seq_img, g):
    L = len(g)
    for nm, h in (("R", g), ("opp", [-x for x in g]), ("inv", g[::-1]), ("oppinv", [-x for x in g[::-1]])):
        if len(seq_img) == L and any(rot(h, r) == list(seq_img) for r in range(L)): return nm
    return "other"
img_ct = collections.Counter(); img_by_inv = {}
for d in info:
    cnt = collections.Counter()
    for ri in range(23):
        r2 = d['ringmap'][ri]; fam = fam_of(rg[r2], rg[ri]); cnt[fam] += 1
    img_by_inv[(d['sgn'], d['j'])] = dict(cnt)
    img_ct[tuple(sorted(cnt.items()))] += 1
say("per inverter: how the image ring's own gain sequence relates to R's (R / opp / inv / oppinv / other), histogram over the 60:")
for k, v in img_ct.items(): say("  ", dict(k), "x", v)
RES['image_family_hist'] = {str(k): v for k, v in img_ct.items()}
# rings which are self-opposite / self-reversal
selfopp = [ri for ri in range(23) if negring[ri] == ri]; say("rings equal to their own opposite:", selfopp, "; rings whose gain sequence equals its negative up to rotation:", [ri for ri in range(23) if fam_of([-x for x in rg[ri]], rg[ri]) == "R"], "; reversal-symmetric (up to rotation):", [ri for ri in range(23) if any(rot(rg[ri][::-1], r) == rg[ri] for r in range(len(rg[ri])))])
# operator-level test of the image-ring partner (iii): for the inverter classes, partner = image ring's gains with all rotations
say("\n--- (iii) operator level against the image rings c(R) (own orientation, all rotations), by ring map of each inverter ---")
img_hits = collections.Counter(); img_tested = 0
seen_pairs = set()
for d in info:
    for ri in range(23):
        r2 = d['ringmap'][ri]
        if (ri, r2) in seen_pairs: continue
        seen_pairs.add((ri, r2))
im_ok = collections.defaultdict(list)
for (ri, r2) in sorted(seen_pairs):
    g = rg[ri]; h0 = rg[r2]; L = len(g)
    if len(h0) != L: continue
    Dr = [day(g, i, URlag) for i in range(len(QALL))]
    for r in range(L):
        hh = rot(h0, r)
        for s in (1, -1):
            for iv in (0, 1):
                Ys = []
                for i in range(len(QALL)):
                    Y = day(hh, i, UL, s=s); Ys.append(np.linalg.inv(Y) if iv else Y)
                dim, ok, P = inter(Dr[:7], Ys[:7], Dr[7:], Ys[7:])
                if ok: im_ok[(ri, r2)].append((r, s, iv))
say("(ring, image ring) pairs occurring among the 60 inverters:", len(seen_pairs), "; of them with a fixed intertwiner for some rotation/sign/inverse:", len(im_ok))
nd = [(k, v[:3]) for k, v in im_ok.items() if k[0] != k[1]]
say("  e.g.", list(im_ok.items())[:6])
RES['image_pairs'] = dict(n=len(seen_pairs), ok=len(im_ok), ok_pairs=[list(map(int, k)) for k in im_ok])
# =================== 4/5 the two-hand step, C, P, T ===================
say("\n=== 4/5. THE LAGGED STEP, C, CPT ===")
m0 = 0.3
Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
def step(g, i, s=1): return Mm @ blkd(UL[(s * g, i)], URlag[(s * g, i)])
def dayW(seq, i, s=1):
    P = np.eye(16, dtype=complex)
    for g in seq: P = step(g, i, s) @ P
    return P
errC_tick = max(np.abs(X16 @ step(g, i) @ X16 - step(g, i, -1)).max() for g in gains_all for i in range(len(QALL)))
errC_day = max(np.abs(X16 @ dayW(g, i) @ X16 - dayW([-x for x in g], i)).max() for g in rg for i in range(3))
errC_day_q = max(np.abs(X16 @ dayW(g, i) @ X16 - dayW(g, i, -1)).max() for g in rg for i in range(3))
say("tick: X16 W_lag(g;q) X16 = W_lag(g;-q) = W_lag(-g;q): max err", errC_tick, "; day, all 23 rings: X16 D(R;q) X16 = D(-R;q):", errC_day, "= D(R;-q):", errC_day_q)
say("X16 exchanges the hands (off-diagonal blocks T1^T, T1):", np.abs(X16[:8, 8:] - T1.T).max() < 1e-12, np.abs(X16[8:, :8] - T1).max() < 1e-12)
RES['C_equals_P_equals_X16'] = dict(tick=float(errC_tick), day=float(errC_day), day_q=float(errC_day_q))
# reversal candidates at tick and day level
EPi = np.zeros((16, 16)); EPi[:8, 8:] = Pi.T; EPi[8:, :8] = Pi
cand = {"I": np.eye(16), "X16": X16, "S8+S8": blkd(S8, S8).real, "EPi": EPi, "diag(1,-1)": np.diag([1] * 8 + [-1] * 8).astype(float), "T1+T1": blkd(T1, T1).real, "Pi+Pi": blkd(Pi, Pi).real, "swapS8": X16 @ blkd(S8, S8).real}
tab = {}
for nm, Z in cand.items():
    for s in (1, -1):
        for iv in (0, 1):
            for anti in (0, 1):
                e = 0
                for g in (1, 2, -1):
                    for i in range(3):
                        W_ = step(g, i); Wt = step(g, i, s); Wt = np.linalg.inv(Wt) if iv else Wt
                        Wa = np.conj(W_) if anti else W_
                        e = max(e, np.abs(Z @ Wa @ np.linalg.inv(Z) - Wt).max())
                tab[(nm, s, iv, anti)] = e
good = {k: v for k, v in tab.items() if v < 1e-9}
say("tick level, m = 0.3: fixed Z with Z W(q)^(*) Z^-1 = W(s q)^(inv), candidates among {I, X16, S8+S8, EPi, diag(1,-1), T1+T1, Pi+Pi, X16 S8+S8}: exact ones (name, s, inv, antiunitary):", sorted(good))
RES['tick_symmetry_candidates_exact'] = [list(map(str, k)) for k in good]
# solve classes generally at tick level (unitary q-independent): dims
def classify(fun, n, ks_, kh):
    out = {}
    for anti, s, iv in itertools.product((0, 1), (1, -1), (0, 1)):
        Xs = [fun(i, 1) for i in ks_]; Ys = [fun(i, s) for i in ks_]
        if iv: Ys = [np.linalg.inv(Y) for Y in Ys]
        if anti: Xs = [np.conj(X) for X in Xs]
        Xh = [fun(i, 1) for i in kh]; Yh = [fun(i, s) for i in kh]
        if iv: Yh = [np.linalg.inv(Y) for Y in Yh]
        if anti: Xh = [np.conj(X) for X in Xh]
        out[(anti, s, iv)] = inter(Xs, Ys, Xh, Yh)[:2]
    return out
cl = classify(lambda i, s: step(1, i, s), 16, list(range(7)), list(range(7, 10)))
say("tick level classes (anti, s, inv): (dim, invertible and holds on held-out):", cl)
RES['tick_classes'] = {str(k): v for k, v in cl.items()}
# day level classes on all rings: count rings with each class (unitary only and anti), g periodic day
cc = collections.Counter(); ring_cl = {}
for ri, g in enumerate(rg):
    cl_ = classify(lambda i, s: dayW(g, i, s), 16, list(range(7)), list(range(7, 10)))
    ring_cl[ri] = [k for k, v in cl_.items() if v[1]]
    for k, v in cl_.items():
        if v[1]: cc[k] += 1
say("day level: number of rings (of 23) with each exact class (anti, s, inv):", dict(cc))
RES['day_class_counts'] = {str(k): v for k, v in cc.items()}
# CPT: is class (unitary, s=-1, inv) solved by X16-type element? and relation: composite of T (q kept, inverse) and C (X16) 
# day-level: does X16-conjugation plus inversion give W(q)^-1 ~ ... : test fixed Z for (s=-1, inv) per ring and whether Z X16 solves (s=+1, inv)
zt = []
for ri, g in enumerate(rg):
    Xs = [dayW(g, i) for i in range(7)]; Ys1 = [np.linalg.inv(dayW(g, i, -1)) for i in range(7)]
    ns = nullsp(list(zip(Xs, Ys1)))
    zt.append(ns.shape[1])
say("day level: dim of the space of q-independent Z with Z D(q) Z^-1 = D(-q)^-1 (CPT-type), per ring:", zt)
RES['cpt_dims'] = zt

# ---- extra checks (added after the first run, same run): explicit conjugations
say("\n=== extra: explicit conjugations ===")
XR = Rev @ S8
say("U_L(0) = Rev S8:", np.abs(UL[(0, 0)] - XR).max() < 1e-14)
e_inv2 = []; 
for ri, g in enumerate(rg):
    h2 = revrot(g, -2)
    e = max(np.abs(day(g, i, URlag) - Pi @ XR.T @ np.linalg.inv(day(h2, i, UL)) @ XR @ Pi.T).max() for i in range(len(QALL)))
    e2 = max(np.abs(day(g, i, URlag) - Pi @ XR @ np.linalg.inv(day(h2, i, UL)) @ XR.T @ Pi.T).max() for i in range(len(QALL)))
    e_inv2.append((ri, float(min(e, e2))))
say("R'_day = Pi X^-1 [L_day(g_(-2-t);q)]^-1 X Pi^T with X = Rev S8 (or X^T), error by ring:", [round(v, 12) for _, v in e_inv2])
RES['inverse_turn_explicit_err'] = e_inv2
# ring 22 (momentum-dependent shift): find the intertwiner and look at it
g22 = rg[22]; h2 = revrot(g22, -2)
Dr = [day(g22, i, URlag) for i in range(len(QALL))]; Ys = [np.linalg.inv(day(h2, i, UL)) for i in range(len(QALL))]
d_, ok_, P_ = inter(Dr[:7], Ys[:7], Dr[7:], Ys[7:])
say("ring 22: gains", g22, "inverse-turn partner gains", h2, "intertwiner dim", d_, ok_, "; is it Pi-type (entries multiples of 1/2 after scaling)?", None if P_ is None else float(np.abs(np.round(P_ / np.abs(P_).max() * 2) / 2 - P_ / np.abs(P_).max()).max()))
# which rotation offset works for (R, s=-1, inv=0), and for (R,+1,1)
off = {ri: [v_[0] for v_ in fam_hits[ri][('R', -1, 0)]] for ri in range(23)}
say("rotation offsets r (partner gains g_(t+r)) with a fixed intertwiner for R'_day ~ L_day(R;-q), per ring:", {ri: sorted(x for rs in off[ri] for x in rs)[:6] for ri in range(23)})
say("rings lacking (R,+1,inverse): ", [ri for ri in range(23) if ('R', 1, 1) not in fam_hits[ri]], "; rings lacking (inv,+1,inverse)", [ri for ri in range(23) if ('inv', 1, 1) not in fam_hits[ri]])
# tick-level T and CPT matrices
def solveZ(anti, s, iv):
    Xs = [step(1, i, 1) for i in range(7)]; Ys = [step(1, i, s) for i in range(7)]
    if iv: Ys = [np.linalg.inv(Y) for Y in Ys]
    if anti: Xs = [np.conj(X) for X in Xs]
    ns = nullsp(list(zip(Xs, Ys))); P = ns[:, 0].reshape(16, 16, order='F'); i0 = np.argmax(abs(P)); P = P * np.exp(-1j * np.angle(P.flat[i0])); return P / np.abs(P).max()
Zs = {k: solveZ(*k) for k in [(0, 1, 1), (0, -1, 1), (0, -1, 0), (1, 1, 0), (1, 1, 1), (1, -1, 0), (1, -1, 1)]}
Zt, Zc, Zp = Zs[(0, 1, 1)], Zs[(0, -1, 1)], Zs[(0, -1, 0)]
def prop(A, B): 
    a = A.reshape(-1); b = B.reshape(-1); c = (a.conj() @ b) / (a.conj() @ a); return float(np.abs(c * a - b).max())
say("tick: Z_P (U,-q,no inv) proportional to X16:", prop(Zp, X16), "; Z_T (U,+q,inv) off-diagonal/diagonal block norms:", float(np.abs(Zt[:8, 8:]).max()), float(np.abs(Zt[:8, :8]).max()), "; Z_CPT (U,-q,inv) block norms:", float(np.abs(Zc[:8, 8:]).max()), float(np.abs(Zc[:8, :8]).max()))
say("Z_CPT proportional to Z_T X16:", prop(Zt @ X16, Zc), "; Z_T^2 = scalar?", float(np.abs(Zt @ Zt / (Zt @ Zt)[0, 0] - np.eye(16)).max()), "; Z_T proportional to X16 (hand swap)?", prop(X16, Zt), "; Z_T diagonal blocks vs hands: Z_T hand-preserving?", float(np.abs(Zt[:8, 8:]).max()) < 1e-9)
say("residual |X16 W(q) X16 - W(q)^-1| (is the hand swap the reversal?):", max(np.abs(X16 @ step(1, i) @ X16 - np.linalg.inv(step(1, i))).max() for i in range(3)))
RES['tick_T_CPT'] = dict(ZT_offblock=float(np.abs(Zt[:8, 8:]).max()), ZT_diagblock=float(np.abs(Zt[:8, :8]).max()), ZCPT_offblock=float(np.abs(Zc[:8, 8:]).max()), ZCPT_diag=float(np.abs(Zc[:8, :8]).max()))

json.dump(RES, open(HERE + "/results.json", "w"), indent=1, default=str)
open(HERE + "/out.txt", "w").write("\n".join(OUT))
