import sys; sys.dont_write_bytecode = True
"""Run 1887: is the handedness of the weak force forced, or a placement? See lab_notes.md.
Walk operators: walk.py in this folder (copied). E8 labels/bracket: library modules only (lib_batch9, lib_hinge, run1857/common), imported read-only."""
import sys, os, json, itertools, collections
sys.dont_write_bytecode = True
ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
for p in ("sims/run1857", "sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
import scipy.sparse as sp
from fractions import Fraction as Fr
from walk import *
from common import *                    # R, IDX, Wm, perm_of, LA, LB, C8 ...
import lib_batch9 as ln9
import lib_hinge as LH

OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
nm = lambda X: float(np.abs(X).max())
rng = np.random.default_rng(20261204)
Pi, T1 = rebuild_Pi_T1(rng); X16 = swapW(T1)
def Wstep(g, k, m):
    k = np.asarray(k, float); Z = np.zeros((8, 8))
    return Mm(X16, m) @ np.block([[UL(g*k), Z], [Z, URlag(g*k)]])
def D0(g, k):
    k = np.asarray(k, float); Z = np.zeros((8, 8)); return np.block([[UL(g*k), Z], [Z, URlag(g*k)]])

# =================== 0. the operators ===================
say("=== 0. WALK OPERATORS (rebuilt here) ===")
k = rng.normal(size=3)
r0 = dict(Pi_orth=nm(Pi@Pi.T-np.eye(8)), Pi_UL_UR=nm(Pi@UL(k)@Pi.T-UR(-k)), T1_UL_URinv=nm(T1@UL(k)@T1.T-np.linalg.inv(UR(k))),
          lag_inv=nm(S8@UR(k)@S8-Pi@np.linalg.inv(UL(k))@Pi.T), lag_T1=nm(S8@UR(k)@S8-T1@UL(-k)@T1.T))
say("Pi entries", sorted(set(np.round(Pi.flatten(), 6))), r0)
RES["identities"] = r0
gains_seen = [1, 2, -1, -2, 3]
r0b = {}
for g in gains_seen:
    for m in (0.0, 0.3):
        W = Wstep(g, k, m)
        r0b[f"g{g}_m{m}"] = dict(unit=nm(W@W.conj().T-np.eye(16)), parity=nm(X16@W@X16-Wstep(g, -k, m)), C_gain=nm(Wstep(g, -k, m)-Wstep(-g, k, m)))
say("unitarity, X16 W(g,k) X16 = W(g,-k), W(g,-k) = W(-g,k):", {a: {x: float(f"{y:.1e}") for x, y in b.items()} for a, b in r0b.items()})
RES["step_identities"] = r0b

# =================== 1. operators: which subspaces are exchanged by what ===================
say("\n=== 1. WHAT EXCHANGES WHAT (q-independent unitary intertwiners, double precision, 14 momenta + 4 held out) ===")
ks = [rng.normal(size=3)*0.7 for _ in range(14)]; held = [rng.normal(size=3)*0.7 for _ in range(4)]
def dim_and_held(pairs_fun, n):
    ns = nullsp([pairs_fun(k) for k in ks]); d = ns.shape[1]
    U = unitary_part(ns, n); h = None
    if U is not None:
        h = max(nm(U@pairs_fun(kk)[0]-pairs_fun(kk)[1]@U) for kk in held)
    return d, (U is not None), h
g1 = 1.0
cases = {
 "L(g)->L(g)   (commutant)":         lambda k: (UL(g1*k), UL(g1*k)),
 "L(g)->L(-g)  (label flip, hand kept)": lambda k: (UL(g1*k), UL(-g1*k)),
 "L(g)->R'(g)  (lagged R, same label)": lambda k: (UL(g1*k), URlag(g1*k)),
 "L(g)->R'(-g) (lagged R, opposite label)": lambda k: (UL(g1*k), URlag(-g1*k)),
 "L(g)->R(g)   (unlagged R, same label)": lambda k: (UL(g1*k), UR(g1*k)),
 "L(g)->R(-g)  (unlagged R, opposite label)": lambda k: (UL(g1*k), UR(-g1*k)),
 "L(g)->L(g)^-1": lambda k: (UL(g1*k), np.linalg.inv(UL(g1*k))),
}
res1 = {}
for name, f in cases.items():
    d, hasU, h = dim_and_held(f, 8)
    res1[name] = dict(dim=d, unitary=hasU, held=h)
    say(f"  {name:45s} dim {d}  unitary element {hasU}  held-out residual {h if h is None else float(f'{h:.1e}')}")
RES["hand_intertwiners"] = res1

say("  full 16-wire massive step (m = 0.3), intertwiners P W(g,k) = W(g',k') P:")
def block_dims(pairs_fun):
    ns = nullsp([pairs_fun(k) for k in ks]); d = ns.shape[1]
    out = dict(total=d)
    if d == 0: out.update(diag_only=0, off_only=0); return out
    Pm = [ns[:, i].reshape(16, 16, order='F') for i in range(d)]
    mask_off = np.zeros((16, 16), bool); mask_off[:8, 8:] = True; mask_off[8:, :8] = True
    def sub_dim(mask):   # dimension of {c : (sum c_i P_i)[mask] = 0}
        A = np.array([p[mask] for p in Pm]).T
        sv = np.linalg.svd(A, compute_uv=False) if A.size else np.array([])
        return d - int(np.sum(sv > 1e-8))
    out["diag_only"] = sub_dim(mask_off); out["off_only"] = sub_dim(~mask_off)
    return out
m1 = 0.3
cases16 = {
 "W(g,k)->W(g,k)    commutant": lambda k: (Wstep(1, k, m1), Wstep(1, k, m1)),
 "W(g,k)->W(g,-k)   parity (momentum reversed)": lambda k: (Wstep(1, k, m1), Wstep(1, -k, m1)),
 "W(g,k)->W(-g,k)   label a->-a": lambda k: (Wstep(1, k, m1), Wstep(-1, k, m1)),
}
res16 = {}
for name, f in cases16.items():
    res16[name] = block_dims(f); say(f"  {name:48s}", res16[name])
RES["step_intertwiners"] = res16
say("  [W(g,-k) = W(-g,k) exactly: label flip and momentum reversal are the same map on the step; diag_only = hand-preserving, off_only = hand-swapping]")

# gains: the true tick gains of the 240 roots (copied set-up from run 1863)
Cg = ln9.C8.astype(np.int64)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
Wperm = perm_of(Wm)
NEGI = np.array([IDX[tuple(int(x) for x in -r)] for r in R])
gt = np.array([[GAIN[np.linalg.matrix_power(np.eye(1), 1).shape[0] and 0] for _ in range(1)]]) if False else None
# gains along the day: g_t(a) = GAIN[W^t a]
Wp = np.arange(240); GT = []
for t in range(30):
    GT.append(GAIN[Wp]); Wp = Wperm[Wp]
GT = np.array(GT)      # (30, 240)
say("\n  gains: values", sorted(set(GAIN.tolist())), "; g(-a) = -g(a) on all roots and ticks:", bool((GT[:, NEGI] == -GT).all()),
    "; label step commutes with a->-a:", bool((Wperm[NEGI] == NEGI[Wperm]).all()))
# J_X = (a -> -a) x X16 commutes with the label-coupled step at every tick (all 240 labels, all 30 ticks, one momentum, m = 0 and 0.3)
kk = rng.normal(size=3); worst = 0.0
for m in (0.0, 0.3):
    for t in range(30):
        for a in range(240):
            Wa = Wstep(int(GT[t, a]), kk, m); Wna = Wstep(int(GT[t, NEGI[a]]), kk, m)
            worst = max(worst, nm(X16@Wa@X16-Wna))
say(f"  J_X = (a -> -a) x X16 commutes with the labelled lagged step, 240 labels x 30 ticks x m in (0, 0.3): worst residual {worst:.1e}")
RES["JX_commutes_worst"] = worst
# no hand-preserving map does it: label flip alone
worst_flip = max(nm(Wstep(int(GT[0, a]), kk, 0.3) - Wstep(int(GT[0, NEGI[a]]), kk, 0.3)) for a in range(240))
say(f"  label flip a -> -a alone (hands kept, same momentum): worst |W_a - W_(-a)| = {worst_flip:.2f} (not a symmetry; flat rings g = 0 excepted)")
# J_X^2 = 1 and the two J-sectors carry the same step
say("  J_X^2: X16^2 = 1:", nm(X16@X16-np.eye(16)) < 1e-14, "; so per pair {a,-a} (32 wires) the step is W_a + X16 W_a X16 = two copies of W_a (sectors J_X = +1, -1 isospectral).")
# antiunitary partner at m = 0
z = rng.normal(size=3)
cm0 = nm(X16@np.conj(Wstep(1, -z, 0.0))@X16-Wstep(1, z, 0.0)); cm1 = nm(X16@np.conj(Wstep(1, -z, 0.3))@X16-Wstep(1, z, 0.3)); cm1m = nm(X16@np.conj(Wstep(1, -z, 0.3))@X16-Wstep(1, z, -0.3))
say(f"  antiunitary Theta = X16 K (energy reversing): Theta W Theta^-1 = W at m = 0: {cm0:.1e}; at m = 0.3: {cm1:.2f}; equals W(-m): {cm1m:.1e}")
RES["theta"] = dict(m0=cm0, m03=cm1, m03_vs_minus_m=cm1m)

# chirality and counts
say("\n  chirality of one hand's spin-1/2 sector (first-order generators at k = 0, sign of [G0,G1] against i G2) and band count")
def gens(Ufun, h=1e-6):
    V0 = Ufun(np.zeros(3)); w, v = np.linalg.eig(V0)
    idx = [i for i in range(8) if abs(w[i]-1) < 1e-8]; Q, _ = np.linalg.qr(v[:, idx]); Gs = []
    for a in range(3):
        e = np.zeros(3); e[a] = h
        g = Q.conj().T@((Ufun(e)-Ufun(-e))/(2*h))@Q/1j; Gs.append((g+g.conj().T)/2)
    return Gs
def chir(Gs):
    c = Gs[0]@Gs[1]-Gs[1]@Gs[0]
    return +1 if nm(c-1j*Gs[2]) < 1e-6 else (-1 if nm(c+1j*Gs[2]) < 1e-6 else 0)
chi = {"L(g=+1)": chir(gens(lambda k: UL(k))), "L(g=-1)": chir(gens(lambda k: UL(-k))),
       "R'(g=+1)": chir(gens(lambda k: URlag(k))), "R'(g=-1)": chir(gens(lambda k: URlag(-k)))}
say("   ", chi, " (L on a and R' on -a have the same sign; the two hands of one root have opposite sign)")
RES["chirality"] = chi
kg = np.array([0.31, 0.47, 0.83])
ph = np.sort(np.angle(np.linalg.eigvals(UL(kg))))
wv = np.arccos(np.prod(np.cos(kg/2))); th = 0.5*np.arccos(np.prod(np.cos(kg)))
want = {"+w": wv, "-w": -wv, "+th": th, "-th": -th, "+(pi-th)": np.pi-th, "-(pi-th)": -(np.pi-th), "0": 0.0, "pi": np.pi}
found = {n: int(np.sum(np.abs(np.exp(1j*ph)-np.exp(1j*v)) < 1e-9)) for n, v in want.items()}
say("   band multiplicities of one hand at a generic k:", found)
RES["bands"] = found

# =================== 2. labels, the W vertex without a projector ===================
say("\n=== 2. THE W VERTEX WITH NO PROJECTOR ===")
rt = [tuple(int(x) for x in r) for r in R]
W15 = np.linalg.matrix_power(Wm, 15); ng = [i for i in range(240) if (W15@R[i] == -R[i]).all()]
gamA = rt[ng[0]]
n2B = [i for i, l in enumerate(LB) if l['cls'] == 'W_boson']
gamB = rt[n2B[0]]
say("  W roots: reading A gamma =", gamA, "(index", ng[0], "); reading B n_2 =", gamB, "(index", n2B[0], ")")
def wvert(gam):
    """|N(+gam,a)| + |N(-gam,a)| per root: the bracket's W vertex, hand-independent"""
    ngam = tuple(-x for x in gam); out = []
    for a in rt: out.append(abs(LH.bracket_N(gam, a)) + abs(LH.bracket_N(ngam, a)))
    return np.array(out)
wB = wvert(gamB); wA = wvert(gamA)
ipB = np.array([int(np.array(gamB) @ Cg @ r) for r in R]); ipA = np.array([int(np.array(gamA) @ Cg @ r) for r in R])
say("  hand-independent root level: vertex nonzero  <=>  <a, W root> = -+1:", bool(((wB > 0) == (np.abs(ipB) == 1)).all()), bool(((wA > 0) == (np.abs(ipA) == 1)).all()),
    "; counts of roots with vertex != 0 (B, A):", int((wB > 0).sum()), int((wA > 0).sum()))
Mplus = set(LH.M_PLUS); Mminus = set(LH.M_MINUS)
mat_idx = [i for i in range(240) if rt[i] in Mplus or rt[i] in Mminus]
assert len(mat_idx) == 128
sign_of = {i: (+1 if rt[i] in Mplus else -1) for i in mat_idx}
# content assignments: which wires (label, hand) are occupied
contents = {
  "C1 (L on M+, R on M-)": lambda i, h: (sign_of[i] == +1) == (h == "L"),
  "C2 (R on M+, L on M-)": lambda i, h: (sign_of[i] == +1) == (h == "R"),
  "V  (both hands everywhere)": lambda i, h: True,
  "M  (L on all 128: mirror families)": lambda i, h: h == "L",
}
tab = {}
for cn, occ in contents.items():
    cnt = collections.Counter()
    for i in mat_idx:
        for h in ("L", "R"):
            if occ(i, h):
                kind = "particle" if (sign_of[i] == +1) == (h == "L") else "other"
                key = (h, "M+" if sign_of[i] == 1 else "M-")
                cnt[key + ("W!=0" if wB[i] > 0 else "W=0",)] += 1
    tab[cn] = {f"{a}/{b}/{c}": v for (a, b, c), v in sorted(cnt.items())}
    say(f"  {cn}: wires (hand/sign of label/W vertex) -> count", tab[cn])
RES["W_vertex_by_content_B"] = tab
say("  => in C1 the vertex (no projector) is nonzero on exactly 32 of 64 left wires (the doublets of M+: left-handed particles) and 32 of 64 right wires (the doublets of M-: right-handed antiparticles); zero on the singlet wires.")

# SM names, copy 1 (reading B)
say("\n  Table, copy 1, reading B (old labels). Z weight = T3 - Q s2 with s2 = 3/8 (from memory: SU(5)/SO(10) level, a guide); Q, T3 are the roots' own labels")
rowsB = []
names = {}
for i in mat_idx:
    l = LB[i]
    if l['copy'] == 1 or (l['copy'] == -1):
        names[i] = l
s2 = Fr(3, 8)
def lab(i): return LB[i]
for i in sorted(names, key=lambda j: (-sign_of[j], str(LB[j]['name']))):
    l = LB[i]
    Q = l['Q']; T3 = l['T3']; zw = T3 - Q*s2
    for hand in ("L", "R"):
        inC1 = contents["C1 (L on M+, R on M-)"](i, hand)
        rowsB.append(dict(name=l['name'], label_sign=sign_of[i], hand=hand, in_C1=bool(inC1), Q=str(Q), T3=str(T3), W=int(wB[i] > 0), photon=str(Q), Z=str(zw)))
for r in rowsB:
    if r['in_C1']:
        say(f"   {r['name']:>6s} {r['hand']}  Q={r['Q']:>4s} T3={r['T3']:>4s}  W={r['W']}  photon={r['photon']:>4s}  Z={r['Z']:>6s}")
RES["table_copy1_C1"] = [r for r in rowsB if r['in_C1']]
RES["table_copy1_all"] = rowsB
# textbook comparison: left-handed field f (a in M+): gL = T3 - Q s2 ; its right-handed antiparticle: -gL ; textbook right-handed e: gR = -Q s2
ok = True
for i in sorted(names):
    if sign_of[i] == +1:
        l = LB[i]; gL = l['T3']-l['Q']*s2                       # left wire of the particle
        j = NEGI[i]; lj = LB[j]; gAnti = lj['T3']-lj['Q']*s2   # right wire of its antiparticle
        ok &= (gAnti == -gL)
say("  Z weight of the right-handed antiparticle wire = minus that of its left-handed particle, all 16 of copy 1:", ok)
# textbook pattern: SM right-handed electron (anti-e^c) has g_R = -Q s2 = +s2 ; left-handed e: -1/2 + s2
e_c = [i for i in names if LB[i]['name'] == 'e^c' and sign_of[i] == 1][0]; e_l = [i for i in names if LB[i]['name'] == 'e' and sign_of[i] == 1][0]
say(f"  electron: left wire e (Q={LB[e_l]['Q']}, T3={LB[e_l]['T3']}): g = {LB[e_l]['T3']-LB[e_l]['Q']*s2}; right-handed electron = wire -e^c (Q={LB[NEGI[e_c]]['Q']}, T3={LB[NEGI[e_c]]['T3']}): g = {LB[NEGI[e_c]]['T3']-LB[NEGI[e_c]]['Q']*s2}; textbook g_L = -1/2 + s2 = {Fr(-1,2)+s2}, g_R = s2 = {s2}")

# reading A, by kind: vertex and charges
say("\n  reading A (tick frame), by kind: vertex W, Q, T3, Y, count")
kindsA = collections.defaultdict(lambda: collections.Counter())
for i in range(240):
    l = LA[i]; kindsA[l['kind']][(int(wA[i] > 0), str(l['Q']), str(l['T3']), str(l['Y']))] += 1
for kd in ("Q", "u^c", "d^c", "e^c", "L", "nu^c/singlet", "Qbar", "ubar(u)", "dbar", "ebar", "Lbar"):
    say(f"   {kd:13s}", dict(kindsA[kd]))
RES["readingA_kinds"] = {kd: {str(a): v for a, v in c.items()} for kd, c in kindsA.items()}
wA_by_kind = {kd: sorted(set(a[0] for a in c)) for kd, c in kindsA.items()}
say("  vertex nonzero by kind (0 = never, 1 = always, [0,1] = mixed):", wA_by_kind)
RES["readingA_W_by_kind"] = wA_by_kind

# =================== 3. the graph of couplings: does anything select a component? ===================
say("\n=== 3. HOPS, HANDS, COMPONENTS ===")
higgs = [i for i, l in enumerate(LB) if l['cls'] == 'Higgs_10_6']
# the (10,6) of the matter D8 (CRY-1055): the 112 non-matter roots are D8; take away SO(10) (nodes 1-5 only: coordinates 6-8 zero) and the 12 room carriers
nonmat = [i for i in range(240) if i not in sign_of]
so10 = [i for i in nonmat if all(x == 0 for x in rt[i][5:])]
room = [i for i, l in enumerate(LB) if l['cls'] == 'room_carrier']
other = [i for i in nonmat if i not in so10 and i not in room]
say(f"  D8 of the matter: non-matter roots {len(nonmat)}, SO(10) {len(so10)}, room carriers {len(room)}, (10,6) = the rest: {len(other)} (contains the 24 Higgs_10_6: {set(higgs) <= set(other)})")
rootset = {rt[i]: i for i in range(240)}
def hops(hset):
    E = []
    for a in mat_idx:
        for h in hset:
            s = tuple(x+y for x, y in zip(rt[a], rt[h]))
            if s in rootset and rootset[s] in sign_of: E.append((a, rootset[s]))
    return E
class UF:
    def __init__(s): s.p = {}
    def f(s, x):
        s.p.setdefault(x, x)
        while s.p[x] != x: s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b): s.p[s.f(a)] = s.f(b)
for nmh, hs in (("Higgs_10_6 (24)", higgs), ("(10,6) of the matter D8 (60: 24 doublets + 36 triplets)", other)):
    E = hops(hs)
    same = sum(1 for a, b in E if sign_of[a] == sign_of[b]); diff = len(E)-same
    u = UF()
    for i in mat_idx: u.u(("L", i), ("L", i)); u.u(("R", i), ("R", i))
    for a, b in E: u.u(("L", a), ("R", b)); u.u(("R", a), ("L", b))     # hop and hand swap (a Higgs-hop mass)
    comps_hop = len({u.f(x) for x in u.p})
    u2 = UF()
    for i in mat_idx: u2.u(("L", i), ("R", i))                            # the walk's own mass X16
    comps_X = len({u2.f(x) for x in u2.p})
    u3 = UF()
    for a, b in E: u3.u(("L", a), ("R", b)); u3.u(("R", a), ("L", b))
    for i in mat_idx: u3.u(("L", i), ("R", i))
    comps_both = len({u3.f(x) for x in u3.p})
    ul = UF()
    for a, b in E: ul.u(a, b)
    for i in mat_idx: ul.u(i, i)
    comps_lab = len({ul.f(x) for x in ul.p})
    # the two C1/C2 components under hop+swap
    cl = collections.Counter()
    for x in u.p: cl[u.f(x)] += 1
    say(f"  {nmh}: hops among the 128 matter roots {len(E)}; same-sign hops {same}, M+<->M- hops {diff}; label graph components {comps_lab};"
        f" wire components: Higgs-hop+hand-swap {comps_hop} (sizes {sorted(cl.values())}), walk's X16 mass alone {comps_X}, both {comps_both}")
    RES.setdefault("components", {})[nmh] = dict(hops=len(E), same_sign=same, cross=diff, label_components=comps_lab, hop_swap=comps_hop, X16_only=comps_X, both=comps_both)
# is C1 closed under the Higgs hop+swap? and not under X16
E = hops(higgs)
closed_h = all(contents["C1 (L on M+, R on M-)"](b, "R" if sign_of[a] == 1 else "L") for a, b in E if sign_of[a] == 1)
open_X = not all(contents["C1 (L on M+, R on M-)"](i, "R" if sign_of[i] == 1 else "L") for i in mat_idx)
say("  C1 closed under Higgs-hop+swap:", closed_h, "; X16 (same-label swap) takes C1 wires out of C1:", open_X)
# W hops (hand preserving) stay in the same component
gB = gamB; gBn = tuple(-x for x in gB)
Wh = [(a, rootset[tuple(x+y for x, y in zip(rt[a], g_))]) for a in mat_idx for g_ in (gB, gBn) if tuple(x+y for x, y in zip(rt[a], g_)) in rootset and rootset[tuple(x+y for x, y in zip(rt[a], g_))] in sign_of]
say("  W hops (hand kept) among matter roots:", len(Wh), "; all stay inside M+ or inside M-:", all(sign_of[a] == sign_of[b] for a, b in Wh))
RES["W_hops_same_sign"] = bool(all(sign_of[a] == sign_of[b] for a, b in Wh))
RES["C1_closed_under_hop_swap"] = bool(closed_h); RES["X16_leaves_C1"] = bool(open_X)

# =================== 4. mass: the walk's swap in the walk's variables, against the bracket ===================
say("\n=== 4. THE MASS TERM ===")
# J-reduction: sector J_X = +1 of the 240 x 16 space; coordinates psi_L(a) in C^8 (all 240 labels); psi(-a, R, T1 v) = psi(a, L, v)
kk = rng.normal(size=3); gt0 = GT[0]
def full_step(t, m):
    blocks = [sp.csr_matrix(Wstep(int(GT[t, a]), kk, m)) for a in range(240)]
    return sp.block_diag(blocks, format='csr')
def embed(psiL):
    """psiL: (240, 8) -> full vector (240*16) in the J=+1 sector"""
    v = np.zeros((240, 16), complex)
    for a in range(240):
        v[a, :8] += psiL[a]                      # (a, L, v)
        v[NEGI[a], 8:] += T1 @ psiL[a]           # (-a, R, T1 v)
    return v.reshape(-1)
def reduce(v):
    v = v.reshape(240, 16); return v[:, :8].copy()
psi = rng.normal(size=(240, 8)) + 1j*rng.normal(size=(240, 8)); psi /= np.linalg.norm(psi)
for m in (0.0, 0.3):
    Wf = full_step(5, m); v = embed(psi)
    inv_ok = nm(embed(reduce(v)) - v)
    # J=+1 sector invariant
    w = Wf @ v; inv2 = nm(embed(reduce(w)) - w)
    # reduced step: (cos m - i sin m F) (+)_a U_L(g_a k), F = label flip
    UL_all = np.array([UL(int(GT[5, a])*kk) for a in range(240)])
    D = np.einsum('aij,aj->ai', UL_all, psi)
    Fm = D[NEGI]                                  # F psi: (F psi)(a) = psi(-a)
    red = np.cos(m)*D - 1j*np.sin(m)*Fm
    err = nm(reduce(w) - red)
    say(f"  m = {m}: embedded vector in J=+1 sector ({inv_ok:.1e}); step keeps the sector ({inv2:.1e}); reduced step = (cos m - i sin m F) (+)_a U_L(g_a k), F = label flip a->-a, wires untouched: residual {err:.1e}")
    RES.setdefault("J_reduction", {})[str(m)] = dict(sector=inv_ok, closed=inv2, residual=err)
# bracket
say("  the bracket's label hop B_h = ad(E_h) (a -> a+h, coefficient N(h,a)) against the Killing pairing F (a -> -a):")
def Tmat(h):
    T = np.zeros((240, 240))
    for a in range(240):
        for b in range(240):
            s = tuple(x+y+z for x, y, z in zip(rt[a], rt[b], rt[h]))
            if all(x == 0 for x in s): T[a, b] = LH.bracket_N(rt[a], rt[b])
    return T
# T_h[a,b] = N(a,b) if a + b = -h : the trilinear form K([e_a,e_b], e_h) up to the normalisation of K on (c,-c)
asym_err = 0.0; sym_err = 0.0; nonzero = 0
hs = list(range(240))
for h in hs:
    # build sparse: for each a with a + rt[h] a root c (so b = -(a + h)) ... direct loop over a and b = -(a+h)
    for a in range(240):
        c = tuple(x+y for x, y in zip(rt[a], rt[h]))
        if c in rootset:
            b = NEGI[rootset[c]]
            nab = LH.bracket_N(rt[a], rt[b]); nba = LH.bracket_N(rt[b], rt[a])
            nonzero += 1; asym_err = max(asym_err, abs(nab+nba))
say(f"  T(a,b,h) = N(a,b) on a+b+h = 0 (all 240 h, {nonzero} nonzero entries): max |T(a,b,h)+T(b,a,h)| = {asym_err}")
Fsym = (NEGI[NEGI] == np.arange(240)).all()
say("  Killing flip F is symmetric (F^T = F):", bool(Fsym), "; so with the spinor epsilon (antisymmetric): epsilon x F is antisymmetric = an allowed Majorana-type bilinear of one multiplet of anticommuting fields; epsilon x T_h is symmetric = vanishes (CRY-1186 (a)).")
RES["bracket_antisym_err"] = asym_err; RES["bracket_nonzero_entries"] = nonzero

# =================== 5. mirror count ===================
say("\n=== 5. MIRRORS ===")
def wt_B(i):
    l = LB[i]; return (tuple(l['col_w']), str(l['T3']), str(l['Y']))
def wtBL(i):
    l = LB[i]; return (tuple(l['col_w']), str(l['T3']), str(l['Y']), str(l['BL']))
def neg_wt(w):
    col, T3, Y = w[:3]
    return (tuple(-x for x in col), str(-Fr(T3)), str(-Fr(Y))) + tuple(str(-Fr(x)) for x in w[3:])
for tag, wf in (("SM weights (colour, T3, Y)", wt_B), ("with B-L", wtBL)):
    ML = collections.Counter(wf(i) for i in mat_idx if sign_of[i] == 1)
    MR = collections.Counter(wf(i) for i in mat_idx if sign_of[i] == -1)
    left_self_conj = sum(v for w, v in ML.items() if neg_wt(w) in ML)
    # left-handed content C1 has weights ML; its conjugate (right-handed antiparticles) MR = -ML
    anti_ok = all(MR[neg_wt(w)] == v for w, v in ML.items()) and sum(MR.values()) == sum(ML.values())
    say(f"  reading B, {tag}: left-handed content C1 has {sum(ML.values())} fields; fields whose negated weight is also a left-handed field: {left_self_conj}; right-handed content = exactly the negated weights: {anti_ok}")
    RES.setdefault("mirror_B", {})[tag] = dict(left=sum(ML.values()), left_with_left_conjugate=left_self_conj, right_is_negation=anti_ok,
                                               which=[str(w) for w, v in ML.items() if neg_wt(w) in ML][:5])
# the same for the vector-like content V: left-handed fields = all 128 (M+ and M-)
MLV = collections.Counter(wt_B(i) for i in mat_idx)
selfc = sum(v for w, v in MLV.items() if neg_wt(w) in MLV)
say(f"  content M (L on all 128): left-handed fields {sum(MLV.values())}, of which with a left-handed conjugate: {selfc}")
RES["mirror_B_M"] = dict(total=sum(MLV.values()), with_left_conjugate=selfc)
# reading A: kinds on L
def wt_A(i):
    l = LA[i]; return (tuple(l['w']), str(l['T3']), str(l['Y']))
LA_left_kinds = {"Q", "u^c", "e^c", "d^c", "L"}; LA_right_kinds = {"Qbar", "ubar(u)", "ebar", "dbar", "Lbar"}
AL = [i for i in range(240) if LA[i]['kind'] in LA_left_kinds]; AR = [i for i in range(240) if LA[i]['kind'] in LA_right_kinds]
ALc = collections.Counter(wt_A(i) for i in AL); ARc = collections.Counter(wt_A(i) for i in AR)
selfA = sum(v for w, v in ALc.items() if neg_wt(w) in ALc)
anti_okA = all(ARc[neg_wt(w)] == v for w, v in ALc.items())
say(f"  reading A (kinds Q,u^c,e^c,d^c,L on the left, conjugate kinds on the right; singlets nu^c/singlet and gauge roots left out): {len(AL)} left wires; with a left-handed conjugate weight: {selfA}; right = negation: {anti_okA}")
RES["mirror_A"] = dict(left=len(AL), right=len(AR), left_with_left_conjugate=selfA, right_is_negation=bool(anti_okA))
# the real 248: weights of all 240 roots closed under negation (D-G: the 248 is real)
say("  the 240 roots are closed under negation (E8 is real):", bool((NEGI[NEGI] == np.arange(240)).all()))

# =================== done ===================
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
open(os.path.join(HERE, "out.txt"), "w").write("\n".join(OUT) + "\n")
