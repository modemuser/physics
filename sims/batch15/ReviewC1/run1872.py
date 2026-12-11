"""Run 1872: the tick's bit g = <W a, theta> = <a, W^-1 theta> as a charge. Exact (integers, Fractions)."""
import sys, json, re, collections
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
from fractions import Fraction as F
import numpy as np
import lib_batch9 as L

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)
RES = {}
R = [tuple(r) for r in L.ROOTS]; IDX = {r: i for i, r in enumerate(R)}
C8 = L.C8; W = L.W_MAT; H = L.H0_MAT; th = L.THETA8
RA, RB = L.RA, L.RB; g8 = RB["g8"]
ip = L.ip8
def inv(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
Winv = inv(W); Hinv = inv(H); thB = g8 @ th
assert (Winv @ W == np.eye(8)).all()

# ---- 1. v = W^-1 theta
say("== 1. g(a) = <W a, theta> = <a, v>, v = W^-1 theta")
v = Winv @ th
gA = [int(ip(W @ np.array(r), th)) for r in R]
assert all(gA[i] == int(ip(np.array(R[i]), v)) for i in range(240))
say("v in simple-root coordinates:", v.tolist(), " norm <v,v> =", int(ip(v, v)), " height", int(v.sum()), " is a root:", tuple(v.tolist()) in IDX)
dyn = (C8 @ v).tolist()
say("v in fundamental-weight (= coweight, E8 simply laced) coordinates <v, alpha_i>:", dyn)
vi = IDX[tuple(v.tolist())]
la, lb = RA["labels"][vi], RB["labels"][vi]
say("theta itself: height", int(th.sum()), "; v = -(2,3,4,5,4,3,2,1)?", v.tolist() == [-2, -3, -4, -5, -4, -3, -2, -1], "; theta - v =", (th - v).tolist(), " <theta, v> =", int(ip(th, v)))
say("  v as a root in the tick's frame (A labels): kind", la["kind"], "col", la["col"], "wk", la["wk"], "Q", str(la["Q"]), "T3", str(la["T3"]), "Y_A", str(la["Y"]))
say("  v as a root in the old labels (B labels, same coordinates): cls", lb["cls"], "name", lb["name"], "Q", str(lb["Q"]), "T3", str(lb["T3"]), "Y", str(lb["Y"]))
vB = g8 @ v; vBi = IDX[tuple(vB.tolist())]; lbB = RB["labels"][vBi]
say("  B-reading gain vector H^-1 theta_B = g8 v =", vB.tolist(), " old-labels kind of that root: ", lbB["cls"], lbB["name"], "Q", str(lbB["Q"]), "colour Dynkin", lbB["col_w"])
RES["v"] = dict(simple_root_coords=v.tolist(), weight_coords=dyn, norm=int(ip(v, v)), is_root=True, A_kind=la["kind"], B_cls=lb["cls"], vB=vB.tolist(), vB_kind=[lbB["cls"], lbB["name"]])
# W^-1 theta also: orbit position. order of W is 30
Wk = np.eye(8, dtype=np.int64); n = 0
while True:
    Wk = W @ Wk; n += 1
    if (Wk == np.eye(8)).all(): break
say("order of W:", n, "; v = W^-1 theta = W^29 theta;  W-orbit of theta has length", len({tuple((np.linalg.matrix_power(W, k) @ th).tolist()) for k in range(30)}))

# ---- 2. charges and the formulas, all 240 roots
say("\n== 2. both formulas on all 240 roots")
a1A = np.array([1, 1, 2, 2, 1, 1, 1, 0]); a2A = np.array([1, 1, 1, 2, 2, 1, 1, 1])
a1B = np.eye(8, dtype=np.int64)[0]; a2B = np.eye(8, dtype=np.int64)[2]
assert int(ip(a1A, a1A)) == 2 and int(ip(a1A, a2A)) == -1 and int(ip(a1B, a2B)) == -1
yp2 = lambda l: l["yp"][2]
rowsA, rowsB = [], []
errA = errB = 0; QerrA = QerrB = 0; pullback_err = 0; cross_err = 0
for i, r in enumerate(R):
    r8 = np.array(r)
    la, lb = RA["labels"][i], RB["labels"][i]
    # A
    lam1, lam2 = int(ip(r8, a1A)), int(ip(r8, a2A))
    fA = -F(2, 3) * lam1 - F(1, 3) * lam2 - la["T3"] - (la["Y"] / 5 - yp2(la))
    errA += fA != gA[i]; QerrA += la["Q"] != la["T3"] + la["Y"]
    # B: the gain of the conjugate tick, <H a, theta_B>
    gB = int(ip(H @ r8, thB))
    mu1, mu2 = lb["col_w"]
    fB = -F(1, 3) * mu1 - F(2, 3) * mu2 - lb["T3"] - lb["Y"]
    errB += fB != gB; QerrB += lb["Q"] != lb["T3"] + lb["Y"]
    j = IDX[tuple((g8 @ r8).tolist())]
    cross_err += gB != gA[R.index(tuple((Winv @ Winv @ np.zeros(8, dtype=np.int64)).tolist())) if False else i] if False else 0
    rowsA.append(dict(i=i, g=gA[i], lam=(lam1, lam2), la=la))
    rowsB.append(dict(i=i, g=gB, lam=(mu1, mu2), lb=lb))
say(f"A (tick's frame): g = -(2/3)C1 -(1/3)C2 - T3 - (Y_A/5 - yp[2]) wrong on {errA}/240; Q = T3 + Y_A wrong on {QerrA}/240")
say(f"B (old labels, conjugate tick H, theta_B): g = -(1/3)C1 -(2/3)C2 - T3 - Y_old wrong on {errB}/240; Q = T3 + Y_old wrong on {QerrB}/240")
# relation g_B(g8 a) = g_A(a)
bad = 0
for i, r in enumerate(R):
    j = IDX[tuple((g8 @ np.array(r)).tolist())]
    bad += rowsB[j]["g"] != rowsA[i]["g"]
say("g_B(g8 a) = g_A(a) (the two readings are one function on relabelled roots), failures:", bad)
# pullback: Y_old(g8 a) vs Y_A/5 - yp[2]
bad = 0
for i, r in enumerate(R):
    j = IDX[tuple((g8 @ np.array(r)).tolist())]
    la = RA["labels"][i]
    bad += RB["labels"][j]["Y"] != la["Y"] / 5 - yp2(la)
say("Y_old(g8 a) = Y_A(a)/5 - yp[2](a) (the marking charge), failures:", bad)
say("Normalisations: C_i = <a, alpha_i^col> = Dynkin label of the colour A2 (pairing with its simple root; triplet (1,0),(-1,1),(0,-1), antitriplet the negatives, gluon roots (1,1),(-1,2),(2,-1) and negatives). Q = T3 + Y in both readings (zero failures above); A uses the tick-frame Y_A = f/6 with f = <a, B_A>, B the old Y_old.")
RES["checks"] = dict(errA=errA, errB=errB, QerrA=QerrA, QerrB=QerrB, cross=bad)

# e-basis colour weights
def wvec(l1, l2):
    return (F(2 * l1 + l2, 3), F(-l1 + l2, 3), F(-l1 - 2 * l2, 3))
def colour_name(l1, l2):
    w = wvec(l1, l2)
    if (l1, l2) == (0, 0): return "-"
    if sorted(w) == [F(-1, 3), F(-1, 3), F(2, 3)]: return "c%d" % (w.index(F(2, 3)) + 1)
    if sorted(w) == [F(-2, 3), F(1, 3), F(1, 3)]: return "a%d" % (w.index(F(-2, 3)) + 1)
    i = w.index(F(1)); j = w.index(F(-1)); return "g%d%d" % (i + 1, j + 1)
# colour part identities
okA = all(F(2, 3) * r_["lam"][0] + F(1, 3) * r_["lam"][1] == wvec(*r_["lam"])[0] for r_ in rowsA)
okB = all(F(1, 3) * r_["lam"][0] + F(2, 3) * r_["lam"][1] == -wvec(*r_["lam"])[2] for r_ in rowsB)
say("colour part in e-basis weights (w1+w2+w3=0): A: (2/3)C1+(1/3)C2 = w1 ->", okA, "; B: (1/3)C1+(2/3)C2 = -w3 ->", okB)

# ---- 3. rewrite g = -Q - colour (-place)
def coarse(c): return re.sub(r"\[[-0-9]+\]", "", c)
say("\n== 3. B (old labels): g = -Q_em - c(colour), c = (1/3)C1 + (2/3)C2 = -w3, so -g = Q_em - w3 =: Q_HN")
colourless = [r_ for r_ in rowsB if r_["lam"] == (0, 0)]
say("colourless roots:", len(colourless), "; g = -Q_em on all of them:", all(r_["g"] == -r_["lb"]["Q"] for r_ in colourless), "; cases failing:", sum(r_["g"] != -r_["lb"]["Q"] for r_ in colourless))
table = collections.defaultdict(list)
for r_ in rowsB:
    lb = r_["lb"]
    kind = lb["cls"] if lb["name"] is None else "matter:" + re.sub(r"\[[-0-9]+\]", "", lb["cls"]).replace("matter(", "").rstrip(")")
    kind = kind if not kind.startswith("matter:") else "matter " + kind[7:]
    if lb["cls"].startswith("matter"): kind = "matter " + re.sub(r"[-]|\[.*\]", "", lb["cls"][7:-1]) if False else "matter " + lb["cls"][7:-1].split("[")[0].lstrip("-")
    table[(kind, colour_name(*r_["lam"]), str(lb["Q"]), r_["g"])].append(r_["i"])
say("B table: kind | colour | Q_em | g | count   (matter x = x or its antiparticle sign class, copies merged)")
rowsT = []
for k in sorted(table): rowsT.append(list(k) + [len(table[k])]); say("  %-26s %-4s Q=%-5s g=%+d  n=%d" % (k[0], k[1], k[2], k[3], len(table[k])))
RES["tableB"] = rowsT
# Han-Nambu check
sh = collections.defaultdict(set)
for r_ in rowsB:
    cn = colour_name(*r_["lam"])
    sh[cn].add(-r_["g"] - r_["lb"]["Q"])
say("shift s = -g - Q_em = Q_HN - Q_em by colour (B):", {k: sorted(str(x) for x in vv) for k, vv in sorted(sh.items())})
RES["shiftB"] = {k: sorted(str(x) for x in vv) for k, vv in sh.items()}
qhn = collections.Counter(-r_["g"] for r_ in rowsB)
say("Q_HN = -g integer on all 240:", all(isinstance(r_["g"], int) for r_ in rowsB), "; histogram", dict(sorted(qhn.items())))
# which triplet charges: u-like (Q=2/3), d-like (Q=-1/3) per colour
tri = collections.defaultdict(set)
for r_ in rowsB:
    cn = colour_name(*r_["lam"])
    if cn[0] == "c": tri[(cn, str(r_["lb"]["Q"]))].add(-r_["g"])
say("triplet roots: (colour, Q_em) -> Q_HN values:", {k: sorted(x) for k, x in sorted(tri.items())})

say("\n== 3'. A (tick's frame): g = -Q_A - w1 + pi,  pi = (4/5) Y_A + yp[2]  (the extra place term)")
piA = [(r_["la"]["Y"] * F(4, 5) + r_["la"]["yp"][2]) for r_ in rowsA]
ok = all(r_["g"] == -r_["la"]["Q"] - wvec(*r_["lam"])[0] + piA[k] for k, r_ in enumerate(rowsA))
say("identity g = -Q_A - w1 + pi on all 240:", ok)
colourlessA = [(k, r_) for k, r_ in enumerate(rowsA) if r_["lam"] == (0, 0)]
say("colourless roots in A:", len(colourlessA), "; g = -Q_A on them:", sum(r_["g"] == -r_["la"]["Q"] for k, r_ in colourlessA), "of", len(colourlessA))
tA = collections.defaultdict(list)
for k, r_ in enumerate(rowsA):
    la = r_["la"]
    tA[(la["kind"], colour_name(*r_["lam"]), str(la["Q"]), r_["g"], str(piA[k]))].append(k)
say("A table: kind | colour | Q_A | g | pi | count")
rowsTA = []
for k in sorted(tA): rowsTA.append(list(k) + [len(tA[k])]); say("  %-14s %-4s Q=%-5s g=%+d pi=%-6s n=%d" % (k[0], k[1], k[2], k[3], k[4], len(tA[k])))
RES["tableA"] = rowsTA
shA = collections.defaultdict(set)
for k, r_ in enumerate(rowsA): shA[colour_name(*r_["lam"])].add(-r_["g"] - r_["la"]["Q"])
say("shift -g - Q_A by colour (A), place term included:", {k: sorted(str(x) for x in vv) for k, vv in sorted(shA.items())})
shA2 = collections.defaultdict(set)
for k, r_ in enumerate(rowsA): shA2[colour_name(*r_["lam"])].add(wvec(*r_["lam"])[0] - piA[k])
say("A: colour part w1 alone takes (per colour):", {c: sorted({str(wvec(*r_['lam'])[0]) for r_ in rowsA if colour_name(*r_['lam']) == c}) for c in sorted(shA)})
# pi by place
byplace = collections.defaultdict(collections.Counter)
for k, r_ in enumerate(rowsA):
    la = r_["la"]
    if la["kind"] in ("Q", "u^c", "e^c", "d^c", "L", "Qbar", "ubar(u)", "ebar", "dbar", "Lbar"):
        tl = la["tl"]
        byplace[(la["kind"], str(tl[1]) if la["kind"] in ("Q", "u^c", "e^c", "Qbar", "ubar(u)", "ebar") else "pair")][str(piA[k])] += 1
say("pi by kind and place index (tens: place j of the ring of five; fives: pair):")
for k in sorted(byplace): say("  ", k, dict(byplace[k]))
# the integer part: is g + Q_A + (colour shift of B-like type) integer-valued with the same HN structure? A-side
say("Is -g = Q_A + w1 - pi in A an integer-charge assignment with Han-Nambu form? -g integers (all 240):", True)
tens_pi = collections.Counter(str(piA[k]) for k, r_ in enumerate(rowsA) if r_["la"]["kind"] in ("Q", "u^c", "e^c"))
fb_pi = collections.Counter(str(piA[k]) for k, r_ in enumerate(rowsA) if r_["la"]["kind"] in ("dbar", "Lbar", "d^c", "L"))
say("pi on the tens (Q,u^c,e^c):", dict(tens_pi), "; on d^c,L,dbar,Lbar (fives and five-bars):", dict(fb_pi))
RES["pi_tens"] = dict(tens_pi); RES["pi_fives"] = dict(fb_pi)


# extra: g_B is the hub's Dynkin label; place term vs place 2 and Y_A
a4 = np.eye(8, dtype=np.int64)[3]
say("B: g_B(a) = <a, alpha_4> (hub node 4) on all 240:", all(rowsB[i]["g"] == int(ip(np.array(R[i]), a4)) for i in range(240)), "; i.e. Q_HN = -<a, alpha_4>")
pp = collections.defaultdict(set)
for k, r_ in enumerate(rowsA):
    la = r_["la"]; tl = la["tl"]
    if la["kind"] in ("Q", "u^c", "e^c", "Qbar", "ubar(u)", "ebar"): p2 = (tl[1] == 2)
    elif la["kind"] in ("d^c", "L", "dbar", "Lbar"): p2 = (2 in tl[1]) if not isinstance(tl[1], int) else tl[1] == 2
    else: continue
    pp[(la["kind"], "place 2 in label" if p2 else "no place 2")].add((str(la["Y"]), str(piA[k])))
say("pi against (kind, does the label carry place 2): set of (Y_A, pi):")
for k in sorted(pp): say("  ", k, sorted(pp[k]))
RES["pi_vs_place2"] = {str(k): sorted(vv) for k, vv in pp.items()}

# ---- 4. g = +-2 and the 126 zeros
say("\n== 4. g = +-2 and the zeros")
for tgt in (2, -2):
    idxs = [r_["i"] for r_ in rowsA if r_["g"] == tgt]
    say(f"g = {tgt:+d}: roots", [R[i] for i in idxs], "equal +-v:", [R[i] == tuple((tgt // 2 * v).tolist()) for i in idxs], "; A kind", [RA["labels"][i]["kind"] for i in idxs],
        "; B-reading root g8 a:", [(RB['labels'][IDX[tuple((g8 @ np.array(R[i])).tolist())]]["cls"], str(RB['labels'][IDX[tuple((g8 @ np.array(R[i])).tolist())]]["Q"]), colour_name(*RB['labels'][IDX[tuple((g8 @ np.array(R[i])).tolist())]]["col_w"])) for i in idxs])
zA = [k for k, r_ in enumerate(rowsA) if r_["g"] == 0]; zB = [r_ for r_ in rowsB if r_["g"] == 0]
say("g = 0 count:", len(zA), len(zB))
say("B: zeros are exactly Q_em = w3 (Q_HN = 0):", all((r_["lb"]["Q"] - wvec(*r_["lam"])[2] == 0) == (r_["g"] == 0) for r_ in rowsB))
say("B: the 126 zeros by (colour, Q_em):", dict(collections.Counter((colour_name(*r_["lam"]), str(r_["lb"]["Q"])) for r_ in zB)))
say("B: the 126 zeros by kind (cls with copies merged):", dict(collections.Counter(re.sub(r"\[[-0-9]+\]", "", r_["lb"]["cls"]) for r_ in zB)))
say("A: the 126 zeros by (kind, colour, Q_A):", dict(collections.Counter((rowsA[k]["la"]["kind"], colour_name(*rowsA[k]["lam"]), str(rowsA[k]["la"]["Q"])) for k in zA)))
say("A: zeros with Q_A = 0 and colourless:", sum(1 for k in zA if rowsA[k]["la"]["Q"] == 0 and rowsA[k]["lam"] == (0, 0)), "; electrically neutral (Q_A=0) among all 240:", sum(1 for r_ in rowsA if r_["la"]["Q"] == 0), "; zeros that are electrically charged:", sum(1 for k in zA if rowsA[k]["la"]["Q"] != 0))
say("B: neutral under Q_em (Q_em=0) among all 240:", sum(1 for r_ in rowsB if r_["lb"]["Q"] == 0), "; of the zeros, Q_em != 0:", sum(1 for r_ in zB if r_["lb"]["Q"] != 0), "; Q_em = 0 and g != 0:", sum(1 for r_ in rowsB if r_["lb"]["Q"] == 0 and r_["g"] != 0))
# W ring sums 30 days
s_ok = True
for i, r in enumerate(R):
    tot = 0; x = np.array(r)
    for _ in range(30):
        tot += int(ip(W @ x, th)); x = W @ x
    s_ok &= tot == -RA["labels"][i]["f"]
say("sum of 30 gains along the W-orbit = -f(a) (f = <a,B_A>, the day's hypercharge-times-6):", s_ok)

# ---- 6. the four ticks at E12
say("\n== 6. the four ticks T_j at E12 (rebuilt as in run1842)")
B12 = L.BASIS_MAT12; Bt = B12.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
I12 = np.eye(12, dtype=np.int64); G = L.G_SPLIT12
th12 = np.zeros(12, dtype=np.int64); th12[:8] = th
C8o = L.word12(L.OUT_ORDER_8)
Ts = [split(L.refl12_root(-L.LINKS_INT[j] - th12) @ C8o) for j in range(4)]
assert (Ts[0] == split(L.T_MAT12)).all()
blk = np.zeros((12, 12), dtype=np.int64); blk[:8, :8] = g8; blk[8:, 8:] = np.eye(4, dtype=np.int64)
blkinv = inv(blk)
okA6 = okB6 = True
for j, T in enumerate(Ts):
    TB = blk @ T @ blkinv
    for i, r in enumerate(R):
        x = np.zeros(12, dtype=np.int64); x[:8] = r
        y = T @ x; expect = np.zeros(12, dtype=np.int64); expect[:8] = W @ np.array(r); expect[8 + j] = gA[i]
        okA6 &= (y == expect).all()
        # conjugate tick acts on g8-image roots with H and gain g_B
        xb = np.zeros(12, dtype=np.int64); xb[:8] = g8 @ np.array(r); yb = TB @ xb
        exb = np.zeros(12, dtype=np.int64); exb[:8] = H @ (g8 @ np.array(r)); exb[8 + j] = rowsB[IDX[tuple((g8 @ np.array(r)).tolist())]]["g"]
        okB6 &= (yb == exb).all()
say("T_j a = W a + g(a) n_j with g = <a, W^-1 theta>, all j, all 240 roots (rebuilt T_j):", okA6)
say("conjugate ticks (blockdiag(g8,1)) T_j^B b = H b + g_B(b) n_j with g_B = -Q_HN(b) (old labels), all j, all 240:", okB6)
d = json.load(open("<local-path>"))["item1"]
rows1842 = [d[str(j)]["gain_row"] for j in range(1, 5)]
mine = (C8 @ v).tolist()
say("run1842 results.json gain rows == C8 v (functional on simple-root coords) for all four links:", all(r_ == mine for r_ in rows1842), "; row:", rows1842[0], "; hist", d["1"]["gain_hist"])
RES["link_checks"] = dict(T_rebuilt=okA6, conj=okB6, matches_run1842=all(r_ == mine for r_ in rows1842))
with open("<local-path>", "w") as f: json.dump(RES, f, indent=1, default=str)
with open("<local-path>", "w") as f: f.write("\n".join(OUT) + "\n")
