"""Run 1777: the induced gauge coupling, 1/alpha = 0 at the lattice scale.

Exact Fractions for the content and the beta coefficients; mpmath (dps 30) for logs.
Measured values at M_Z and M_Pl are FROM MEMORY, to be checked.
"""
from fractions import Fraction as F
from itertools import product
import json
import mpmath as mp

mp.mp.dps = 30
OUT = {}

# ---------------------------------------------------------------- measured (from memory)
MZ = mp.mpf("91.1876")
AEM_INV = mp.mpf("127.95")
S2W = mp.mpf("0.23122")
AS = mp.mpf("0.1180")
MPL = mp.mpf("1.22089e19")          # non-reduced Planck mass, GeV (from memory)
LAM0 = MPL / mp.mpf("1.14")          # CRY-582/604: step >= 1.1435 l_P (bound)
A1 = mp.mpf(3) / 5 * AEM_INV * (1 - S2W)   # SU(5)-normalised hypercharge
A2 = AEM_INV * S2W
A3 = 1 / AS
MEAS = [A1, A2, A3]
LZ0 = mp.log(LAM0 / MZ)
OUT["measured_from_memory"] = {"alpha1_inv": str(A1), "alpha2_inv": str(A2), "alpha3_inv": str(A3),
                               "Lambda0_GeV": str(LAM0), "L_Z0": str(LZ0)}

# ---------------------------------------------------------------- A. E8 roots and content
def e8_roots():
    R = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (1, -1):
                for sj in (1, -1):
                    v = [F(0)] * 8
                    v[i] = F(si); v[j] = F(sj)
                    R.append(tuple(v))
    for bits in range(256):
        v = tuple(F(1, 2) if (bits >> k) & 1 == 0 else F(-1, 2) for k in range(8))
        if sum(1 for x in v if x < 0) % 2 == 0:
            R.append(v)
    return R

ROOTS = e8_roots()
assert len(ROOTS) == 240

def charges(w):
    Y = -F(1, 3) * (w[0] + w[1] + w[2]) + F(1, 2) * (w[3] + w[4])
    T3 = (w[3] - w[4]) / 2
    T3c = (w[0] - w[1]) / 2
    return Y, T3, T3c, T3 + Y

def classify(w):
    nz = [k for k in range(8) if w[k] != 0]
    if len(nz) == 8:
        return "spinor128"
    i, j = nz
    if i >= 5:
        return "su4_15"           # (1,15): SM singlets
    if j >= 5:
        return "ten_six"          # (10,6)
    # (45,1)
    if j <= 2:
        return "SM_carriers"      # colour roots (w_i - w_j only appear with opposite signs)
    if i == 3 and j == 4:
        return "SM_carriers" if w[3] == -w[4] else "slab5"
    # i <= 2 < j
    return "LQ" if w[i] == -w[j] else "slab5"

# colour roots: e_i - e_j only; e_i + e_j (i,j<=2) are slab5
def classify_fixed(w):
    c = classify(w)
    nz = [k for k in range(8) if w[k] != 0]
    if c == "SM_carriers" and nz[1] <= 2 and w[nz[0]] == w[nz[1]]:
        return "slab5"
    return c

SETS = {}
for r in ROOTS:
    SETS.setdefault(classify_fixed(r), []).append(r)

def T_all(rs):
    t1 = F(3, 5) * sum(charges(w)[0] ** 2 for w in rs)
    t2 = sum(charges(w)[1] ** 2 for w in rs)
    t3 = sum(charges(w)[2] ** 2 for w in rs)
    return (t1, t2, t3)

def Q2_all(rs):
    return sum(charges(w)[3] ** 2 for w in rs)

# split (10,6) into doublets and triplets
SETS["ten_six_doublets"] = [w for w in SETS["ten_six"] if any(w[k] != 0 for k in (3, 4))]
SETS["ten_six_triplets"] = [w for w in SETS["ten_six"] if any(w[k] != 0 for k in (0, 1, 2))]
# split the 128 by SU(4) weight (w6,w7,w8): four copies + mirrors
copies = {}
for w in SETS["spinor128"]:
    copies.setdefault(w[5:], []).append(w)
assert len(copies) == 8 and all(len(v) == 16 for v in copies.values())

census = {}
for k in ["SM_carriers", "LQ", "slab5", "ten_six", "ten_six_doublets", "ten_six_triplets", "su4_15", "spinor128"]:
    rs = SETS[k]
    census[k] = {"roots": len(rs), "T_all": [str(x) for x in T_all(rs)], "sumQ2": str(Q2_all(rs))}
for c, rs in copies.items():
    assert T_all(rs) == (F(2), F(2), F(2)), (c, T_all(rs))
tot = [sum(T_all(SETS[k])[i] for k in ["SM_carriers", "LQ", "slab5", "ten_six", "su4_15", "spinor128"]) for i in range(3)]
assert tot == [F(30)] * 3, tot
nroots = sum(len(SETS[k]) for k in ["SM_carriers", "LQ", "slab5", "ten_six", "su4_15", "spinor128"])
assert nroots == 240
# wires: 8 (2 colour, 1 weak, 1 Y in the carriers; 1 SO(10)/SU(5) U(1); 3 SU(4)) -> 248
census["total_states"] = nroots + 8
census["T_all_total"] = [str(x) for x in tot]
# hypercharges present in each set
for k in ["LQ", "slab5", "ten_six_doublets", "ten_six_triplets", "su4_15"]:
    census[k]["Y_values"] = sorted({str(charges(w)[0]) for w in SETS[k]})
OUT["A_census"] = census

T = {k: T_all(v) for k, v in SETS.items()}
TH = (F(3, 5), F(1), F(0))  # T_all of the 4 roots of one Higgs doublet pair H + Hbar

def vec(*a): return tuple(F(x) for x in a)
def add(*vs): return tuple(sum(v[i] for v in vs) for i in range(3))
def sc(c, v): return tuple(F(c) * x for x in v)

# spin coefficients on T_all of a real set R+Rbar
COEF = {"pair": {"V": F(-11, 3), "F": F(1, 3), "S": F(1, 6)},
        "double": {"V": F(-11, 3), "F": F(2, 3), "S": F(1, 3)}}

def bset(name_or_T, spin, count, loops):
    t = T[name_or_T] if isinstance(name_or_T, str) else name_or_T
    if spin == "V" and loops == "matter":
        return vec(0, 0, 0)
    return sc(COEF[count][spin], t)

# A table of coefficients per set and spin
coeffs = {}
for count in ("pair", "double"):
    for k in ["SM_carriers", "LQ", "slab5", "ten_six", "spinor128"]:
        for s in ("V", "F", "S"):
            b = bset(k, s, count, "gauge")
            q2 = Q2_all(SETS[k])
            bem = F(5, 3) * b[0] + b[1]
            coeffs[f"{count}|{k}|{s}"] = {"b": [str(x) for x in b], "b_EM": str(bem)}
OUT["A_coefficients"] = coeffs

# sanity: SM with pair rule
b_SMg = bset("SM_carriers", "V", "pair", "gauge")
b_3gen = sc(F(3, 4), bset("spinor128", "F", "pair", "gauge"))   # 3 of the 4 copies
b_H = sc(F(1, 6), TH)
assert add(b_SMg, b_3gen, b_H) == (F(41, 10), F(-19, 6), F(-7))

# ---------------------------------------------------------------- coordinator's EM check
LZpl = mp.log(MPL / MZ)
def per_efold(bem): return mp.mpf(bem.numerator) / bem.denominator / (2 * mp.pi)
sm_ferm_bem = F(5, 3) * b_3gen[0] + b_3gen[1]   # fermions only
sm_full_bem = F(5, 3) * (b_SMg[0] + b_3gen[0] + b_H[0]) + (b_SMg[1] + b_3gen[1] + b_H[1])
four_ferm_bem = sm_ferm_bem * F(4, 3)
ts_pair = bset("ten_six", "F", "pair", "gauge"); ts_double = bset("ten_six", "F", "double", "gauge")
OUT["coordinator_check"] = {
    "L_Planck_to_MZ": str(LZpl),
    "SM_fermions_only_bEM": str(sm_ferm_bem), "per_efold": str(per_efold(sm_ferm_bem)),
    "SM_fermions_only_alphaEMinv": str(per_efold(sm_ferm_bem) * LZpl),
    "SM_full_with_W_and_H_bEM": str(sm_full_bem), "SM_full_alphaEMinv": str(per_efold(sm_full_bem) * LZpl),
    "four_copies_fermions_only": str(per_efold(four_ferm_bem) * LZpl),
    "ten_six_F_pair_bEM": str(F(5, 3) * ts_pair[0] + ts_pair[1]),
    "ten_six_F_double_bEM": str(F(5, 3) * ts_double[0] + ts_double[1]),
    "sumQ2_ten_six_all_60_roots": str(Q2_all(SETS["ten_six"])),
    "sumQ2_3gen_Weyl": str(sum(Q2_all(v) for v in list(copies.values())[:0]) or "16 (3 x 16/3, see below)"),
}

# ---------------------------------------------------------------- B. induced at Lambda
def variant(count, loops, sLQ, s5, s106, walkers_carriers=False):
    bg = bset("SM_carriers", "V", count, loops)
    b3 = sc(F(3, 4), bset("spinor128", "F", count, loops))
    b4 = sc(F(1, 4), bset("spinor128", "F", count, loops))
    # SM Higgs: from the (10,6) if scalar, else put in (extra)
    bH = sc(COEF[count]["S"], TH) if True else None
    if s106 == "S":
        bX106 = add(bset("ten_six", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH)))
        higgs_put_in = False
    else:
        bX106 = bset("ten_six", s106, count, loops)
        higgs_put_in = True
    bX = add(bset("LQ", sLQ, count, loops), bset("slab5", s5, count, loops), bX106)
    if walkers_carriers:
        bX = add(bX, bset("SM_carriers", "F", count, loops))
    bSM = add(bg, b3, bH)
    return {"bSM": bSM, "b4": b4, "bX": bX, "higgs_put_in": higgs_put_in,
            "bX106": bX106, "bLQ5": add(bset("LQ", sLQ, count, loops), bset("slab5", s5, count, loops))}

def tofl(v): return [mp.mpf(x.numerator) / x.denominator for x in v]

def analyse(V, LZ=LZ0):
    bSM, b4, bX = tofl(V["bSM"]), tofl(V["b4"]), tofl(V["bX"])
    twopi = 2 * mp.pi
    res = {}
    corners = {}
    for L4 in (0, 1):
        for LX in (0, 1):
            corners[(L4, LX)] = [(bSM[i] * LZ + b4[i] * L4 * LZ + bX[i] * LX * LZ) / twopi for i in range(3)]
    res["alpha_inv_SM_only"] = [str(mp.nstr(x, 6)) for x in corners[(0, 0)]]
    res["alpha_inv_all_light"] = [str(mp.nstr(x, 6)) for x in corners[(1, 1)]]
    rng = [(min(c[i] for c in corners.values()), max(c[i] for c in corners.values())) for i in range(3)]
    res["reachable"] = [bool(rng[i][0] <= MEAS[i] <= rng[i][1]) for i in range(3)]
    btop = [bSM[i] + b4[i] + bX[i] for i in range(3)]
    res["b_top_all_light"] = [str(mp.nstr(x, 6)) for x in btop]
    res["inducible_sign"] = [bool(btop[i] > 0 or (bSM[i] + b4[i] > 0) or (bSM[i] + bX[i] > 0) or bSM[i] > 0) for i in range(3)]
    # (iii) Lambda fixed: L_X from each difference
    d = lambda i, j: twopi * (MEAS[i] - MEAS[j])
    out = {}
    for (i, j) in ((0, 1), (1, 2)):
        den = bX[i] - bX[j]
        if den == 0:
            out[f"LX_from_{i+1}{j+1}"] = None
        else:
            LX = (d(i, j) - (bSM[i] - bSM[j]) * LZ) / den
            out[f"LX_from_{i+1}{j+1}"] = LX
    res["Lambda_fixed"] = {}
    for key, LX in out.items():
        if LX is None:
            res["Lambda_fixed"][key] = "difference independent of M_X"
            continue
        # predicted third coupling and L4 from alpha_2
        L4 = (twopi * MEAS[1] - bSM[1] * LZ - bX[1] * LX) / b4[1] if b4[1] != 0 else mp.nan
        pred = [(bSM[k] * LZ + b4[k] * L4 + bX[k] * LX) / twopi for k in range(3)]
        res["Lambda_fixed"][key] = {
            "log10_MX": str(mp.nstr((mp.log(LAM0) - LX) / mp.log(10), 6)),
            "log10_M4": str(mp.nstr((mp.log(LAM0) - L4) / mp.log(10), 6)),
            "pred_alpha_inv": [str(mp.nstr(x, 6)) for x in pred],
            "in_box": bool(0 <= LX <= LZ and 0 <= L4 <= LZ),
        }
    # Lambda free: solve differences for (LZ, LX)
    M = mp.matrix([[bSM[0] - bSM[1], bX[0] - bX[1]], [bSM[1] - bSM[2], bX[1] - bX[2]]])
    rhs = mp.matrix([d(0, 1), d(1, 2)])
    try:
        sol = mp.lu_solve(M, rhs)
        LZf, LXf = sol[0], sol[1]
        L4f = (twopi * MEAS[1] - bSM[1] * LZf - bX[1] * LXf) / b4[1]
        lam = MZ * mp.e ** LZf
        res["Lambda_free"] = {
            "log10_Lambda": str(mp.nstr(mp.log10(lam), 6)),
            "log10_MX": str(mp.nstr(mp.log10(lam) - LXf / mp.log(10), 6)),
            "log10_M4": str(mp.nstr(mp.log10(lam) - L4f / mp.log(10), 6)),
            "sensible": bool(LZf > 0 and 0 <= LXf <= LZf and 0 <= L4f <= LZf
                             and mp.log10(lam) - L4f / mp.log(10) >= 3),
        }
        # positivity along the path: alpha^{-1} at intermediate thresholds
    except ZeroDivisionError:
        res["Lambda_free"] = "singular"
    return res

variants = []
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            variants.append((count, loops, sLQ, s5, s106, False))
        variants.append((count, loops, "F", "F", "F", True))   # every root pair a walker
B = {}
summary_rows = []
for v in variants:
    V = variant(*v)
    tag = f"{v[0]}|{v[1]}|LQ={v[2]}|slab5={v[3]}|(10,6)={v[4]}" + ("|carrier-roots walkers" if v[5] else "")
    r = analyse(V)
    r["b_SM_light"] = [str(x) for x in V["bSM"]]
    r["b_copy4"] = [str(x) for x in V["b4"]]
    r["b_rest_X"] = [str(x) for x in V["bX"]]
    r["higgs_put_in"] = V["higgs_put_in"]
    B[tag] = r
    summary_rows.append((tag, r["reachable"], r["b_top_all_light"], r["Lambda_free"]))
OUT["B_variants"] = B
OUT["B_count"] = len(variants)

# ---------------------------------------------------------------- B': doublet/triplet split, Lambda fixed
def split_feasible(count, loops, sLQ, s5, s106, N=2001):
    V = variant(count, loops, sLQ, s5, s106)
    bSM, b4 = tofl(V["bSM"]), tofl(V["b4"])
    bLQ5 = tofl(V["bLQ5"])
    if s106 == "S":
        bD = tofl(add(bset("ten_six_doublets", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH))))
        bT = tofl(bset("ten_six_triplets", "S", count, loops))
    else:
        bD = tofl(bset("ten_six_doublets", s106, count, loops))
        bT = tofl(bset("ten_six_triplets", s106, count, loops))
    LZ = LZ0
    twopi = 2 * mp.pi
    sols = []
    for n in range(N):
        LX = LZ * n / (N - 1)
        M = mp.matrix([[b4[i], bD[i], bT[i]] for i in range(3)])
        rhs = mp.matrix([twopi * MEAS[i] - bSM[i] * LZ - bLQ5[i] * LX for i in range(3)])
        try:
            s = mp.lu_solve(M, rhs)
        except ZeroDivisionError:
            return "singular"
        L4, LD, LT = s
        if all(0 <= x <= LZ for x in (L4, LD, LT)):
            sols.append([float(LX), float(L4), float(LD), float(LT)])
    if not sols:
        return {"feasible": False}
    lg = lambda L: float((mp.log(LAM0) - L) / mp.log(10))
    return {"feasible": True, "n_grid_points": len(sols),
            "log10_MX_range": [lg(sols[-1][0]), lg(sols[0][0])],
            "log10_M4_range": [min(lg(s[1]) for s in sols), max(lg(s[1]) for s in sols)],
            "log10_MD_range": [min(lg(s[2]) for s in sols), max(lg(s[2]) for s in sols)],
            "log10_MT_range": [min(lg(s[3]) for s in sols), max(lg(s[3]) for s in sols)]}

SPLIT = {}
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            SPLIT[f"{count}|{loops}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"] = split_feasible(count, loops, sLQ, s5, s106, N=401)
OUT["B_split_DT"] = SPLIT

# ---------------------------------------------------------------- C. induced unified coupling
C = {}
groups = {}
for count in ("pair", "double"):
    cf = COEF[count]
    for loops in ("gauge", "matter"):
        g = (lambda t: F(-11, 3) * t) if loops == "gauge" else (lambda t: F(0))
        # E8: all 248 gauge (no matter), or every root pair a walker + E8 link turns
        groups[f"E8 all gauge|{count}|{loops}"] = g(30)
        groups[f"E8 turns + root walkers|{count}|{loops}"] = g(30) + cf["F"] * 30
        for s in "FS":
            # SO(10): 45 gauge, (16,4) 4 chiral 16s (T_all 16), (10,6): T_all 6
            groups[f"SO(10)|(10,6)={s}|{count}|{loops}"] = g(8) + cf["F"] * 16 + cf[s] * 6
            # SU(4): 15 gauge, (16,4): T_all 16 (16 fours and mirrors: 32 x 1/2), (10,6): T_all 10
            groups[f"SU(4)|(10,6)={s}|{count}|{loops}"] = g(4) + cf["F"] * 16 + cf[s] * 10
            for s5 in "FS":
                groups[f"SU(5)|slab5={s5}|(10,6)={s}|{count}|{loops}"] = g(5) + cf["F"] * 16 + cf[s5] * 3 + cf[s] * 6
targets = {"C01_SM": (mp.mpf("41.50"), mp.mpf("14.832")), "C15_nH6": (mp.mpf("39.20"), mp.mpf("13.938")),
           "T28": (mp.mpf("38.61"), mp.mpf("13.706"))}
need = {}
for k, (ainv, lmu) in targets.items():
    L = mp.log(LAM0) - lmu * mp.log(10)
    need[k] = {"ln_Lambda_over_MU": str(mp.nstr(L, 6)), "b_needed": str(mp.nstr(2 * mp.pi * ainv / L, 6))}
for name, b in groups.items():
    row = {"b_G": str(b)}
    for k, (ainv, lmu) in targets.items():
        L = mp.log(LAM0) - lmu * mp.log(10)
        row[f"alphaU_inv_at_MU_{k}"] = str(mp.nstr(mp.mpf(b.numerator) / b.denominator * L / (2 * mp.pi), 6))
    C[name] = row
OUT["C_needed"] = need
OUT["C_groups"] = C
OUT["C_count"] = len(groups)

# ---------------------------------------------------------------- D. error estimates
D = {}
for c in ("1/(2pi)", "1/2", "2", "pi", "2pi"):
    cv = {"1/(2pi)": 1 / (2 * mp.pi), "1/2": mp.mpf(1) / 2, "2": mp.mpf(2), "pi": mp.pi, "2pi": 2 * mp.pi}[c]
    D[f"shift_per_unit_b_Lambda_x_{c}"] = str(mp.nstr(mp.log(cv) / (2 * mp.pi), 6))
D["Lambda_bound_note"] = "step >= 1.1435 l_P (CRY-604) means Lambda <= Lambda0; a larger step lowers Lambda"

# two-loop: SM-part gauge 2-loop with the all-light pair/F content, running measured values UP:
T_SU3 = {1: F(0), 3: F(1, 2), 8: F(3)}; C2_SU3 = {1: F(0), 3: F(4, 3), 8: F(3)}
T_SU2 = {1: F(0), 2: F(1, 2), 3: F(2)}; C2_SU2 = {1: F(0), 2: F(3, 4), 3: F(2)}
C2_G = (F(0), F(2), F(3))
def irrep_T(rep):
    d3, d2, y = rep
    return (F(3, 5) * d3 * d2 * y * y, d3 * T_SU2[d2], d2 * T_SU3[d3])
def irrep_C2(rep):
    d3, d2, y = rep
    return (F(3, 5) * y * y, C2_SU2[d2], C2_SU3[d3])
def betas(weyl, scal, gauge=True):
    b = [F(0), F(-22, 3), F(-11)] if gauge else [F(0)] * 3
    bij = [[F(0)] * 3 for _ in range(3)]
    if gauge:
        bij[1][1] = F(-136, 3); bij[2][2] = F(-102)
    for rep, m in weyl:
        t, c2 = irrep_T(rep), irrep_C2(rep)
        for i in range(3):
            b[i] += m * F(2, 3) * t[i]
            for j in range(3):
                bij[i][j] += m * t[i] * ((F(10, 3) * C2_G[i] if (i == j and gauge) else 0) + 2 * c2[j])
    for rep, m in scal:
        t, c2 = irrep_T(rep), irrep_C2(rep)
        for i in range(3):
            b[i] += m * F(1, 3) * t[i]
            for j in range(3):
                bij[i][j] += m * t[i] * ((F(2, 3) * C2_G[i] if (i == j and gauge) else 0) + 4 * c2[j])
    return b, bij
GEN = [((3, 2, F(1, 6)), 1), ((3, 1, F(-2, 3)), 1), ((3, 1, F(1, 3)), 1), ((1, 2, F(-1, 2)), 1), ((1, 1, F(1)), 1), ((1, 1, F(0)), 1)]
Hrep = (1, 2, F(1, 2))
b_sm, bij_sm = betas([(r, 3 * m) for r, m in GEN], [(Hrep, 1)])
assert b_sm == [F(41, 10), F(-19, 6), F(-7)]
assert bij_sm == [[F(199, 50), F(27, 10), F(44, 5)], [F(9, 10), F(35, 6), F(12)], [F(11, 10), F(9, 2), F(-26)]]
TENW = [((3, 2, F(1, 6)), 1), ((3, 1, F(-2, 3)), 1), ((1, 1, F(1)), 1)]
FIVEW = [((3, 1, F(-1, 3)), 1), ((1, 2, F(1, 2)), 1)]
allF_pair = ([(r, 4 * m) for r, m in GEN] + [((3, 2, F(-5, 6)), 1)] + TENW + [(r, 6 * m) for r, m in FIVEW])
b_allF, bij_allF = betas(allF_pair, [(Hrep, 1)])
# check against the T_all route
V = variant("pair", "gauge", "F", "F", "F")
assert tuple(b_allF) == add(V["bSM"], V["b4"], V["bX"]), (b_allF, add(V["bSM"], V["b4"], V["bX"]))
b_allFm, bij_allFm = betas(allF_pair, [(Hrep, 1)], gauge=False)
V = variant("pair", "matter", "F", "F", "F")
assert tuple(b_allFm) == add(V["bSM"], V["b4"], V["bX"])

def landau_up(b, bij, loops2, nsteps=4000):
    """Run alpha_i^{-1} up from M_Z; return ln(mu/M_Z) where each first hits 0 (or None)."""
    bm = tofl(b); bijm = [tofl(r) for r in bij]
    y = list(MEAS); t = mp.mpf(0); h = mp.mpf(60) / nsteps
    hit = [None] * 3
    def rhs(y):
        a = [1 / v if v > 0 else mp.mpf(0) for v in y]
        return [-(bm[i] + (sum(bijm[i][j] * a[j] for j in range(3)) / (4 * mp.pi) if loops2 else 0)) / (2 * mp.pi) for i in range(3)]
    for _ in range(nsteps):
        k1 = rhs(y); k2 = rhs([y[i] + h / 2 * k1[i] for i in range(3)])
        k3 = rhs([y[i] + h / 2 * k2[i] for i in range(3)]); k4 = rhs([y[i] + h * k3[i] for i in range(3)])
        yn = [y[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(3)]
        for i in range(3):
            if hit[i] is None and yn[i] <= 0 < y[i]:
                hit[i] = t + h * y[i] / (y[i] - yn[i])
        y = yn; t += h
    return [None if x is None else float(x / mp.log(10) + mp.log10(MZ)) for x in hit]
D["two_loop_landau_log10GeV_pair_allF_gauge"] = {"1loop": landau_up(b_allF, bij_allF, False),
                                                 "2loop": landau_up(b_allF, bij_allF, True)}
D["two_loop_landau_log10GeV_pair_allF_matter"] = {"1loop": landau_up(b_allFm, bij_allFm, False),
                                                  "2loop": landau_up(b_allFm, bij_allFm, True)}
D["log10_Lambda0"] = float(mp.log10(LAM0))
OUT["D_errors"] = D

json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)

# ---------------------------------------------------------------- print
print("measured (from memory):", [mp.nstr(x, 6) for x in MEAS], "L_Z0 =", mp.nstr(LZ0, 6), "log10 Lambda0 =", mp.nstr(mp.log10(LAM0), 5))
print("\nA. census")
for k, v in census.items():
    print(" ", k, v)
print("\ncoordinator check:")
for k, v in OUT["coordinator_check"].items():
    print(" ", k, v)
print("\nB. variants:", len(variants))
for tag, reach, btop, lf in summary_rows:
    print(f"  {tag:60s} reach={reach} btop={btop}")
    print(f"       SM-only {B[tag]['alpha_inv_SM_only']}  all-light {B[tag]['alpha_inv_all_light']}")
    print(f"       Lambda fixed: {B[tag]['Lambda_fixed']}")
    print(f"       Lambda free : {lf}")
print("\nB'. doublet/triplet split feasibility (Lambda fixed):")
for k, v in SPLIT.items():
    if isinstance(v, dict) and v.get("feasible"):
        print("  FEASIBLE", k, v)
print("  feasible count:", sum(1 for v in SPLIT.values() if isinstance(v, dict) and v.get("feasible")), "of", len(SPLIT))
print("\nC. needed:", need)
for k, v in C.items():
    print(" ", k, v)
print("\nD.", json.dumps(D, indent=1, default=str))

# ---------------------------------------------------------------- B''. best fit over the box (numpy grid)
# For each variant: minimise the largest miss max_i |alpha_i^{-1}(pred) - measured_i| over
# 0 <= L_k <= L_Z (Lambda fixed), (a) thresholds (M_4, M_X), (b) (M_4, M_X, M_D, M_T) with the
# (10,6) doublets at M_D and triplets at M_T. L_4 is scanned too (no solve), grid N per axis.
import numpy as np
def fl(v): return np.array([float(x) for x in v])
def best_fit(count, loops, sLQ, s5, s106, split, N):
    V = variant(count, loops, sLQ, s5, s106)
    LZ = float(LZ0); tp = 2 * np.pi
    meas = np.array([float(x) for x in MEAS])
    bSM, b4 = fl(V["bSM"]), fl(V["b4"])
    g = np.linspace(0, LZ, N)
    if not split:
        bX = fl(V["bX"])
        L4, LX = np.meshgrid(g, g, indexing="ij")
        pred = [(bSM[i] * LZ + b4[i] * L4 + bX[i] * LX) / tp for i in range(3)]
        miss = np.max([np.abs(pred[i] - meas[i]) for i in range(3)], axis=0)
        k = np.unravel_index(np.argmin(miss), miss.shape)
        Ls = {"L4": L4[k], "LX": LX[k]}
    else:
        bLQ5 = fl(V["bLQ5"])
        if s106 == "S":
            bD = fl(add(bset("ten_six_doublets", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH))))
            bT = fl(bset("ten_six_triplets", "S", count, loops))
        else:
            bD = fl(bset("ten_six_doublets", s106, count, loops)); bT = fl(bset("ten_six_triplets", s106, count, loops))
        L4, LX, LD, LT = np.meshgrid(g, g, g, g, indexing="ij")
        pred = [(bSM[i] * LZ + b4[i] * L4 + bLQ5[i] * LX + bD[i] * LD + bT[i] * LT) / tp for i in range(3)]
        miss = np.max([np.abs(pred[i] - meas[i]) for i in range(3)], axis=0)
        k = np.unravel_index(np.argmin(miss), miss.shape)
        Ls = {"L4": L4[k], "LX": LX[k], "LD": LD[k], "LT": LT[k]}
    lg = lambda L: round(float(np.log10(float(LAM0)) - L / np.log(10)), 3)
    return {"min_max_miss": round(float(miss[k]), 3),
            "pred": [round(float(p[k]), 3) for p in pred],
            "log10_masses": {kk: lg(v) for kk, v in Ls.items()}}
FIT = {}
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            tag = f"{count}|{loops}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"
            FIT[tag] = {"two_thresholds": best_fit(count, loops, sLQ, s5, s106, False, 401),
                        "four_thresholds": best_fit(count, loops, sLQ, s5, s106, True, 41)}
OUT["B_best_fit"] = FIT
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("\nB''. best fit (largest miss in alpha^{-1} over the three; Lambda fixed):")
for k, v in sorted(FIT.items(), key=lambda kv: kv[1]["four_thresholds"]["min_max_miss"]):
    print(f"  {k:52s} 2thr miss {v['two_thresholds']['min_max_miss']:8.3f} pred {v['two_thresholds']['pred']} {v['two_thresholds']['log10_masses']}")
    print(f"  {'':52s} 4thr miss {v['four_thresholds']['min_max_miss']:8.3f} pred {v['four_thresholds']['pred']} {v['four_thresholds']['log10_masses']}")

# ---------------------------------------------------------------- B'''. exact solution sets (4 thresholds)
# A L = r with L = (L4, LX, LD, LT) in [0, L_Z]^4. Rank 3: a line; intersect with the box.
def solution_set(count, loops, sLQ, s5, s106):
    V = variant(count, loops, sLQ, s5, s106)
    LZ = float(LZ0); tp = 2 * np.pi
    meas = np.array([float(x) for x in MEAS])
    bSM, b4, bLQ5 = fl(V["bSM"]), fl(V["b4"]), fl(V["bLQ5"])
    if s106 == "S":
        bD = fl(add(bset("ten_six_doublets", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH))))
    else:
        bD = fl(bset("ten_six_doublets", s106, count, loops))
    bT = fl(bset("ten_six_triplets", s106, count, loops))
    A = np.stack([b4, bLQ5, bD, bT], axis=1)
    r = tp * meas - bSM * LZ
    rank = np.linalg.matrix_rank(A, tol=1e-9)
    Lp, *_ = np.linalg.lstsq(A, r, rcond=None)
    resid = float(np.max(np.abs(A @ Lp - r)) / tp)
    out = {"rank": int(rank), "consistency_residual_alpha_inv": round(resid, 6)}
    if resid > 1e-6:
        out["solvable"] = False
        return out
    U, S, Vt = np.linalg.svd(A)
    null = Vt[rank:]
    if rank == 3:
        n = null[0]
        lo, hi = -np.inf, np.inf
        for k in range(4):
            if abs(n[k]) < 1e-12:
                if not (0 <= Lp[k] <= LZ): lo, hi = 1, 0
                continue
            a, b = (0 - Lp[k]) / n[k], (LZ - Lp[k]) / n[k]
            lo, hi = max(lo, min(a, b)), min(hi, max(a, b))
        if lo > hi:
            out["solvable"] = False
            out["note"] = "solution line misses the box"
            return out
        lg = lambda L: round(float(np.log10(float(LAM0)) - L / np.log(10)), 3)
        ends = [Lp + lo * n, Lp + hi * n]
        out["solvable"] = True
        out["log10_masses_at_ends"] = [{"M4": lg(e[0]), "MX": lg(e[1]), "MD": lg(e[2]), "MT": lg(e[3])} for e in ends]
        # with M4 >= 1 TeV and all charged masses >= 100 GeV
        ok = []
        for t in np.linspace(lo, hi, 2001):
            e = Lp + t * n
            m = [lg(x) for x in e]
            if m[0] >= 3 and min(m) >= 2:
                ok.append(m)
        out["points_with_M4_ge_1TeV_and_all_ge_100GeV"] = len(ok)
        if ok:
            out["range_ok"] = {"M4": [min(o[0] for o in ok), max(o[0] for o in ok)],
                               "MX": [min(o[1] for o in ok), max(o[1] for o in ok)],
                               "MD": [min(o[2] for o in ok), max(o[2] for o in ok)],
                               "MT": [min(o[3] for o in ok), max(o[3] for o in ok)]}
    else:
        out["solvable"] = "rank<3: family of dimension %d; scan" % (4 - rank)
    return out
SOL = {}
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            SOL[f"{count}|{loops}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"] = solution_set(count, loops, sLQ, s5, s106)
OUT["B_solution_sets"] = SOL
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("\nB'''. exact solution sets, 4 thresholds, Lambda fixed:")
for k, v in SOL.items():
    print(f"  {k:52s} {v}")

# ---------------------------------------------------------------- B''''. Lambda <= Lambda0 scanned, with positivity
# Lambda is only bounded (CRY-604: step >= 1.1435 l_P). For log10 Lambda on a grid from 4 to
# log10 Lambda0, find points on the 4-threshold solution line inside the box AND with
# alpha_i^{-1}(mu) > 0 at every mu between M_Z and Lambda (no pole in between).
def path_ok(bSM, cols, Ls, LZ, n=300):
    # alpha^{-1}(mu) * 2pi = bSM * l + sum_k b_k * max(0, L_k - (LZ - l)) where l = ln(Lambda/mu)
    l = np.linspace(1e-9, LZ, n)
    tot = np.outer(np.ones(3), bSM * 0)  # placeholder
    a = np.array([bSM[i] * l + sum(cols[k][i] * np.clip(l - (LZ - (LZ - Ls[k])) * 0 - (l - np.minimum(l, Ls[k])), 0, None) * 0 + cols[k][i] * np.minimum(l, Ls[k]) for k in range(len(cols))) for i in range(3)])
    return bool(np.all(a > 0))
# note: a piece of mass M_k (L_k = ln(Lambda/M_k)) is active for mu > M_k, i.e. l < L_k; its
# contribution at l is b_k * min(l, L_k). That is the expression used (the other terms are 0).
def scan_lambda(count, loops, sLQ, s5, s106, log10L):
    V = variant(count, loops, sLQ, s5, s106)
    LZ = float(log10L * np.log(10) - np.log(float(MZ))); tp = 2 * np.pi
    meas = np.array([float(x) for x in MEAS])
    bSM, b4, bLQ5 = fl(V["bSM"]), fl(V["b4"]), fl(V["bLQ5"])
    if s106 == "S":
        bD = fl(add(bset("ten_six_doublets", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH))))
    else:
        bD = fl(bset("ten_six_doublets", s106, count, loops))
    bT = fl(bset("ten_six_triplets", s106, count, loops))
    cols = [b4, bLQ5, bD, bT]
    A = np.stack(cols, axis=1)
    r = tp * meas - bSM * LZ
    Lp, *_ = np.linalg.lstsq(A, r, rcond=None)
    if np.max(np.abs(A @ Lp - r)) > 1e-6:
        return []
    rank = np.linalg.matrix_rank(A, tol=1e-9)
    U, S, Vt = np.linalg.svd(A)
    nulls = Vt[rank:]
    pts = []
    if len(nulls) == 1:
        ts = [(t,) for t in np.linspace(-3 * LZ, 3 * LZ, 3001)]
    else:
        g = np.linspace(-3 * LZ, 3 * LZ, 301); ts = [(a, b) for a in g for b in g]
    for t in ts:
        L = Lp + sum(t[k] * nulls[k] for k in range(len(nulls)))
        if np.all(L >= 0) and np.all(L <= LZ):
            if path_ok(bSM, cols, L, LZ):
                lg = lambda x: round(float(log10L - x / np.log(10)), 3)
                pts.append([lg(x) for x in L])
    return pts
SCAN = {}
grid = [round(x, 3) for x in np.linspace(4.0, float(mp.log10(LAM0)), 31)]
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            tag = f"{count}|{loops}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"
            hits = {}
            for lL in grid:
                p = scan_lambda(count, loops, sLQ, s5, s106, lL)
                if p:
                    arr = np.array(p)
                    hits[str(lL)] = {"n": len(p), "M4": [arr[:, 0].min(), arr[:, 0].max()], "MX": [arr[:, 1].min(), arr[:, 1].max()],
                                     "MD": [arr[:, 2].min(), arr[:, 2].max()], "MT": [arr[:, 3].min(), arr[:, 3].max()]}
            SCAN[tag] = hits
OUT["B_lambda_scan_with_positivity"] = SCAN
OUT["B_lambda_grid_log10"] = grid
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("\nB''''. Lambda scan (log10 Lambda from 4 to log10 Lambda0, 31 values), 4 thresholds, positivity on the whole path:")
nonempty = {k: v for k, v in SCAN.items() if v}
print("  variants with any solution:", len(nonempty), "of", len(SCAN))
for k, v in nonempty.items():
    print("  ", k)
    for lL, h in v.items():
        print("      log10 Lambda", lL, {kk: (round(float(x[0]), 2), round(float(x[1]), 2)) if isinstance(x, list) else x for kk, x in h.items()})
