import json, sys
from mpmath import mp, mpf, cos, sin, acos, sqrt, findroot, log, pi, matrix
mp.dps = 50

def pm(a, b, c, nu):
    return [a + b + c - nu, a - b - c - nu, -a + b - c - nu, -a - b + c - nu]

def Fv(a, b, c, nu):
    return sum(cos(p) for p in pm(a, b, c, nu)) / 4

def omega(a, b, c, nu):
    return acos(Fv(a, b, c, nu))

SG = [(1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]  # d p_i / d(a,b,c) component signs: a:(+,+,-,-) b:(+,-,+,-) c:(+,-,-,+)

def grad(a, b, c, nu):
    w = omega(a, b, c, nu)
    sp = [sin(p) for p in pm(a, b, c, nu)]
    return [sum(s * x for s, x in zip(sg, sp)) / (4 * sin(w)) for sg in SG], w

def solve(nu, beta, n):
    """momentum (a,b,c) whose exact group velocity is beta*n (beta in units of light's speed)."""
    nu = mpf(nu); beta = mpf(beta)
    nn = sqrt(sum(x * x for x in n)); n = [mpf(x) / nn for x in n]
    g = 1 / sqrt(1 - beta ** 2)
    x0 = [nu * beta * g * x for x in n]
    f = lambda a, b, c: [grad(a, b, c, nu)[0][i] - beta * n[i] for i in range(3)]
    sol = findroot(f, tuple(x0), tol=mpf(10) ** -45, maxsteps=100)
    a, b, c = sol[0], sol[1], sol[2]
    w = omega(a, b, c, nu)
    p2 = a * a + b * b + c * c
    mA = sqrt(w * w - p2)
    mB = w * sqrt(1 - beta ** 2)
    return dict(p=(a, b, c), w=w, mA=mA, mB=mB, SA=mA / nu - 1, SB=mB / nu - 1)

def closed(nu, beta, n):
    nu = mpf(nu); beta = mpf(beta)
    nn = sqrt(sum(x * x for x in n)); n = [mpf(x) / nn for x in n]
    g2 = 1 / (1 - beta ** 2); g = sqrt(g2)
    nnn = n[0] * n[1] * n[2]
    q = n[0] ** 2 * n[1] ** 2 + n[1] ** 2 * n[2] ** 2 + n[2] ** 2 * n[0] ** 2
    return nu ** 2 * (-beta ** 2 * g2 / 6 + beta ** 3 * g ** 3 * nnn - beta ** 4 * g2 ** 2 * q / 6)

# tilt direction from run 1763 shares
bsh = [mpf(s) for s in ("0.3425", "0.1707", "0.2715", "0.2153")]
bsh = [x / sum(bsh) for x in bsh]
dl = [x - mpf(1) / 4 for x in bsh]
S = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
tv = [sum(dl[i] * S[i][k] for i in range(4)) / 2 for k in range(3)]
tn = sqrt(sum(x * x for x in tv)); tdir = [x / tn for x in tv]
tilt_mag = sqrt(sum(d * d for d in dl) / (mpf(3) / 4))
DIRS = {
    "axis (1,0,0)": (1, 0, 0),
    "face (1,1,0)": (1, 1, 0),
    "body (1,1,1)": (1, 1, 1),
    "body mirror (-1,1,1)": (-1, 1, 1),
    "tilt": tuple(tdir),
    "tilt mirror": (-tdir[0], tdir[1], tdir[2]),
}
BETAS = [0.001, 0.01, 0.05, 0.148, 0.3]
NUS = [0.01, 0.05, 0.2]
out = {"tilt": {"dir": [float(x) for x in tdir], "magnitude": float(tilt_mag), "nnn": float(tdir[0] * tdir[1] * tdir[2]),
                "q": float(tdir[0] ** 2 * tdir[1] ** 2 + tdir[1] ** 2 * tdir[2] ** 2 + tdir[2] ** 2 * tdir[0] ** 2)}}
print("tilt dir", out["tilt"])

# ---------- (1)
tab = {}
print("\n(1) S_A = m_obs/nu - 1  (m_obs = sqrt(omega^2-|p|^2)), exact; closed = nu^2[-b^2 g^2/6 + b^3 g^3 nnn - b^4 g^4 q/6]")
for nu in NUS:
    for beta in BETAS:
        for name, n in DIRS.items():
            r = solve(nu, beta, n)
            c = closed(nu, beta, n)
            tab[(nu, beta, name)] = r
            print(f"nu={nu:5} beta={beta:6} {name:22} SA={float(r['SA']): .6e} SB={float(r['SB']): .6e} closed={float(c): .6e} ratio={float(r['SA']/c) if c!=0 else float('nan'): .5f}")
out["part1"] = [dict(nu=nu, beta=beta, dir=name, SA=float(r["SA"]), SB=float(r["SB"]), closed=float(closed(nu, beta, DIRS[name])))
                for (nu, beta, name), r in tab.items()]

# (ii) anisotropy and hand
print("\n(ii) anisotropy over the six directions and hand (S(body)-S(body mirror))/2, tilt hand")
out["part1_aniso"] = []
for nu in NUS:
    for beta in BETAS:
        Ss = {name: tab[(nu, beta, name)]["SA"] for name in DIRS}
        aniso = max(Ss.values()) - min(Ss.values())
        hb = (Ss["body (1,1,1)"] - Ss["body mirror (-1,1,1)"]) / 2
        ht = (Ss["tilt"] - Ss["tilt mirror"]) / 2
        # axis vs face (hand-free, quartic)
        af = Ss["face (1,1,0)"] - Ss["axis (1,0,0)"]
        g = 1 / sqrt(1 - mpf(beta) ** 2)
        print(f"nu={nu:5} beta={beta:6} aniso={float(aniso):.4e} hand_body={float(hb):.4e} (closed {float(mpf(nu)**2*mpf(beta)**3*g**3/(3*sqrt(3))):.4e}) hand_tilt={float(ht):.4e} face-axis={float(af):.4e} (closed {float(-mpf(nu)**2*mpf(beta)**4*g**4/24):.4e}) iso(axis)={float(Ss['axis (1,0,0)']):.4e}")
        out["part1_aniso"].append(dict(nu=nu, beta=beta, aniso=float(aniso), hand_body=float(hb), hand_tilt=float(ht), face_minus_axis=float(af), iso_axis=float(Ss["axis (1,0,0)"])))

# (iii) exponents by log-log slope
print("\n(iii) fitted exponents")
def slope(xs, ys):
    import numpy as np
    return float(np.polyfit([float(log(mpf(x))) for x in xs], [float(log(abs(y))) for y in ys], 1)[0])
exps = {}
for nu in NUS:
    bs = [0.001, 0.01, 0.05]
    exps[f"iso_beta nu={nu}"] = slope(bs, [tab[(nu, b, "axis (1,0,0)")]["SA"] for b in bs])
    exps[f"hand_beta nu={nu}"] = slope(bs, [(tab[(nu, b, "body (1,1,1)")]["SA"] - tab[(nu, b, "body mirror (-1,1,1)")]["SA"]) / 2 for b in bs])
    bs2 = [0.05, 0.148]
    exps[f"quartic_beta nu={nu}"] = slope(bs2, [tab[(nu, b, "face (1,1,0)")]["SA"] - tab[(nu, b, "axis (1,0,0)")]["SA"] for b in bs2])
for beta in BETAS:
    exps[f"iso_nu beta={beta}"] = slope(NUS, [tab[(nu, beta, "axis (1,0,0)")]["SA"] for nu in NUS])
    exps[f"hand_nu beta={beta}"] = slope(NUS, [(tab[(nu, beta, "body (1,1,1)")]["SA"] - tab[(nu, beta, "body mirror (-1,1,1)")]["SA"]) / 2 for nu in NUS])
for k, v in exps.items(): print(k, f"{v:.4f}")
out["exponents"] = exps

# ---------- (2) families
def sigma(d, j):
    return 1 + sqrt(2) * cos(d + 2 * pi * j / 3)
d0 = mpf(2) / 9
sg = {j: sigma(d0, j) for j in range(3)}
print("\nsigma_j (delta=2/9):", {j: float(v) for j, v in sg.items()})
print("ratio mu/e sigma, sigma^2:", float(sg[2] / sg[1]), float((sg[2] / sg[1]) ** 2), " tau/e:", float(sg[0] / sg[1]), float((sg[0] / sg[1]) ** 2))
def ratios(d):
    s = [sigma(d, j) ** 2 for j in range(3)]
    return s[2] / s[1], s[0] / s[1]
r0 = ratios(d0)
print("masses ~ sigma^2: mu/e, tau/e =", float(r0[0]), float(r0[1]))
dlnr = [ (log(ratios(d0 + mpf(10) ** -20)[i]) - log(ratios(d0 - mpf(10) ** -20)[i])) / (2 * mpf(10) ** -20) for i in range(2)]
print("d ln r / d delta:", [float(x) for x in dlnr])
def delta_from(rt, i, guess=d0):
    return findroot(lambda d: ratios(d)[i] - rt, guess, tol=mpf(10) ** -40)
fam = []
FAMBETAS = [0.00123, 0.01, 0.05, 0.148, 0.3]
FAMDIRS = list(DIRS)
for nutau in (0.2, 0.05, 0.01):
    nus = {j: mpf(nutau) * sg[j] ** 2 / sg[0] ** 2 for j in range(3)}
    for beta in FAMBETAS:
        for name in FAMDIRS:
            mo = {j: solve(nus[j], beta, DIRS[name])["mA"] for j in range(3)}
            rmu = mo[2] / mo[1]; rtau = mo[0] / mo[1]
            dr = [float(log(rmu / r0[0])), float(log(rtau / r0[1]))]
            dd = [float(delta_from(rmu, 0) - d0), float(delta_from(rtau, 1) - d0)]
            fam.append(dict(nu_tau=nutau, nu_e=float(nus[1]), nu_mu=float(nus[2]), beta=beta, dir=name, dln_mue=dr[0], dln_taue=dr[1], ddelta_from_mue=dd[0], ddelta_from_taue=dd[1]))
            if name in ("axis (1,0,0)", "body (1,1,1)", "body mirror (-1,1,1)", "tilt"):
                print(f"nu_tau={nutau} beta={beta:7} {name:22} dln(mu/e)={dr[0]: .4e} dln(tau/e)={dr[1]: .4e} ddelta(mu/e)={dd[0]: .4e} ddelta(tau/e)={dd[1]: .4e}")
out["families"] = fam
# beta exponent of family ratio shift
import numpy as np
for nutau in (0.2, 0.05):
    xs = [f for f in fam if f["nu_tau"] == nutau and f["dir"] == "axis (1,0,0)" and f["beta"] in (0.00123, 0.01, 0.05)]
    print("slope in beta of dln(mu/e), axis, nu_tau", nutau, float(np.polyfit(np.log([f['beta'] for f in xs]), np.log([abs(f['dln_mue']) for f in xs]), 1)[0]))
    xs = [f for f in fam if f["nu_tau"] == nutau and f["dir"] in ("body (1,1,1)", "body mirror (-1,1,1)") and f["beta"] in (0.05, 0.148)]
# hand part of the family ratio
print("hand part of dln(mu/e), (body - mirror)/2:")
for nutau in (0.2, 0.05, 0.01):
    for beta in FAMBETAS:
        a = [f for f in fam if f["nu_tau"] == nutau and f["beta"] == beta and f["dir"] == "body (1,1,1)"][0]
        b = [f for f in fam if f["nu_tau"] == nutau and f["beta"] == beta and f["dir"] == "body mirror (-1,1,1)"][0]
        print(f"  nu_tau={nutau} beta={beta}: hand {(a['dln_mue']-b['dln_mue'])/2: .4e}, sum/2 {(a['dln_mue']+b['dln_mue'])/2: .4e}")

# yearly swing guide
print("\nyearly swing guide (axis direction, exact): beta = 0.00123 +- 0.0001")
sw = []
for nutau in (0.2, 0.05, 0.01):
    nus = {j: mpf(nutau) * sg[j] ** 2 / sg[0] ** 2 for j in range(3)}
    vals = {}
    for beta in (0.00113, 0.00123, 0.00133):
        mo = {j: solve(nus[j], beta, (1, 0, 0))["mA"] for j in range(3)}
        vals[beta] = log(mo[2] / mo[1])
    swing = float((vals[0.00133] - vals[0.00113]) / 2)
    amp_formula = float(-(mpf(2) * mpf("0.00123") * mpf("0.0001")) / 6 * (nus[2] ** 2 - nus[1] ** 2))
    print(f"nu_tau={nutau}: half-range of ln(m_mu/m_e) over beta 0.00113..0.00133 = {swing:.4e}; formula -(2 b db/6)(nu_mu^2-nu_e^2) = {amp_formula:.4e}")
    sw.append(dict(nu_tau=nutau, swing=swing, formula=amp_formula))
out["swing"] = sw
# what nu_mu would give 1.5e-6 swing, using the annual harmonic of beta^2/2 = 1.2032e-7 (beta^2 harmonic 2.4064e-7)
nu_mu_needed = float(sqrt(mpf("1.5e-6") * 6 / mpf("2.4064e-7")))
print("nu_mu needed for a 1.5e-6 swing with the Sun's annual harmonic of beta^2 (2.41e-7):", nu_mu_needed, "(nu must stay below pi)")
out["nu_mu_needed_for_1p5e-6"] = nu_mu_needed
# real scale guide
hbar = mpf("1.054571817e-34"); mec2 = mpf("8.1871057769e-14"); mmuc2 = mec2 * 206.7683
for tick in ("1e-30", "5.39e-44"):
    t = mpf(tick)
    ne = mec2 * t / hbar; nm = mmuc2 * t / hbar
    amp = mpf("2.4064e-7") / 6 * (nm ** 2 - ne ** 2)
    print(f"tick {tick} s: nu_e={float(ne):.3e}, nu_mu={float(nm):.3e}; yearly swing amplitude (guide) {float(amp):.3e}; mass anisotropy at beta=0.148 for electron {float(0.385*ne**2*mpf('0.148')**3):.3e}")
    out[f"real_tick_{tick}"] = dict(nu_e=float(ne), nu_mu=float(nm), swing=float(amp), aniso_e=float(0.385 * ne ** 2 * mpf("0.148") ** 3))

# ---------- (3a) anisotropy scan over the sphere at beta=0.148, nu=0.05
import random
random.seed(1)
nu = 0.05; beta = 0.148
vals = []
sph = list(DIRS.values())
for _ in range(60):
    v = [random.gauss(0, 1) for _ in range(3)]; sph.append(tuple(v))
# add extremal body diagonals of both hands
for n in sph:
    vals.append(solve(nu, beta, n)["SA"])
an = max(vals) - min(vals)
print(f"\n(3a) nu={nu} beta={beta}: S over 66 directions, max-min = {float(an):.4e}; / nu^2 = {float(an/mpf(nu)**2):.4e}; predicted 2 beta^3 g^3 *(1/(3 sqrt3)) = {float(2*mpf(beta)**3/(1-mpf(beta)**2)**1.5/(3*sqrt(3))):.4e}")
out["aniso_sphere"] = dict(nu=nu, beta=beta, maxmin=float(an), per_nu2=float(an / mpf(nu) ** 2))
# light: group speed for nu=0 along axis/face/body, p small
print("\nlight (nu=0): |v|/c at lattice momentum |p| along axis, face, body (exact), compare 1 - q p^2/2")
lg = []
for pp in (0.01, 0.1):
    for name, n in (("axis", (1, 0, 0)), ("face", (1, 1, 0)), ("body", (1, 1, 1))):
        nn = sqrt(sum(x * x for x in n)); pv = [mpf(pp) * x / nn for x in n]
        gr, w = grad(pv[0], pv[1], pv[2], mpf(0)) if False else (None, None)
        # nu=0: sin(w) fine; group velocity vector magnitude in units of c
        g, w = grad(pv[0], pv[1], pv[2], mpf(0))
        speed = sqrt(sum(x * x for x in g))
        q = {"axis": 0, "face": mpf(1) / 4, "body": mpf(1) / 3}[name]
        print(f"  p={pp} {name}: |v|/c = {float(speed):.12f}, 1 - q p^2/2 = {float(1 - q*mpf(pp)**2/2):.12f}, 1-|v|/c = {float(1-speed):.4e}")
        lg.append(dict(p=pp, dir=name, v=float(speed)))
out["light"] = lg
json.dump(out, open("<local-path>", "w"), indent=1)
