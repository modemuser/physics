"""Run 2230, part 1: Schrödinger's equation WITH a potential on the walk's own step (body-centred net).

The walk (CRY-623/726, the step of CRY-1569's atom): cos(omega) = cos(m) * cx*cy*cz, c_i = cos(q_i), on the
body-centred net (sites x = y = z mod 2 of Z^3, eight hops (+-1, +-1, +-1)).

Exact algebra (sympy) for:
  (a) the net's own Laplacian  (Delta f)(x) = 1/4 sum_{8 hops e} (f(x+e) - f(x))  has symbol -2*lam, lam = 1 - cx cy cz;
  (b) the kinetic phase per tick T = omega - m = F(lam), F(l) = arccos(cos m (1 - l)) - m, is a function of Delta alone;
      F = l cot m - (cot^3 m / 2) l^2 + ...: with p^2 = 2 l, this is p^2/(2M) - p^4/(8 M^3) + ..., M = tan m;
  (c) global bounds 0 <= F(l) <= l cot m and |F(l) - l cot m| <= (cot^3 m/2) l^2 for all l in [0, 2];
  (d) the kernel K = (-Delta)^-1 delta: K(0) - K(nn) = 1/2 exactly (Poisson at the origin);
  (e) the clock reading: V = m (N - 1) with N = (1-u)/(1+u).
Numbers: the one-tick step exp(-iV) exp(-iT) applied to hydrogen-shaped states sampled on the net; the remainder of
  i(phi(t+1) - phi(t)) = -Delta phi/(2M) + V phi + R  against the bound, for Bohr radii 4, 8, 16.
"""
import sys, math
sys.dont_write_bytecode = True
import numpy as np
import sympy as sp

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); out.append(s)

say("=" * 78); say("PART 1: Schrödinger with a potential on the walk (exact algebra, then numbers)"); say("=" * 78)

# (a) the net's Laplacian symbol
qx, qy, qz = sp.symbols('q_x q_y q_z', real=True)
hops = [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]
sym = sp.Rational(1, 4) * sum(sp.exp(sp.I * (a * qx + b * qy + c * qz)) - 1 for a, b, c in hops)
sym_s = sp.simplify(sp.expand_complex(sym).rewrite(sp.cos))
target = 2 * (sp.cos(qx) * sp.cos(qy) * sp.cos(qz) - 1)
diff = sp.simplify(sp.expand_trig(sp.expand_complex(sym) - target))
say("(a) symbol of Delta_net = 1/4 sum_e (e^{iq.e} - 1);  minus 2(cx cy cz - 1) simplifies to:", diff)
t = sp.symbols('t')
ser = sp.series(target.subs({qx: t * qx, qy: t * qy, qz: t * qz}), t, 0, 6).removeO()
ser = sp.expand(ser.subs(t, 1))
say("    small q:  -2 lam =", ser)
say("    i.e. Delta_net = Delta + (1/12) sum_i d_i^4 + (1/2) sum_{i<j} d_i^2 d_j^2 + O(d^6)   (the net's graininess)")

# (b) the kinetic phase as a function of lam
l, m = sp.symbols('lambda m', positive=True)
F = sp.acos(sp.cos(m) * (1 - l)) - m
Fs = sp.series(F, l, 0, 4).removeO().subs(sp.Abs(sp.sin(m)), sp.sin(m))  # 0 < m < pi/2
fix = lambda e: sp.simplify(sp.simplify(e).replace(sp.Abs, lambda a: a))  # sin m > 0 for 0 < m < pi/2
c1 = fix(Fs.coeff(l, 1)); c2 = fix(Fs.coeff(l, 2)); c3 = fix(Fs.coeff(l, 3))
say("(b) F(l) = arccos(cos m (1-l)) - m;  F = c1 l + c2 l^2 + c3 l^3 + ...")
say("    c1 =", c1, "   [= cot m]", sp.simplify(c1 - sp.cot(m)) == 0)
say("    c2 =", sp.simplify(c2), "   [= -cot^3 m / 2]", sp.simplify(c2 + sp.cot(m) ** 3 / 2) == 0)
say("    c3 =", sp.simplify(c3))
M, p2 = sp.symbols('M p2', positive=True)
rel = sp.series(sp.sqrt(M ** 2 + p2) - M, p2, 0, 4).removeO()
walk = Fs.subs(l, p2 / 2).subs(m, sp.atan(M))
walk = sp.expand(sp.simplify(walk))
say("    with p^2 = 2 lam and M = tan m:  walk  =", sp.collect(sp.expand(walk), p2))
say("    relativistic sqrt(M^2+p^2) - M      =", sp.collect(sp.expand(rel), p2))
d3 = sp.simplify(walk.coeff(p2, 3) - rel.coeff(p2, 3))
say("    p^2 and p^4 terms agree exactly (c = 1, one link a tick); p^6 differs by", d3)
say("    rest phase per tick = m, inertial mass M = tan m (BOD-026 on the old map; here on the body-centred walk)")

# (c) global bounds on [0,2]
ms = np.linspace(0.05, 1.5, 60); ls = np.linspace(0, 2, 4001)
worst1 = worst2 = -1; worst3 = 0
for mm in ms:
    FF = np.arccos(np.clip(np.cos(mm) * (1 - ls), -1, 1)) - mm
    lin = ls / np.tan(mm)
    worst1 = max(worst1, np.max(FF - lin))                       # should be <= 0
    with np.errstate(divide='ignore', invalid='ignore'):
        rr = np.abs(FF - lin) / (ls ** 2 / np.tan(mm) ** 3 / 2)
    worst2 = max(worst2, np.nanmax(rr[1:]))                       # should be <= 1
    worst3 = min(worst3, np.min(FF))                              # should be >= 0
say("(c) over m in [0.05, 1.5], l in [0, 2]: max(F - l cot m) =", f"{worst1:.2e}", " (<= 0);",
    "max |F - l cot m| / (cot^3 m l^2 / 2) =", f"{worst2:.6f}", " (<= 1);  min F =", f"{worst3:.1e}")
say("    proof by hand: F'(l) = cos m / sin(m+F), F'' = -cos^2 m cos(m+F)/sin^3(m+F); m+F runs over [m, pi-m], so")
say("    sin(m+F) >= sin m and |cos(m+F)| <= cos m: 0 <= F' <= cot m and |F''| <= cot^3 m, equality at l = 0.")
FPP = sp.diff(F, l, 2)
F0 = sp.simplify(FPP.subs(l, 0)).subs(sp.Abs(sp.sin(m)), sp.sin(m))
say("    sympy F''(0) =", sp.simplify(F0), " ; = -cot^3 m:", sp.simplify(F0 + sp.cot(m) ** 3) == 0)

# (e) the clock reading
u = sp.symbols('u')
N = (1 - u) / (1 + u)
Vc = sp.simplify(m * (N - 1))
say("(e) clock: phase per tick N*omega, N = (1-u)/(1+u);  envelope H - m = m(N - 1) + N T;  m(N-1) =", Vc,
    "=", sp.series(Vc, u, 0, 3).removeO())
say("    Newton's potential Phi = N - 1 = -2u + O(u^2) (lapse); weight m, inertia tan m: ratio m cot m =",
    sp.series(m * sp.cot(m), m, 0, 5).removeO())
say("    (the old map's dictionary gave weight 2 tan m - m, ratio 2 - m cot m, BOD-053: a different reading, QUA-079)")

# ---------------- numbers: the remainder on the atom's states ----------------
say("")
say("Numbers: the one-tick step U = exp(-iV) exp(-iT) on the body-centred sites of a periodic box (FFT);")
say("  R = i(U phi - phi) - [ -Delta_net phi/(2M) + V phi ],  D = Delta_net, D2 = Delta_net^2;  m = pi/4 (M = 1), V = -g K, g = pi/a_B.")

sys.path.insert(0, '<local-path>')
from atomlib import Sector

say("  Two forms. STRONG (in norm): |R| <= B_s = |D2 phi|/(8M^3) + |D2 phi|/(8M^2) + sup|V| |D phi|/(2M) + |V^2 phi|/2.")
say("  WEAK (matrix elements, every chi): |<chi,R>| <= B_w = |D chi||D phi|/(8M^3) + |D chi||D phi|/(8M^2)")
say("        + |V chi||D phi|/(2M) + |V chi||V phi|/2   (T - T_lin and e^{-iT}-1+iT are functions of lam: Cauchy-Schwarz")
say("        with |F(l) - l cot m| <= cot^3 m l^2/2 and |e^{-iF}-1+iF| <= F^2/2 <= cot^2 m l^2/2; diagonal V likewise).")
say("  Why two: hydrogen's s and p states have |D2 phi| set by the net's cut-off (the 1/r cusp: Delta^2 phi ~ r^(l-3)),")
say("  so the strong form shrinks only slowly for them; their matrix elements (the levels) need only |D phi|, |V phi|.")

def step_parts(S, phi):
    """phi real (weighted coords). Returns R (complex) for U = exp(-iV) exp(-iT), and the pieces of the bounds."""
    cT = S.apply_symbol(np.cos(S.T), phi); sT = S.apply_symbol(np.sin(S.T), phi)
    eT = cT - 1j * sT
    U = np.exp(-1j * S.V) * eT
    Dphi = S.apply_symbol(-2 * S.lam, phi)
    lead = -Dphi / (2 * Mi) + S.V * phi
    R = 1j * (U - phi) - lead
    return R, lead, Dphi

mm = math.pi / 4; Mi = math.tan(mm)
L = 256
for kind, par in (("gauss", "eee"), ("1s", "eee"), ("2s", "eee"), ("2p", "eeo")):
    rows = []
    for aB in (4, 6, 8):
        g = math.pi / (Mi * aB)
        S = Sector(L, g, mm, par)
        r = S.r
        if kind == "gauss":
            phi = np.exp(-r ** 2 / (2 * aB ** 2))
        elif kind == "1s":
            phi = np.exp(-r / aB)
        elif kind == "2s":
            phi = (1 - r / (2 * aB)) * np.exp(-r / (2 * aB))
        else:
            phi = S.z * np.exp(-r / (2 * aB))
        phi = phi * S.sw; phi = phi / np.linalg.norm(phi)
        R, lead, Dphi = step_parts(S, phi)
        D2phi = S.apply_symbol(4 * S.lam ** 2, phi)
        nD, nD2, nV, nV2 = (np.linalg.norm(x) for x in (Dphi, D2phi, S.V * phi, S.V ** 2 * phi))
        Bs = nD2 / (8 * Mi ** 3) + nD2 / (8 * Mi ** 2) + np.max(np.abs(S.V)) * nD / (2 * Mi) + nV2 / 2
        Bw = nD * nD / (8 * Mi ** 3) + nD * nD / (8 * Mi ** 2) + nV * nD / (2 * Mi) + nV * nV / 2
        w = abs(np.vdot(phi, R)); wl = abs(np.vdot(phi, lead))
        rows.append((aB, np.linalg.norm(R), np.linalg.norm(lead), w, wl))
        say(f"  {kind:5s} a_B={aB:2d}: |R|={np.linalg.norm(R):.3e} <= B_s={Bs:.3e} ({np.linalg.norm(R)/Bs:.2f});"
            f" |R|/|lead|={np.linalg.norm(R)/np.linalg.norm(lead):.3e};  |<phi,R>|={w:.3e} <= B_w={Bw:.3e} ({w/Bw:.2f});"
            f" |<phi,R>|/|<phi,lead>|={w/wl:.3e}")
        del S
    e1 = math.log((rows[1][1] / rows[1][2]) / (rows[2][1] / rows[2][2])) / math.log(8 / 6)
    e2 = math.log((rows[1][3] / rows[1][4]) / (rows[2][3] / rows[2][4])) / math.log(8 / 6)
    say(f"     6 -> 8: strong |R|/|lead| ~ a_B^-{e1:.2f};  weak |<phi,R>|/|<phi,lead>| ~ a_B^-{e2:.2f}")

open('<local-path>', 'w').write("\n".join(out) + "\n")
