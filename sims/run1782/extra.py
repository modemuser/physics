"""Run 1782, further sub-classes.
(1) Rdc: real amounts shared with the electron on its Koide branch force the down amounts equal (exact.py), so the down table is a
    circulant; up real amounts free: unknowns a_u (3), delta_u, s_d, delta_d = 6 against 8.  Least squares, many starts.
(2) phiLc, phiQc: complex amounts that are a function of the frames a day, h = 1 + c1 F (+ c2 F^2), c complex, (A, delta) free:
    6 and 8 unknowns against 8.
(3) Run 1781's headline amounts (complex, normalised by their mean; from its lab notes, 4 digits), with the masses HELD by refitting
    (A, delta) in each sector (2 unknowns for 2 ratios; every root found): the mixing with no other freedom.
(4) Four copies, the fourth heavy and integrated out to leading order (Schur): M_eff = M_3 - kappa v v^dagger, v_a = the hop on the side
    (a, 4); amounts per chi (the same on a root and its opposite) tie the sides to the fourth of one sector to the triangle of the other:
    h_u(14, 24, 34) = h_d(23, 13, 12), h_d(14, 24, 34) = h_u(23, 13, 12) (run 1779's table).  Continuation of the real solutions in kappa.
Output extra_output.txt."""
import sys, json, numpy as np
from scipy.optimize import least_squares
from lib import *
def score(r):
    return float(abs(np.log(r['Vus']/CKM['Vus'])) + abs(np.log(max(r['Vcb'], 1e-12)/CKM['Vcb'])) + abs(np.log(max(r['Vub'], 1e-12)/CKM['Vub'])))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
rng = np.random.default_rng(17824)
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 400

def run(label, build, starts):
    best = None; nsol = 0
    for x0, js in starts:
        try:
            r = least_squares(lambda x: quark_res(mix(*build(x)), js), x0, method='trf', max_nfev=3000)
        except Exception:
            continue
        c = float(np.sum(r.fun**2))
        if np.max(np.abs(r.fun)) < 1e-6: nsol += 1
        if best is None or c < best[0]: best = (c, r.x, js, r.fun)
    rr = mix(*build(best[1]))
    say(f"[{label}] {len(starts)} starts: runs reaching all 8 targets: {nsol}; min chi^2 = {best[0]:.4g}")
    say(f"    best: {summary(rr)}; residuals (m_u, m_c, m_d, m_s, Vus, Vcb, Vub, J) in tolerances {np.round(best[3], 2)}")
    return best

# (1)
def b_Rdc(x):
    return Mz(x[0:3]*np.exp(-1j*x[3])), Mz(zhop(2*x[4], x[5], [1, 1, 1]))
st = [(np.r_[rng.uniform(0.3, 1.1)*(1 + 0.4*rng.normal(size=3)), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1.1), rng.uniform(-np.pi, np.pi)],
       (1, -1)[k % 2]) for k in range(NST)]
run("Rdc: down amounts equal (forced by the electron on its Koide branch), up real free", b_Rdc, st)
# also the mirror case: up equal, down real free (neutrinos forced? not by Koide; for completeness)
def b_Ruc(x):
    return Mz(zhop(2*x[4], x[5], [1, 1, 1])), Mz(x[0:3]*np.exp(-1j*x[3]))
run("Ruc: up amounts equal, down real free (for comparison)", b_Ruc, st)

# (2)
def b_phiLc(x):
    c1 = x[0] + 1j*x[1]
    return Mz(zhop(2*x[2], x[3], 1 + c1*F_U)), Mz(zhop(2*x[4], x[5], 1 + c1*F_D))
def b_phiQc(x):
    c1 = x[0] + 1j*x[1]; c2 = x[6] + 1j*x[7]
    return Mz(zhop(2*x[2], x[3], 1 + c1*F_U + c2*F_U**2)), Mz(zhop(2*x[4], x[5], 1 + c1*F_D + c2*F_D**2))
st = [(np.r_[0.2*rng.normal(size=2), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi)], (1, -1)[k % 2]) for k in range(NST)]
run("phiLc: h = 1 + c F, c complex, (A, delta) free (6 unknowns)", b_phiLc, st)
st = [(np.r_[0.2*rng.normal(size=2), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi), rng.uniform(0.3, 1), rng.uniform(-np.pi, np.pi),
             0.05*rng.normal(size=2)], (1, -1)[k % 2]) for k in range(NST)]
bq = run("phiQc: h = 1 + c1 F + c2 F^2, complex, (A, delta) free (8 unknowns, square)", b_phiQc, st)
x = bq[1]; c1 = x[0] + 1j*x[1]; c2 = x[6] + 1j*x[7]
say(f"    phiQc best: c1 = {c1:.4f}, c2 = {c2:.4f}; h_u on (12),(13),(23) = {np.round(edges_to_sides(1 + c1*F_U + c2*F_U**2), 4)},"
    f" h_d = {np.round(edges_to_sides(1 + c1*F_D + c2*F_D**2), 4)}")

# (3) run 1781's headline amounts, masses held by (A, delta)
au = np.array([-0.2024-0.0258j, -0.2149-0.0277j, -0.2268-0.0244j]); ad = np.array([-0.1950-0.0356j, -0.2023-0.0352j, -0.2099-0.0372j])
hu = sides_to_edges(au/au.mean()); hd = sides_to_edges(ad/ad.mean())
say(f"\n(3) run 1781 headline amounts (sides (12),(13),(23)): eta_u = {np.round(au/au.mean() - 1, 4)}, eta_d = {np.round(ad/ad.mean() - 1, 4)}")
def fit_base(h, targ):
    roots = []
    for _ in range(80):
        x0 = [rng.uniform(0.3, 1.2), rng.uniform(-np.pi, np.pi)]
        r = least_squares(lambda x: np.log(np.array(ratios(lb(Mz(zhop(2*x[0], x[1], h)))[1]))/np.array(targ)), x0)
        if np.max(np.abs(r.fun)) < 1e-9:
            k = (round(abs(r.x[0]), 6), round(np.cos(3*r.x[1]), 6), round(np.sin(3*r.x[1]), 6))
            if k not in [q[0] for q in roots]: roots.append((k, r.x))
    return [q[1] for q in roots]
RU = fit_base(hu, (MQ['u'], MQ['c'])); RD = fit_base(hd, (MQ['d'], MQ['s']))
say(f"    (A, delta) holding the masses: up {len(RU)} roots, down {len(RD)} roots (mod 2 pi/3 and sign)")
rows = []
for xu in RU:
    for xd in RD:
        for conj in (False, True):
            du = -xu[1] if conj else xu[1]; dd = -xd[1] if conj else xd[1]
            hu_ = np.conj(hu) if conj else hu; hd_ = np.conj(hd) if conj else hd
            for shift in (0, 2*np.pi/3, 4*np.pi/3):          # a third of a turn in one sector only is not a rephasing
                rr = mix(Mz(zhop(2*xu[0], du, hu_)), Mz(zhop(2*xd[0], dd + shift, hd_)))
                rows.append((score(rr), 4*xu[0]**2, du, 4*xd[0]**2, dd + shift, rr))
rows.sort(key=lambda t: t[0])
nf2 = sum(1 for r in rows if max(abs(np.log(r[5]['Vus']/CKM['Vus'])), abs(np.log(r[5]['Vcb']/CKM['Vcb'])), abs(np.log(r[5]['Vub']/CKM['Vub']))) < np.log(2))
say(f"    {len(rows)} configurations (roots x conjugation x a third in one sector); within a factor two on all three angles: {nf2}; the five best:")
for sc, a2u, du, a2d, dd, rr in rows[:5]:
    say(f"    score {sc:.3f}: A_u^2 {a2u:.3f} d_u {du:+.4f}, A_d^2 {a2d:.3f} d_d {dd:+.4f}: {summary(rr)}")

# (4) four copies, per chi
say("\n(4) four copies, fourth integrated out (M_eff = M_3 - kappa v v^dagger), amounts per chi, continuation of the real solutions")
try:
    R = json.load(open('<local-path>'))['R8h']['sols']
except Exception:
    R = []
def b_4(x, kap):
    au, du, ad, dd = x[0:3], x[3], x[4:7], x[7]
    su, sd = x[8], x[9]
    hu = au/su; hd = ad/sd                                     # triangle amounts (edges)
    hus = edges_to_sides(hu); hds = edges_to_sides(hd)         # sides (12),(13),(23)
    # amounts per chi: up (14,24,34) = down (23,13,12); down (14,24,34) = up (23,13,12)
    vu = su*np.exp(-1j*du)*np.array([hds[2], hds[1], hds[0]]); vd = sd*np.exp(-1j*dd)*np.array([hus[2], hus[1], hus[0]])
    Mu = Mz(au*np.exp(-1j*du)) - kap*np.outer(vu, np.conj(vu)); Md = Mz(ad*np.exp(-1j*dd)) - kap*np.outer(vd, np.conj(vd))
    return Mu, Md
for s in R[:4]:
    x = np.r_[np.array(s['x']), 0.85, 0.81]; js = s['js']; reached = 0.0
    for kap in np.linspace(0.02, 1.0, 50):
        r = least_squares(lambda y: np.r_[quark_res(mix(*b_4(np.r_[y, x[8:]], kap)), js)], x[:8], method='trf', max_nfev=2000)
        if np.max(np.abs(r.fun)) > 1e-6: break
        x[:8] = r.x; reached = kap
    Mu, Md = b_4(x, reached)
    say(f"    solution followed to kappa = {reached:.2f} (kappa = 1/m_4 in units of the triangle; s_u, s_d = 0.85, 0.81 held):"
        f" {summary(mix(Mu, Md))}; triangle amounts up {np.round(np.abs(x[0:3]), 3)}, down {np.round(np.abs(x[4:7]), 3)}")
open('<local-path>', 'w').write("\n".join(out) + "\n")
