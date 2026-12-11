# ================= 2. ring 22 exactly
say("\n== 2. ring 22 (L = 2): the tick-walk as an exact 8 x 8 operator")
r22 = rows[22]; g22 = r22['g']
say("gains along ring 22:", [int(x) for x in g22], "kinds (tick's frame):", r22['kinds'])
z = sp.symbols('z1:5'); mu = sp.symbols('mu')
Cs = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))
Sg = sp.diag(*z); Si = sp.diag(*[1 / zz for zz in z])
Ps = Si * Cs * Sg * Cs
trP = sp.simplify(Ps.trace())
cpP = sp.factor(sp.simplify((Ps - mu * sp.eye(4)).det() ))
Zs = sum(z); Zb = sum(1 / zz for zz in z)
ok_tr = sp.simplify(trP - sp.Rational(1, 4) * Zs * Zb) == 0
cl = sp.expand((mu - 1) ** 2 * (mu ** 2 - (sp.Rational(1, 4) * Zs * Zb / 1 - 2) * mu + 1))
ok_cp = sp.simplify(sp.expand(sp.expand(((mu * sp.eye(4) - Ps).det())) - cl)) == 0
say("P = S^-1 C S C (period operator of two ticks), exact: tr P = (1/4)|sum z_j|^2 [unit z]:", ok_tr, "; charpoly(P) = (mu-1)^2 (mu^2 - (tr P - 2) mu + 1):", ok_cp)
say("=> per tick eigenvalues l with l^2 = mu: charpoly of the 8x8 U = (l^2 - 1)^2 (l^4 - (4|<z>|^2 - 2) l^2 + 1), <z> = (1/4) sum_j e^{i theta_j}; bands omega = 0 (x2), pi (x2) flat and cos(omega) = +-|<z>| (four bands).")
# 8x8 charpoly check numerically
mx = 0; mx2 = 0; mx3 = 0
Lr = np.zeros(1)
def eight_walk(th):
    S8n = np.full((8, 8), 0.25) - np.eye(8)
    return np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ S8n
for _ in range(200):
    q = rng.uniform(-6, 6, 3); th = thetas(q)
    zz = np.exp(1j * th); zm = abs(zz.mean())
    ev = np.linalg.eigvals(Ufull(g22, th))
    pred = np.roots(np.polymul(np.polymul([1, 0, -1], [1, 0, -1]), [1, 0, -(4 * zm ** 2 - 2), 0, 1]))
    mx = max(mx, mset_dist(ev, pred))
    x, y, zq = q / 2
    mx2 = max(mx2, abs(zz.mean().real - np.cos(x) * np.cos(y) * np.cos(zq)), abs(zz.mean().imag + np.sin(x) * np.sin(y) * np.sin(zq)))
    # eight-link scattering walk: bands cos omega = Re<z>
say(f"8x8 U(q) spectrum vs closed form, 200 random q: max dist {mx:.1e}; <z> = cos x cos y cos z - i sin x sin y sin z (x=q_x/2 ...): {mx2:.1e}")
# Is ring 22's tick-walk the eight-link walk? compare |cos omega| on the moving bands
dif = []
for _ in range(200):
    q = rng.uniform(-6, 6, 3); th = thetas(q); zz = np.exp(1j * th).mean()
    dif.append(abs(abs(zz) - abs(zz.real)))
dif0 = []
for _ in range(100):
    q = rng.uniform(-6, 6, 3); q[2] = 0; th = thetas(q); zz = np.exp(1j * th).mean(); dif0.append(abs(abs(zz) - abs(zz.real)))
say(f"|<z>| versus Re<z>: differ by up to {max(dif):.3f} in general (the sin x sin y sin z piece), by {max(dif0):.1e} in the plane q_z = 0 (and the other two coordinate planes): ring 22's walk has the product shell cos omega = cos(q_x/2) cos(q_y/2) there, M = 0 (compared with the all-gains-one walk in item 5)")
RES['ring22'] = dict(gains=[int(x) for x in g22], charpoly_P_exact=bool(ok_cp), tr_exact=bool(ok_tr), spectrum_closed_form_err=mx, z_identity_err=mx2, abs_vs_re_max=max(dif), abs_vs_re_plane=max(dif0))
# per-tick small-q expansion of the cone: cos omega = |<z>|: omega ~ |q|/2 : exact speed 1/2 per cube side a tick; curvature / anisotropy
sp22 = {}
for dn, d in dirs.items():
    lam = np.array([0.05, 0.2, 0.5, 1.0, 2.0])
    zm = np.abs(np.exp(1j * thetas(lam[:, None] * d[None])).mean(axis=1))
    sp22[dn] = [float(x) for x in np.arccos(zm) / lam]
say("ring 22 omega(q)/|q| (per tick; exact cone is 1/2 at small q) at |q| = 0.05, 0.2, 0.5, 1, 2:", {k: np.round(v, 5) for k, v in sp22.items()})
RES['ring22']['omega_over_q'] = sp22

# ================= 1c. exact straight lines along the cube axes; crossings elsewhere
say("\n== 1c. along a direction d: is P(lam d) exactly the straight lines exp(i L v_s lam) (v_s = first-order slopes per tick = eig(H1)/30 in that direction)?")
lams = np.linspace(0, 4 * np.pi, 3001)
gens = {"gen1": np.array([1., 2., 3.]) / np.sqrt(14), "gen2": np.array([.3, .5, .8]) / np.linalg.norm([.3, .5, .8])}
alld = dict(dirs); alld.update(gens)
def mset_arr(Ps, targ):
    """max over lam of multiset distance between eig(P) and targ (N,4) complex"""
    ev = np.linalg.eigvals(Ps); worst = np.zeros(len(Ps))
    for n in range(len(Ps)):
        worst[n] = mset_dist(ev[n], targ[n])
    return worst
line_dev = {}
for r in rows:
    g, L = r['g'], r['L']; row = {}
    for dn, d in alld.items():
        v = np.linalg.eigvalsh(H1(r['A'], r['B'], thetas(d))) / 30
        lm = lams[::10]
        Ps = Pbatch(g, thetas(lm[:, None] * d[None]))
        base = np.exp(1j * L * lm[:, None] * v[None, :])
        if L % 2 == 0: row[dn] = float(mset_arr(Ps, base).max())
        else:
            best = 9
            for kk in range(4):          # which first-order branch is the N branch (+1); the other three sit at -1
                sg = -np.ones(4); sg[kk] = 1
                best = min(best, float(mset_arr(Ps, base * sg[None, :]).max()))
            row[dn] = best
    line_dev[r['ring']] = row
    r['line_dev'] = row
say("max over lam in [0, 4 pi] of the distance between eig(P) and {e^{i L v_s lam}} (0 = exact straight lines, no curvature, no gap):")
for r in rows:
    say(f"ring {r['ring']:>2} L={r['L']:>2} f={r['f']:>3}", {k: f"{v:.1e}" for k, v in r['line_dev'].items()})
RES['straight_line_deviation'] = line_dev

def scan(g, d, lams=lams):
    P = Pbatch(g, thetas(lams[:, None] * d[None]))
    ph = np.sort(np.angle(np.linalg.eigvals(P)), axis=1)
    gaps = np.diff(np.c_[ph, ph[:, :1] + 2 * np.pi], axis=1)
    return ph, gaps
def hyp(lam, M, c, l0): return np.sqrt(M ** 2 + (c * (lam - l0)) ** 2)
def ghat(g):
    L = len(g); return np.array([abs(np.sum(g * np.exp(-2j * np.pi * n * np.arange(L) / L))) / L for n in range(L)])
say("\n-- crossings along the directions where the lines are curved: local minima of the smallest nonzero adjacent spacing of P (lam > 0.1), hyperbola fit sqrt(M^2 + c^2 (lam - lam0)^2) in a window of +-12 grid points; accepted if the fit's error < 3% of the window's spacing range")
cross = {}
for r in rows:
    g, L = r['g'], r['L']; r['ghat'] = ghat(g); out = {}
    if r['A'] == 0 and r['B'] == 0: r['crossings'] = {}; continue
    for dn, d in alld.items():
        ph, gaps = scan(g, d)
        gz = np.where(gaps < 1e-6, np.inf, gaps)
        # remove permanent degeneracies
        gm = gz.min(axis=1); idx = gz.argmin(axis=1)
        perm = float(np.mean(gaps.min(axis=1) < 1e-6))
        mins = [i for i in range(12, len(lams) - 13) if np.isfinite(gm[i]) and gm[i] < gm[i - 1] and gm[i] <= gm[i + 1] and gm[i] < 1.0 and lams[i] > 0.1]
        lst = []
        for i in mins:
            sel = np.arange(i - 12, i + 13); k = idx[i]
            # follow the pair by nearest mid-phase
            gp = []
            mid0 = np.mod(ph[i, k] + gaps[i, k] / 2, 2 * np.pi)
            for j in sel:
                best = None
                for kk in range(4):
                    mid = np.mod(ph[j, kk] + gaps[j, kk] / 2, 2 * np.pi)
                    dm = abs(np.angle(np.exp(1j * (mid - mid0))))
                    if best is None or dm < best[0]: best = (dm, gaps[j, kk])
                gp.append(best[1])
            gp = np.array(gp)
            try:
                (M, c, l0), _ = curve_fit(hyp, lams[sel], gp, p0=[gm[i], 1.0, lams[i]], maxfev=5000)
                res = float(np.max(np.abs(hyp(lams[sel], M, c, l0) - gp))); rng_ = float(gp.max() - gp.min())
            except Exception:
                M, c, l0, res, rng_ = np.nan, np.nan, lams[i], np.inf, 1.0
            ok = res < 0.03 * max(rng_, 1e-9)
            lst.append(dict(lam0=float(l0), gap_P=float(abs(M)), gap_tick=float(abs(M) / L), c_tick=float(abs(c) / L), fit_res=res, ok=bool(ok), pair=int(k)))
        out[dn] = dict(minima=lst, permanent_degeneracy_fraction=perm)
    r['crossings'] = out
topgap = {}
for r in rows:
    if not r['crossings']:
        say(f"ring {r['ring']:>2} L={r['L']:>2} f={r['f']:>3}: A=B=0, all bands flat: nothing to scan"); continue
    acc = {dn: [e for e in v['minima'] if e['ok']] for dn, v in r['crossings'].items()}
    cnt = {dn: (len(a), sum(1 for e in a if e['gap_P'] > 1e-3)) for dn, a in acc.items() if len(a)}
    best = None
    for dn, a in acc.items():
        for e in a:
            if e['gap_P'] > 1e-3 and (best is None or e['gap_P'] > best[1]['gap_P']): best = (dn, e)
    topgap[r['ring']] = best
    txt = f"ring {r['ring']:>2} L={r['L']:>2} f={r['f']:>3}: accepted minima (all, avoided) {cnt}"
    if best: txt += f"; largest avoided: dir {best[0]} lam0 {best[1]['lam0']:.3f} M_tick {best[1]['gap_tick']:.5f} c_tick {best[1]['c_tick']:.4f}"
    say(txt)
RES['crossings'] = {r['ring']: r['crossings'] for r in rows}
xs = []; ys = []
for r in rows:
    if topgap.get(r['ring']):
        xs.append(r['ghat'][1:].max()); ys.append(topgap[r['ring']][1]['gap_tick'])
from scipy.stats import spearmanr
if len(xs) > 3:
    rho = spearmanr(xs, ys)
    say(f"Spearman correlation between max |ghat(n>0)| and the largest avoided gap per tick over {len(xs)} rings with one: rho = {rho[0]:.3f} (p = {rho[1]:.2f})")
    RES['gap_vs_ghat_spearman'] = [float(rho[0]), float(rho[1]), len(xs)]
RES['ghat'] = {r['ring']: [float(x) for x in r['ghat']] for r in rows}

# ================= 4. 3D local structure at the top avoided gap
say("\n== 4. 3D local structure at the largest avoided gap (pair followed by its mid-phase): gap^2 ~ M^2 + (q-q0)^T G (q-q0)")
def pair_gap(q, g, mid0, L0=None):
    P = Pbatch(g, thetas(np.asarray(q)[None])); ph = np.sort(np.angle(np.linalg.eigvals(P[0])))
    gp = np.diff(np.r_[ph, ph[0] + 2 * np.pi]); best = None
    for kk in range(4):
        mid = np.mod(ph[kk] + gp[kk] / 2, 2 * np.pi); dm = abs(np.angle(np.exp(1j * (mid - mid0))))
        if best is None or dm < best[0]: best = (dm, gp[kk])
    return best[1]
iso_tab = {}
for r in rows:
    tg = topgap.get(r['ring'])
    if not tg: continue
    dn, e = tg; g, L = r['g'], r['L']; q0 = e['lam0'] * alld[dn]
    ph0 = np.sort(np.angle(np.linalg.eigvals(Pbatch(g, thetas(q0[None]))[0]))); gp0 = np.diff(np.r_[ph0, ph0[0] + 2 * np.pi])
    k0 = int(np.argmin(np.where(gp0 < 1e-6, np.inf, gp0))); mid0 = np.mod(ph0[k0] + gp0[k0] / 2, 2 * np.pi)
    fun = lambda q: pair_gap(q, g, mid0)
    res = minimize(fun, q0, method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13, maxiter=3000))
    q1 = res.x; M3 = res.fun; hh = 2e-3; H = np.zeros((3, 3)); f2 = lambda q: fun(q) ** 2
    for a in range(3):
        for b in range(3):
            ea = np.eye(3)[a] * hh; eb = np.eye(3)[b] * hh
            H[a, b] = (f2(q1 + ea + eb) - f2(q1 + ea - eb) - f2(q1 - ea + eb) + f2(q1 - ea - eb)) / (4 * hh * hh)
    evw, evec = np.linalg.eigh(H / 2); ev = evw; c = np.sqrt(np.maximum(ev, 0)) / L
    v0 = evec[:, 0]; along = []
    for t in (0.2, 0.5, 1.0):
        qq = q1 + t * v0; resn = minimize(lambda w: fun(qq + w - np.dot(w, v0) * v0), np.zeros(3), method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13))
        along.append(float(resn.fun / L))
    iso_tab[r['ring']] = dict(dir=dn, q_line=[float(x) for x in q0], q_min=[float(x) for x in q1], gap_line_tick=e['gap_tick'], gap3_tick=float(M3 / L),
                              c_principal=[float(x) for x in c], gap_along_zero_direction=along, day_ratio_diag_over_axis=r['aniso_d_over_x'])
    say(f"ring {r['ring']:>2}: line min lam0 {e['lam0']:.3f} ({dn}) gap/tick {e['gap_tick']:.5f}; 3D min at q = {np.round(q1, 3)}, gap/tick {M3 / L:.5f}; principal speeds/tick {np.round(c, 4)}; min gap/tick at 0.2,0.5,1.0 along the zero direction (re-minimised across): {np.round(along, 6)}; day cone diag/axis {r['aniso_d_over_x']:.4f}")
RES['local_3d'] = iso_tab

# ================= 5. the mass shell law
say("\n== 5. cos(omega) = cos(M) cos(Phi) tested band by band; Phi = phases of the all-gains-one walk S C (same theta), four branches, sign free; M scanned")
def plain_phases(th): return np.sort(np.angle(np.linalg.eigvals(np.diag(np.exp(1j * th)) @ Cn)))
Ms = np.linspace(0, np.pi, 721)
def bands_along(g, L, d, lamgrid):
    """return list of bands (m, cluster, index): omega(lam) arrays; and rest omega0"""
    out = {}
    P = Pbatch(g, thetas(lamgrid[:, None] * d[None]))
    ph = np.angle(np.linalg.eigvals(P))
    c0 = np.abs(ph) < np.pi / 2
    # sort cluster-wise at each lam
    n0 = c0[0].sum()
    arr0 = np.zeros((len(lamgrid), 0)); arr1 = np.zeros((len(lamgrid), 0))
    v0 = np.sort(np.where(c0, ph, 9), axis=1)[:, :c0.sum(1)[0]]
    v1 = np.sort(np.where(~c0, wrap(ph - np.pi), 9), axis=1)[:, :(~c0).sum(1)[0]]
    return v0, v1
fit_summary = {}
lamg = np.linspace(0.05, 0.6, 12)
for ri in (8, 0, 22):
    r = rows[ri]; g, L = r['g'], r['L']
    for dn in ('x', 'xyz'):
        d = dirs[dn]
        v0, v1 = bands_along(g, L, d, lamg)
        Phi = np.array([plain_phases(thetas(l * d)) for l in lamg])            # (N,4)
        nfit = 0; ngood = 0; nmatch = 0; nflat = 0; recs = []
        for cl, vv in ((0, v0), (np.pi, v1)):
            for s in range(vv.shape[1]):
                for m in range(L):
                    om = (vv[:, s] + cl + 2 * np.pi * m) / L; om0 = (cl + 2 * np.pi * m) / L
                    best = (9, None, None)
                    for b in range(4):
                        for sg in (1, -1):
                            # residual over M grid
                            R = np.abs(np.cos(om)[None, :] - sg * np.cos(Ms)[:, None] * np.cos(Phi[:, b])[None, :]).max(axis=1)
                            i = int(R.argmin())
                            if R[i] < best[0]: best = (float(R[i]), float(Ms[i]), (b, sg))
                    # residual with M = rest frequency
                    base = min(np.abs(np.cos(om) - sg * np.cos(om0) * np.cos(Phi[:, b])).max() for b in range(4) for sg in (1, -1))
                    rngc = float(np.cos(om).max() - np.cos(om).min())
                    if rngc < 0.01: nflat += 1; continue
                    nfit += 1; good = best[0] < 0.1 * rngc; ngood += good; nmatch += (good and min(abs(best[1] - abs(wrap(om0))), abs(best[1] - np.pi + abs(wrap(om0)))) < 0.01)
                    recs.append((float(best[0]), best[1], float(base), float(om0), rngc))
        fit_summary[f"{ri}_{dn}"] = dict(nflat_skipped=nflat, nbands=nfit, res_below_1em3=int(ngood), M_equals_rest=int(nmatch), median_best_res_rel=float(np.median([x[0]/x[4] for x in recs])), median_res_M_is_rest_rel=float(np.median([x[2]/x[4] for x in recs])))
        say(f"ring {ri} L={L} dir {dn}: {nfit} dispersing bands (range of cos omega > 0.01 over |q| in [0.05,0.6]; {nflat} flatter ones skipped); best-fit residual < 10% of that range for {ngood}; of these with M = rest frequency (or pi minus it): {nmatch}; median best residual / range {np.median([x[0]/x[4] for x in recs]):.3f}; median (residual with M := rest frequency) / range {np.median([x[2]/x[4] for x in recs]):.3f}")
RES['mass_law'] = fit_summary
# control: the law written as the null (M = 0) for the ring 22 cone (best branch) and the exact identity
lam = np.linspace(0.05, 2.0, 40)
for dn in ('x', 'xy', 'xyz'):
    d = dirs[dn]; om = np.arccos(np.abs(np.exp(1j * thetas(lam[:, None] * d[None])).mean(axis=1)))
    Phi = np.array([plain_phases(thetas(l * d)) for l in lam])
    res = min(np.abs(np.cos(om) - sg * np.cos(Phi[:, b])).max() for b in range(4) for sg in (1, -1))
    say(f"ring 22 cone per tick vs best plain-walk branch (M = 0), |q| in [0.05, 2] along {dn}: max |cos omega - cos Phi_b| = {res:.3f}")
