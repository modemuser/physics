"""run2134 part 1a and 2: the walk's own body (phase m on what bounces) at rest and moving, three variants.
Momentum space, exact eigenvectors. Writes moving.json, moving.out."""
import json, sys, time
import numpy as np
sys.dont_write_bytecode = True
import walklib as W

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

def prog(stage, frac, extra=None):
    try: P = json.load(open("progress.json"))
    except Exception: P = {"started": time.time(), "stages": {}}
    P["stages"][stage] = frac; P["now"] = time.time()
    if extra: P.setdefault("notes", {}).update(extra)
    json.dump(P, open("progress.json", "w"))

RES = {}
# ------------------------------------------------------------------ variant tables
VAR = {
    "iii_8links": dict(U=W.U8, n=8, S=W.S8V, dim=3),
    "ii_4oneway": dict(U=W.U4, n=4, S=W.SV, dim=3),
    "i_2line": dict(U=lambda q, m: W.U2(q[0], m), n=2, S=np.array([[1.0, 0, 0], [-1.0, 0, 0]]), dim=1),
}
LINK = {"iii_8links": np.sqrt(3) / 2, "ii_4oneway": np.sqrt(3) / 2, "i_2line": 1.0}     # link length, cube sides
CWALK = {"iii_8links": 0.5, "ii_4oneway": None, "i_2line": 1.0}                          # the walk's own cone, cube sides a tick


def body_state(name, q, m):
    """the massive band's eigenvector at q: the band continuing the state at q = 0 that carries the phase m."""
    v = VAR[name]; U = v["U"](q, m); n = v["n"]
    C = W.coin(n, m)
    om, vec = W.bands(U)
    # pick the band with the largest overlap with the uniform (N) state at small q: the massive one, omega near 2m
    target = 2 * m
    d = np.abs(np.exp(-1j * om) - np.exp(-1j * target))
    # among states not flat (flat at 0, pi only for n = 8), choose closest to 2m continued; for small q fine
    i = int(np.argmin(d))
    psi = vec[:, i] / np.linalg.norm(vec[:, i])
    out = C @ psi                     # what leaves along each link this tick
    t = np.abs(out) ** 2
    return om[i], psi, t


def track(name, qdir, m, qs):
    """follow the massive band along a ray, by continuity of the eigenvector."""
    v = VAR[name]; n = v["n"]
    rows = []; prev = None
    for qq in qs:
        q = qq * qdir
        U = v["U"](q, m); om, vec = W.bands(U)
        if prev is None:
            i = int(np.argmin(np.abs(np.exp(-1j * om) - np.exp(-2j * m))))
        else:
            i = int(np.argmax(np.abs(vec.conj().T @ prev)))
        psi = vec[:, i] / np.linalg.norm(vec[:, i]); prev = psi
        t = np.abs(W.coin(n, m) @ psi) ** 2
        rows.append((qq, float(om[i]), t))
    return rows


def unwrap_om(rows):
    o = np.unwrap([r[1] for r in rows]); return o


# ------------------------------------------------------------------ 1a: at rest
say("== 1a. the walk's own body at rest (q = 0), phase m on what bounces; m = 0.2")
m = 0.2
for name, v in VAR.items():
    q0 = np.zeros(3)
    om, psi, t = body_state(name, q0, m)
    Sh = v["S"] / np.linalg.norm(v["S"], axis=1)[:, None]
    Tij = (t[:, None, None] * Sh[:, :, None] * Sh[:, None, :]).sum(0)
    third = np.einsum('j,ja,jb,jc->abc', t, Sh, Sh, Sh)
    cur = t @ v["S"]
    say(f"{name}: omega = {om:.6f} (2m = {2*m}); counts t_j = {np.round(t, 6)}; current {np.round(cur, 12)}")
    say(f"   link stress per unit energy sum t s^ s^ (E12 units, links null) =\n{np.round(Tij, 6)}")
    say(f"   trace in E12 form -1 + tr = {-1 + np.trace(Tij):.2e} (null links: 0); third moment max |.| = {np.abs(third).max():.4f}")
    # in the walk's own cone (c = c_walk): a link moves at LINK/c_walk
    if CWALK[name]:
        r = LINK[name] / CWALK[name]
        say(f"   in the walk's own cone a link moves at {r:.4f} c_walk: trace -1 + {r**2:.3f} tr = {-1 + r**2*np.trace(Tij):.4f}; pressure/energy = {r**2*np.trace(Tij)/3:.4f} (radiation 1/3)")
    RES.setdefault("rest", {})[name] = dict(omega=float(om), t=t.tolist(), T=Tij.tolist(), third_max=float(np.abs(third).max()))
prog("1a rest", 1.0)

# ------------------------------------------------------------------ 2: moving
say("\n== 2. moving: eigenvector of the massive band at q (momentum phase e^{i q.x}); fit t_j ~ D_j^k")
def fitk(t, D):
    A = np.c_[np.log(D), np.ones_like(D)]
    sol, *_ = np.linalg.lstsq(A, np.log(t), rcond=None)
    res = np.log(t) - A @ sol
    return sol[0], float(np.abs(res).max())

dirs = {"axis x": np.array([1.0, 0, 0]), "diag 111": np.ones(3) / np.sqrt(3), "face 110": np.array([1.0, 1, 0]) / np.sqrt(2),
        "generic": np.array([0.37, 0.81, 0.45]) / np.linalg.norm([0.37, 0.81, 0.45])}
masses = [0.05, 0.2, 0.5]
RES["moving"] = []
k_e12_small = {}
for name, v in VAR.items():
    S = v["S"]; Sh = S / np.linalg.norm(S, axis=1)[:, None]
    for dn, d in dirs.items():
        if name == "i_2line" and dn != "axis x": continue
        for m in masses:
            qmax = 3.0 if name != "i_2line" else 2.5
            qs = np.linspace(0, qmax, 601)
            rows = track(name, d, m, qs)
            om = unwrap_om(rows)
            dom = np.gradient(om, qs)            # d omega / d|q| along the ray
            for idx in (12, 60, 150, 300, 450):
                qq, _, t = rows[idx]
                Vc = t @ S                        # HF current, cube sides a tick
                Vray = dom[idx] * d
                hf_err = float(np.abs(Vc - Vray).max())
                # E12 units: link speed 1
                V12 = Vc / LINK[name]; sp = np.linalg.norm(V12)
                if sp < 1e-9 or sp >= 1: continue
                g = 1 / np.sqrt(1 - sp**2); D = 1 / (g * (1 - Sh @ V12))
                k12, r12 = fitk(t, D)
                a1 = float(np.linalg.lstsq((Sh @ V12)[:, None], len(t) * t - 1, rcond=None)[0][0])
                kw = rw = None
                if CWALK[name]:
                    Vw = Vc / CWALK[name]; spw = np.linalg.norm(Vw)
                    if spw < 1:
                        gw = 1 / np.sqrt(1 - spw**2); Dw = 1 / (gw * (1 - Sh @ Vw)); kw, rw = fitk(t, Dw)
                # link stress per energy, and off-diagonal (cubic) term
                Tij = (t[:, None, None] * Sh[:, :, None] * Sh[:, None, :]).sum(0)
                row = dict(variant=name, dir=dn, m=m, q=float(qq), omega_rel=float(om[idx] - om[0]), V_E12=V12.tolist(), speed_E12=float(sp),
                           hf_err=hf_err, a_dipole=a1, k_E12=float(k12), k_E12_resid=r12, k_walk=None if kw is None else float(kw),
                           k_walk_resid=rw, t=t.tolist(), T=Tij.tolist())
                RES["moving"].append(row)
                if idx == 12: k_e12_small[(name, dn, m)] = (sp, k12, kw, a1, r12)
            prog("2 moving", len(RES["moving"]) / 300.0)
say("first-order limit (smallest q on each ray): variant, direction, m, |V| (link speeds), k (c = link speed), k (c = walk's cone)")
for key, (sp, k12, kw, a1, r12) in k_e12_small.items():
    say(f"   {key[0]:12s} {key[1]:9s} m={key[2]:<5} |V|={sp:.4f}  k_E12={k12:.4f} (max log resid {r12:.1e})  k_walk={'-' if kw is None else f'{kw:.4f}'}  dipole n t - 1 = a V.s^: a={a1:.4f}")
say("\nall rows: variant dir m |V|_E12 k_E12 (max log resid) k_walk HF err")
for r in RES["moving"]:
    say(f"   {r['variant']:12s} {r['dir']:9s} m={r['m']:<5} q={r['q']:.3f} |V|={r['speed_E12']:.4f} k12={r['k_E12']:.4f} ({r['k_E12_resid']:.1e}) "
        f"a={r['a_dipole']:.3f} kw={'-' if r['k_walk'] is None else format(r['k_walk'], '.4f')} ({'-' if r['k_walk_resid'] is None else format(r['k_walk_resid'], '.1e')}) HF {r['hf_err']:.1e}")

# cubic term of the four one-way links: T^{xy} for V along z, against the eight
say("\n== cubic anisotropy of a moving body's link stress: T^{xy} per unit energy with V along z")
for name in ("ii_4oneway", "iii_8links"):
    v = VAR[name]; Sh = v["S"] / np.linalg.norm(v["S"], axis=1)[:, None]
    rows = track(name, np.array([0, 0, 1.0]), 0.2, np.linspace(0, 0.2, 41))
    qq, _, t = rows[10]
    V12 = (t @ v["S"]) / LINK[name]
    Tij = (t[:, None, None] * Sh[:, :, None] * Sh[:, None, :]).sum(0)
    say(f"   {name}: V_E12 = {np.round(V12, 5)}, T^xy = {Tij[0,1]:.5f}, T^xy/V_z = {Tij[0,1]/V12[2]:.4f} (by hand for a 2-design with k = 3: 1/sqrt3 = {1/np.sqrt(3):.4f} on the tetrahedron, 0 on the cube)")
    RES.setdefault("cubic", {})[name] = dict(V=V12.tolist(), Txy=float(Tij[0, 1]))


# ------------------------------------------------------------------ closed form of the counts (8 links), checked
say("\n== closed form, eight links: t_j proportional to 1 - cos(omega + q.s_j) (by hand from the eigen-equation; check)")
rng = np.random.default_rng(2134); mx = 0
for _ in range(200):
    q = rng.uniform(-2, 2, 3); m = rng.uniform(0.02, 1.2)
    oms, vec = W.bands(W.U8(q, m))
    for i in range(8):
        if min(abs(np.exp(1j * oms[i]) - 1), abs(np.exp(1j * oms[i]) + 1)) < 1e-6: continue   # the six flat bands
        t = np.abs(W.coin(8, m) @ vec[:, i]) ** 2
        p = 1 - np.cos(oms[i] + W.S8V @ q); p /= p.sum(); mx = max(mx, np.abs(p - t / t.sum()).max())
say(f"   200 random (q, m): max |t - closed form| = {mx:.1e}")
RES["closed_form_err"] = float(mx)

# ------------------------------------------------------------------ momentum (addition given after launch)
say("\n== momentum carried by the chi on the links (coordinator's addition after launch)")
say("   P_links per chi = sum_lines (n_plus - n_minus) s_line = sum_j t_j s_j (= V by Hellmann-Feynman); times the energy a chi carries.")
say("   columns: m, |q| (the walk's own momentum, the translation phase), Omega = omega - m (energy from the gap centre), |V| cube/tick,")
say("   P_E12 = Omega V/u_L^2 (each chi null for E12's form, energy Omega, u_L = sqrt3/2 the link speed), q/P_E12, gamma m V (smooth, c = u_L), q/(Omega V/c_w^2) with c_w^2 = m cot m/4")
RES["momentum"] = []
for m in (0.05, 0.2, 0.5):
    for qq in (0.02, 0.1, 0.3, 0.8):
        for dn in ("axis x", "diag 111"):
            d = dirs[dn]; rows = track("iii_8links", d, m, np.linspace(0, qq, 81))
            q_, om_, t = rows[-1]
            Om = om_ - m; V = t @ W.S8V; sp = np.linalg.norm(V)
            uL = np.sqrt(3) / 2; P12 = Om * sp / uL**2
            g = 1 / np.sqrt(1 - (sp / uL)**2); smooth = g * m * sp / uL**2
            cw2 = m / np.tan(m) / 4
            row = dict(m=m, q=qq, dir=dn, Omega=float(Om), V=float(sp), P_links_E12=float(P12), q_over_Plinks=float(qq / P12),
                       gmV=float(smooth), q_over_walkcone=float(qq / (Om * sp / cw2)))
            RES["momentum"].append(row)
            say(f"   m={m:<5} |q|={qq:<5} {dn:9s} Omega={Om:.5f} |V|={sp:.5f}  P_links={P12:.5f}  q/P_links={qq/P12:.4f}  gamma m V={smooth:.5f}  q/(Omega V/c_w^2)={qq/(Om*sp/cw2):.4f}")

json.dump(RES, open("moving.json", "w"), indent=1)
open("moving.out", "w").write("\n".join(OUT) + "\n")
prog("2 moving", 1.0)
