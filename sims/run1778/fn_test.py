"""Run 1778, part B2 (added after part B's first round, said in lab_notes): the frames-a-day ladder read as
Froggatt-Nielsen charges.  M_X = D M0_X D with D = diag(eps^(g_i - min g)) (signed exponent, FN form, the
member-blind ladder), and M_X = M0_X o eps^|F_X| (Hadamard incl. the diagonal, the joining roots' frames).
The four classes of the three copies' frames over the 256 orientations: spacings (1,1), (1,2), (2,1).
Guides from memory.
"""
import sys, json
import mpmath as mp
mp.mp.dps = 30
def say(*a): print(*a); sys.stdout.flush()
I3 = mp.eye(3)
P = mp.matrix(3, 3)
for i in range(3): P[(i + 1) % 3, i] = 1
def M0(Aa, dd):
    u = mp.expjpi(dd/mp.pi); return I3 + (Aa/2)*(u*P + mp.conj(u)*P.T)
def dag(M): return M.transpose_conj()
def left_basis(M):
    E, U = mp.eighe(M*dag(M)); idx = sorted(range(3), key=lambda k: mp.re(E[k]))
    Us = mp.matrix(3, 3)
    for c, k in enumerate(idx):
        for r in range(3): Us[r, c] = U[r, k]
    return Us, [mp.sqrt(abs(mp.re(E[k]))) for k in idx]
def mixing(Mu, Md):
    Uu, su = left_basis(Mu); Ud, sd = left_basis(Md); V = dag(Uu)*Ud
    J = mp.im(V[0, 1]*V[1, 2]*mp.conj(V[0, 2])*mp.conj(V[1, 1]))
    return dict(Vus=float(abs(V[0, 1])), Vcb=float(abs(V[1, 2])), Vub=float(abs(V[0, 2])), J=float(J),
                su=[float(x) for x in su], sd=[float(x) for x in sd])
QUARK = dict(u=(mp.sqrt(3.09), mp.mpf('0.0745')), d=(mp.sqrt(2.39), mp.mpf('0.110')))
BASES = {'Koide both': (M0(mp.sqrt(2), mp.mpf(2)/9), M0(mp.sqrt(2), mp.mpf(2)/9)),
         'quark fits': (M0(*QUARK['u']), M0(*QUARK['d']))}
S = json.load(open('<local-path>'))
R = json.load(open('<local-path>'))
EPS = {k: mp.mpf(v) for k, v in R['eps'].items()}
combos = S['K_g_combos']
classes = {}
for Ku, Kd, gg in combos:
    g = (0,) + tuple(gg)
    three = sorted(g[:3]); sp_ = (three[1] - three[0], three[2] - three[1])
    classes.setdefault((tuple(g), Ku[0], Kd[0]), sp_)
def C7(M0x, g, Kx, eps):
    m = min(g[:3]); D = mp.diag([eps**(g[i] - m) for i in range(3)]); return D*M0x*D
def C7r(M0x, g, Kx, eps):   # the ladder the other way up
    m = max(g[:3]); D = mp.diag([eps**(m - g[i]) for i in range(3)]); return D*M0x*D
def C8(M0x, g, Kx, eps):
    M = M0x.copy()
    for i in range(3):
        for j in range(3): M[i, j] *= eps**abs(Kx + g[i] + g[j])
    return M
out = []
seen = set()
for (g, Ku, Kd), spc in sorted(classes.items()):
    for cname, C in [('C7 FN D M0 D, ladder up', C7), ('C7r FN, ladder down', C7r), ('C8 Hadamard eps^|F|', C8)]:
        key = (spc, cname, (Ku, Kd) if cname.startswith('C8') else None, g if True else None)
        for bname, (Mu0, Md0) in BASES.items():
            for ename, eps in EPS.items():
                r = mixing(C(Mu0, g, Ku, eps), C(Md0, g, Kd, eps))
                out.append(dict(g=g, spacing=spc, Ku=Ku, Kd=Kd, kind=cname, base=bname, eps=ename, **r))
# summarise: distinct results (many orientations give identical numbers)
uniq = {}
for o in out:
    k = (o['spacing'], o['kind'], o['base'], o['eps'], round(o['Vus'], 6), round(o['Vcb'], 6), round(o['Vub'], 7))
    uniq.setdefault(k, o)
say("distinct outcomes:", len(uniq), " of", len(out), "evaluations")
for k, o in sorted(uniq.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2], kv[0][3])):
    say(f"  spacing {o['spacing']} | {o['kind'][:24]:24s} | {o['base']:10s} | {o['eps'][:12]:12s} | g {o['g']} Ku {o['Ku']:+d} Kd {o['Kd']:+d} |"
        f" {o['Vus']:.4f} {o['Vcb']:.4f} {o['Vub']:.5f} J {o['J']:+.1e} | m_d/m_b {o['sd'][0]**2/o['sd'][2]**2:.1e} m_s/m_b {o['sd'][1]**2/o['sd'][2]**2:.1e}")
# reverse: eps for Vus = 0.225 in C7 / C7r with quark fits, spacing classes
say("\nreverse solve, FN ladders (signed), quark fits:")
rev = []
for (g, Ku, Kd), spc in sorted(classes.items()):
    for cname, C in [('C7', C7), ('C7r', C7r)]:
        Mu0, Md0 = BASES['quark fits']
        f = lambda e: mixing(C(Mu0, g, Ku, e), C(Md0, g, Kd, e))['Vus'] - 0.225
        grid = [mp.mpf(k)/100 for k in range(1, 100)]
        vals = [f(e) for e in grid]
        for k in range(len(grid) - 1):
            if vals[k]*vals[k + 1] < 0:
                lo, hi = grid[k], grid[k + 1]
                for _ in range(60):
                    mid = (lo + hi)/2
                    if f(lo)*f(mid) <= 0: hi = mid
                    else: lo = mid
                e = (lo + hi)/2
                r = mixing(C(Mu0, g, Ku, e), C(Md0, g, Kd, e))
                key = (spc, cname, round(float(e), 5))
                if key in seen: continue
                seen.add(key)
                near = sorted(EPS.items(), key=lambda kv: abs(kv[1] - e))[:3]
                say(f"  spacing {spc} {cname:4s} g {g}: eps = {float(e):.5f}: V_cb {r['Vcb']:.4f} V_ub {r['Vub']:.5f} J {r['J']:+.1e};"
                    f" m_d/m_b {r['sd'][0]**2/r['sd'][2]**2:.1e}, m_s/m_b {r['sd'][1]**2/r['sd'][2]**2:.1e}; nearest "
                    + ", ".join(f"{a} ({float(b - e):+.4f})" for a, b in near))
                rev.append(dict(spacing=spc, kind=cname, g=g, eps=float(e), **r))
json.dump(dict(out=list(uniq.values()), rev=rev), open('<local-path>', 'w'), indent=1, default=str)
