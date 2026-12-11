"""Run 1287: edge conjugation (WAL-182). See lab_notes.md. Line walk of run 1234 (coin then A up, B down), uniform theta."""
import numpy as np, json, itertools
OUT = '<local-path>'
X = 1500; x = np.arange(-X, X + 1); n = len(x); iq = int(np.where(x == 0)[0][0])

def tick(A, B, th):
    c, s = np.cos(th), np.sin(th)
    return np.roll(c * A - 1j * s * B, 1), np.roll(-1j * s * A + c * B, -1)
def Rrev(A, B): return np.roll(B, 1), np.roll(A, -1)
def Crev(A, B): a, b = Rrev(A, B); return np.conj(a), np.conj(b)
def dens(A, B): return abs(A) ** 2 + abs(B) ** 2
def field(th, w, quarter=True):
    f = np.full(n, th, float)
    if w > 0: f[(x >= -w) & (x <= -1)] = -th
    if quarter: f[iq] = np.pi / 2
    return f
def bloch_vec(th, k0):
    c, s = np.cos(th), np.sin(th)
    M = np.diag([np.exp(-1j * k0), np.exp(1j * k0)]) @ np.array([[c, -1j * s], [-1j * s, c]])
    def phases(k):
        Mk = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]]); return np.sort(np.angle(np.linalg.eigvals(Mk)))
    w, V = np.linalg.eig(M); ph = np.angle(w); out = []
    for j in range(2):
        h = 1e-5
        def eph(k):
            Mk = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]]); ww, VV = np.linalg.eig(Mk)
            jj = np.argmin(abs(np.angle(ww * np.exp(-1j * ph[j])))); return np.angle(ww[jj])
        # group velocity of band: d(phase)/dk with e^{i phase} eigenvalue = e^{-i omega t}: v = -d phase / dk
        v = -(eph(k0 + h) - eph(k0 - h)) / (2 * h); out.append((v, V[:, j]))
    out.sort(key=lambda t: -t[0]); return out[0]
def packet(th, sigma, xc, k0):
    g = np.exp(-(x - xc) ** 2 / (4 * sigma ** 2)).astype(complex)
    if k0 == 0: A = g.copy(); B = g.copy(); v = 0.0
    else:
        v, vec = bloch_vec(th, k0); ph = np.exp(1j * k0 * x); A = g * ph * vec[0]; B = g * ph * vec[1]
    nr = np.sqrt(dens(A, B).sum()); return A / nr, B / nr, v
def width(A, B):
    e = dens(A, B); t = e.sum(); m = (e * x).sum() / t; return float(np.sqrt((e * (x - m) ** 2).sum() / t)), float(m)
def ov(a, b): return abs(np.vdot(a, b))
def run(th, w, sigma, k0, d, quarter=True, Tmax=None):
    xc = -w - d; A0, B0, v = packet(th, sigma, xc, k0); f = field(th, w, quarter)
    Ca, Cb = Crev(A0, B0); rho_ref = dens(Ca, Cb); ref = np.concatenate([Ca, Cb])
    if Tmax is None: Tmax = int(min(6000, 12 * (d + w) / max(v, 0.05) + 200)) if k0 != 0 else 4000
    A, B = A0.copy(), B0.copy(); F = 0.0; rec = []
    for t in range(Tmax + 1):
        sq = dens(A, B)
        ocv = ov(ref, np.concatenate([A, B])); bc = float(np.sqrt(sq * rho_ref).sum())
        rec.append((F, ocv, bc, width(A, B)[0], width(A, B)[1], sq.sum()))
        F += abs(A[iq]) ** 2
        A, B = tick(A, B, f)
    rec = np.array(rec); T = int(np.argmax(rec[:, 0] >= 0.5)) if (rec[:, 0] >= 0.5).any() else -1
    out = {'v': float(v), 'Tmax': Tmax, 'T_half_reflected': T, 'F_end': float(rec[-1, 0]), 'sq_kept': float(abs(rec[:, 5] - 1).max()), 'sigma0': float(width(A0, B0)[0])}
    if T > 0 and 2 * T <= Tmax:
        out['at_2T'] = {'overlap': float(rec[2 * T, 1]), 'bc_density': float(rec[2 * T, 2]), 'width': float(rec[2 * T, 3]), 'center': float(rec[2 * T, 4]), 'F': float(rec[2 * T, 0])}
        lo, hi = int(1.2 * T), min(int(3 * T), Tmax); j = lo + int(np.argmax(rec[lo:hi + 1, 1])); jb = lo + int(np.argmax(rec[lo:hi + 1, 2]))
        out['best_overlap'] = {'t': j, 'overlap': float(rec[j, 1]), 'F': float(rec[j, 0]), 'width': float(rec[j, 3])}
        out['best_bc'] = {'t': jb, 'bc': float(rec[jb, 2]), 'F': float(rec[jb, 0]), 'width': float(rec[jb, 3])}
        out['min_width_after_T'] = {'t': int(T + np.argmin(rec[T:, 3])), 'width': float(rec[T:, 3].min())}
    return out, rec

res = {}
# exact reference: plain ring, T ticks, C, T ticks
ref = {}
for th in (0.1, 0.3, 0.8):
    for sigma, k0 in ((4, 0), (30, 0), (4, 0.7), (30, 0.7)):
        A0, B0, v = packet(th, sigma, -100, k0); A, B = A0.copy(), B0.copy(); f = np.full(n, th)
        for t in range(300): A, B = tick(A, B, f)
        A, B = Crev(A, B)
        for t in range(300): A, B = tick(A, B, f)
        Ca, Cb = Crev(A0, B0); ref[f'th{th}_s{sigma}_k{k0}'] = float(ov(np.concatenate([Ca, Cb]), np.concatenate([A, B])))
res['exact_reference_overlap_plain_C_at_T=300'] = ref; print('exact reference overlaps (must be 1):', min(ref.values()), max(ref.values()))
# R without C (linear) in the plain ring: how far is it
Rref = {}
for th in (0.3,):
    A0, B0, v = packet(th, 4, -100, 0.7); A, B = A0.copy(), B0.copy(); f = np.full(n, th)
    for t in range(300): A, B = tick(A, B, f)
    A, B = Rrev(A, B)
    for t in range(300): A, B = tick(A, B, f)
    Ca, Cb = Crev(A0, B0); Rref['R_only_th0.3_sigma4_k0.7'] = float(ov(np.concatenate([Ca, Cb]), np.concatenate([A, B])))
res['R_only_reference'] = Rref; print('R only (no conjugation) plain:', Rref)

grid = {}
print('\nth  sigma  k0   w   | T   F(2T)  overlap@2T  bc@2T  width@2T (start) | best overlap [t, F] | min width after T')
for th, (sigma, k0), w in itertools.product((0.1, 0.3, 0.8), ((4, 0), (30, 0), (4, 0.7), (30, 0.7)), (0, 1, 2, 5, 20)):
    d = 40 if sigma == 4 else (90 if k0 == 0 else 150)
    o, rec = run(th, w, sigma, k0, d); grid[f'th{th}_s{sigma}_k{k0}_w{w}'] = o
    if 'at_2T' in o:
        a = o['at_2T']; b = o['best_overlap']
        print(f"{th} {sigma:3d} {k0:4} {w:3d} | {o['T_half_reflected']:4d} {a['F']:.2f}  {a['overlap']:.3f}  {a['bc_density']:.3f}  {a['width']:6.1f} ({o['sigma0']:.1f}) | {b['overlap']:.3f} [{b['t']}, {b['F']:.2f}] | {o['min_width_after_T']['width']:.1f}")
    else: print(f"{th} {sigma:3d} {k0:4} {w:3d} | no half-reflection within Tmax={o['Tmax']}, F_end={o['F_end']:.3f}")
res['grid'] = grid

# wide scan of w for refocusing (moving packet sigma 4, th 0.3 and 0.8; and rest sigma 4)
wide = {}
print('\nwide scan of w (sigma 4, d 40):')
for th, k0 in ((0.3, 0.7), (0.8, 0.7), (0.3, 0), (0.1, 0.7)):
    for w in (0, 1, 2, 5, 10, 20, 40, 80, 160, 320, 640):
        o, rec = run(th, w, 4, k0, 40); wide[f'th{th}_k{k0}_w{w}'] = o
        if 'best_overlap' in o:
            print(f" th {th} k0 {k0} w {w:4d}: T {o['T_half_reflected']:4d} F_end {o['F_end']:.2f}; overlap@2T {o['at_2T']['overlap']:.3f}; best overlap {o['best_overlap']['overlap']:.3f} (t {o['best_overlap']['t']}, F {o['best_overlap']['F']:.2f}); min width after T {o['min_width_after_T']['width']:.1f}; width@2T {o['at_2T']['width']:.1f}")
        else: print(f" th {th} k0 {k0} w {w:4d}: not half reflected (F_end {o['F_end']:.2f})")
res['wide_w'] = wide

# time inside against time outside: for a spread packet, scan d (outside distance) and w; best min width after return
tin = {}
print('\nsigma 4, th 0.3, k0 0.7: best overlap over (d, w) grid (time outside ~ d/v, inside ~ w/v_in):')
best = (0, None)
for d in (20, 40, 80, 160, 320):
    for w in (0, 20, 40, 80, 160, 320):
        o, rec = run(0.3, w, 4, 0.7, d)
        if 'best_overlap' in o:
            tin[f'd{d}_w{w}'] = o['best_overlap']['overlap']
            if o['best_overlap']['overlap'] > best[0]: best = (o['best_overlap']['overlap'], (d, w, o['best_overlap']))
print(' table (rows d, cols w=0,20,40,80,160,320):')
for d in (20, 40, 80, 160, 320): print('  d', d, [round(tin.get(f'd{d}_w{w}', float('nan')), 3) for w in (0, 20, 40, 80, 160, 320)])
res['d_w_grid_best_overlap'] = tin; print(' best:', best)

# relabelling test on densities: psi under direct mirrored rule vs phi = Kd psi under plain rule with conjugation at edge crossings
th, w = 0.3, 20; A0, B0, v = packet(th, 4, -w - 40, 0.7); f = field(th, w, True)
A, B = A0.copy(), B0.copy()
plain = np.where(f == -th, th, f)   # plain rule with the stretch plain (quarter place kept)
ins = (x >= -w) & (x <= -1)
# links: A(i) on link i-1->i ; reaches place i. B(i) on link i+1 -> i, reaches place i. After tick, amounts arrive at places.
# Kd conjugates amounts that reach a place of the stretch (arrived amounts live at the place they reach).
def Kd(A, B): return np.where(ins, np.conj(A), A), np.where(ins, np.conj(B), B)
# phi_t = Kd psi_t. Evolution of phi: phi' = Kd(step_mirror(Kd phi)) ; with step_mirror = Ks S Kd (proven in MirrorFourLinks). Check numerically that phi' equals plain step then conj at edge-crossing links (E).
# edge links: arrivals at places in the stretch from outside the stretch (A at x=-w from x=-w-1; B at x=-1... B arriving at x=-1 comes from x=0 outside) and arrivals at places outside from stretch (A at x=0 from -1; B at x=-w-1 from -w)
edgeA = np.zeros(n, bool); edgeB = np.zeros(n, bool)
edgeA[np.where(x == -w)[0][0]] = True; edgeA[np.where(x == 0)[0][0]] = True
edgeB[np.where(x == -1)[0][0]] = True; edgeB[np.where(x == -w - 1)[0][0]] = True
maxd = 0; maxo = 0
Ph = Kd(A, B)
for t in range(700):
    A, B = tick(A, B, f)
    a2, b2 = tick(Ph[0], Ph[1], plain); a2 = np.where(edgeA, np.conj(a2), a2); b2 = np.where(edgeB, np.conj(b2), b2); Ph = (a2, b2)
    Kp = Kd(A, B); maxd = max(maxd, float(abs(dens(A, B) - dens(*Ph)).max())); maxo = max(maxo, float(abs(Kp[0] - Ph[0]).max() + abs(Kp[1] - Ph[1]).max()))
res['relabel_test'] = {'max_density_difference_over_700_ticks': maxd, 'max_amount_difference_Kd_psi_vs_phi': maxo}
print('\nrelabel test: densities direct mirrored vs plain-with-edge-conjugation:', maxd, ' amounts (phi=Kd psi):', maxo)

# rest packets of width 4 close to the stretch (d = 12): the earlier d = 40 left most of them unreached
print('\nrest, sigma 4, d 12:')
rest = {}
for th in (0.1, 0.3, 0.8):
    for w in (0, 1, 2, 5, 20):
        o, rec = run(th, w, 4, 0, 12, Tmax=1500); rest[f'th{th}_w{w}'] = o
        if 'at_2T' in o:
            a = o['at_2T']; b = o['best_overlap']; print(f" th {th} w {w:2d}: T {o['T_half_reflected']:4d}, overlap@2T {a['overlap']:.3f}, bc {a['bc_density']:.3f}, width@2T {a['width']:.1f}; best overlap {b['overlap']:.3f} (t {b['t']}, F {b['F']:.2f})")
        else: print(f" th {th} w {w:2d}: F_end {o['F_end']:.2f}, no half-reflection in 1500")
res['rest_sigma4_d12'] = rest

# contrast: mirrored rule with no edge and no wall. Spread a packet under the plain rule t1 ticks, then
# (i) switch the rule to -theta (no reversal); (ii) apply R then -theta; (iii) apply C then plain; (iv) apply R then plain.
con = {}
print('\ncontrast (whole ring, no edges), sigma 4 rest start, t1 = 100 then 100 more:')
for th in (0.1, 0.3, 0.8):
    A0, B0, v = packet(th, 4, 0, 0); A, B = A0.copy(), B0.copy(); f = np.full(n, th)
    for t in range(100): A, B = tick(A, B, f)
    w1 = width(A, B)[0]; Ca, Cb = Crev(A0, B0); ref = np.concatenate([Ca, Cb]); out = {'width_start': width(A0, B0)[0], 'width_t1': w1}
    for name, st, rule in (('mirrored_rule_only', (A, B), -f), ('R_then_mirrored', Rrev(A, B), -f), ('C_then_plain', Crev(A, B), f), ('R_then_plain', Rrev(A, B), f), ('plain_continues', (A, B), f)):
        a, b = st
        for t in range(100): a, b = tick(a, b, rule)
        out[name] = {'overlap_with_C_psi0': float(ov(ref, np.concatenate([a, b]))), 'width': width(a, b)[0], 'bc_density': float(np.sqrt(dens(a, b) * dens(Ca, Cb)).sum())}
    con[f'th{th}'] = out; print(f" th {th}: width {out['width_start']:.1f} -> {w1:.1f}; " + '; '.join(f"{k}: ov {out[k]['overlap_with_C_psi0']:.3f} width {out[k]['width']:.1f}" for k in ('plain_continues', 'mirrored_rule_only', 'R_then_mirrored', 'C_then_plain', 'R_then_plain')))
res['contrast_no_edges'] = con
json.dump(res, open(OUT + 'results.json', 'w'), indent=1)
