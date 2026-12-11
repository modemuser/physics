"""Run 1245: the wall is the tape. A rebuild of the holon runs 526, 527, 537-541 from the
notebook's words alone (their code is not in the repo). numpy only. One round, no tuning.

State: a 32-number code (bits after the wall), 216 hidden numbers in 18 layers of 12 (a chain,
only layer 1 touches the code), a world ring of 16 cells.
One tick: (1) turn all 248 by one fixed exact turn (series, 14 terms); (2) the wall snaps the
code to bits and puts the residue on the tape (omega entry); (3) exchange: a turn between one
hidden number and one world cell; (4) spreading on the ring (reversible neighbour turns); (5) the sun resets world cell 0,
the old value goes on the tape (omega entry); (6) on a write tick: the hidden numbers turn by a
small turn set by the new word, the old word goes on the tape (alpha entry), the code is
overwritten by the new word.
"""
import numpy as np, json, time, sys
t_start = time.time()
OUT = '<local-path>'
NC, NH, LAY, WC = 32, 216, 12, 16
NL = NH // LAY
N = NC + NH
TOT, NEEDLE = 800, 191
rng = np.random.default_rng(1245)

# ---- the fixed turn K (antisymmetric), chain: code - layer1 - layer2 - ... - layer18
K = np.zeros((N, N))
def idx(l):  # layer l = 0..17
    return np.arange(NC + l * LAY, NC + (l + 1) * LAY)
B = rng.normal(size=(NC, LAY)) * 1.5
K[np.ix_(np.arange(NC), idx(0))] = B; K[np.ix_(idx(0), np.arange(NC))] = -B.T
for l in range(NL - 1):
    B = rng.normal(size=(LAY, LAY))
    K[np.ix_(idx(l), idx(l + 1))] = B; K[np.ix_(idx(l + 1), idx(l))] = -B.T
for l in range(NL):
    S = rng.normal(size=(LAY, LAY)) * 0.5
    K[np.ix_(idx(l), idx(l))] = S - S.T
K *= 0.35 / np.linalg.norm(K, 2)
def series(M, terms=14, sign=1.0):
    out = np.eye(M.shape[0]); term = np.eye(M.shape[0])
    for k in range(1, terms):
        term = term @ (sign * M) / k; out = out + term
    return out
R = series(K); Rinv = series(K, sign=-1.0)
turn_inverse_err = np.abs(R @ Rinv - np.eye(N)).max()

# ---- write turn: block diagonal inside the layers, set by the new word
BB = rng.normal(size=(NC, NL, LAY, LAY)); BB = BB - BB.transpose(0, 1, 3, 2)
_w = rng.choice([-1.0, 1.0], NC)
_G = np.einsum('b,blij->lij', _w, BB)
GSCALE = 0.01 / max(np.linalg.norm(_G[l], 2) for l in range(NL))   # put in: spectral size 0.01 per layer
_cache = {}
def write_turn(word, inverse):
    key = word.tobytes()
    if key not in _cache:
        G = GSCALE * np.einsum('b,blij->lij', word, BB)
        E = np.broadcast_to(np.eye(LAY), G.shape).copy(); Ei = E.copy(); term = E.copy(); termi = E.copy()
        for k in range(1, 14):
            term = np.einsum('lij,ljk->lik', term, G) / k; E = E + term
            termi = np.einsum('lij,ljk->lik', termi, -G) / k; Ei = Ei + termi
        _cache[key] = (E, Ei)
    E, Ei = _cache[key]
    return Ei if inverse else E
def apply_blocks(E, h):  # h (216, n)
    n = h.shape[1]
    return np.einsum('lij,ljn->lin', E, h.reshape(NL, LAY, n)).reshape(NH, n)

# ---- world
THETA, J0, WCELL = 0.1, NC, 8
PHI = 0.4   # spreading on the ring as reversible neighbour turns: even pairs then odd pairs
def _pair_turn(offset):
    M = np.eye(WC)
    for i in range(offset, WC, 2):
        j = (i + 1) % WC
        M[i, i] = M[j, j] = np.cos(PHI); M[i, j] = -np.sin(PHI); M[j, i] = np.sin(PHI)
    return M
Mw = _pair_turn(1) @ _pair_turn(0)
Mwinv = Mw.T
def sun(t): return 1.0 + np.sin(2 * np.pi * t / 400.0)

# ---- schedule of writes (the amygdala writes about 30% of ticks)
rw = np.random.default_rng(7)
mask = rw.random(TOT) < 0.30; mask[NEEDLE] = True
words = rw.choice([-1.0, 1.0], size=(TOT, NC))
writes_A = {t: words[t] for t in range(TOT) if mask[t]}
writes_B = {t: w for t, w in writes_A.items() if t != NEEDLE}

def forward(X, Wd, t0, t1, writes, traj=False):
    X = X.copy(); Wd = Wd.copy(); n = X.shape[1]
    nt = t1 - t0
    tr = {'r': np.zeros((nt, NC, n)), 's': np.zeros((nt, n)), 'a': {}}
    XS, WS = [], []
    for t in range(t0, t1):
        X = R @ X
        c = X[:NC]; s = np.where(c >= 0, 1.0, -1.0)
        tr['r'][t - t0] = c - s; X[:NC] = s
        h = X[J0:J0 + 1].copy(); w = Wd[WCELL:WCELL + 1].copy()
        X[J0:J0 + 1] = np.cos(THETA) * h - np.sin(THETA) * w
        Wd[WCELL:WCELL + 1] = np.sin(THETA) * h + np.cos(THETA) * w
        Wd = Mw @ Wd
        tr['s'][t - t0] = Wd[0]; Wd[0] = sun(t)
        if t in writes:
            wd = writes[t]
            X[NC:] = apply_blocks(write_turn(wd, False), X[NC:])
            tr['a'][t] = X[:NC].copy(); X[:NC] = wd[:, None]
        if traj: XS.append(X.copy()); WS.append(Wd.copy())
    return (X, Wd, tr, XS, WS) if traj else (X, Wd, tr)

def reverse(X, Wd, tr, t0, t1, writes, use_r=True, use_s=True, use_a=True):
    X = X.copy(); Wd = Wd.copy()
    for t in range(t1 - 1, t0 - 1, -1):
        if t in writes:
            wd = writes[t]
            X[NC:] = apply_blocks(write_turn(wd, True), X[NC:])
            X[:NC] = tr['a'][t] if use_a else 0.0
        Wd[0] = tr['s'][t - t0] if use_s else 0.0
        Wd = Mwinv @ Wd
        h = X[J0:J0 + 1].copy(); w = Wd[WCELL:WCELL + 1].copy()
        X[J0:J0 + 1] = np.cos(THETA) * h + np.sin(THETA) * w
        Wd[WCELL:WCELL + 1] = -np.sin(THETA) * h + np.cos(THETA) * w
        X[:NC] = X[:NC] + (tr['r'][t - t0] if use_r else 0.0)
        X = Rinv @ X
    return X, Wd

nrm = np.linalg.norm
def cos(a, b):
    d = nrm(a) * nrm(b); return float(a @ b / d) if d > 0 else 0.0
L = []   # the log
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); sys.stdout.flush(); L.append(s)
TABLE = []
def row(what, notebook, rebuilt, held=''):
    TABLE.append({'what': what, 'notebook': notebook, 'rebuilt': rebuilt, 'held': held})

log(f'run 1245: rebuild of holon runs 526-541.  turn inverse error {turn_inverse_err:.1e}, write-turn scale {GSCALE:.3g}')
log(f'writes in {TOT} ticks: {len(writes_A)} (needle at tick {NEEDLE})')

# ================= run 526: the tape, backwards
X0 = np.concatenate([rng.choice([-1.0, 1.0], NC), rng.normal(size=NH) * 0.3])[:, None]
W0 = np.zeros((WC, 1))
XT, WT, tape, XS, WS = forward(X0, W0, 0, TOT, writes_A, traj=True)
log(f'run 526 forward {TOT} ticks: |hidden| end {nrm(XT[NC:]):.3f}, world max {np.abs(WT).max():.3f}, '
    f'tape: omega entries {tape["r"].size + tape["s"].size}, alpha entries {len(tape["a"])} words')
Xb, Wb = reverse(XT, WT, tape, 0, TOT, writes_A)
e_bb = nrm(Xb - X0); e_w = nrm(Wb - W0)
log(f'  back to the start WITH the tape: brain-body error {e_bb:.2e}, world error {e_w:.2e}, max single place {max(np.abs(Xb-X0).max(), np.abs(Wb-W0).max()):.2e}')
zero = {'r': np.zeros_like(tape['r']), 's': np.zeros_like(tape['s']), 'a': {t: np.zeros_like(v) for t, v in tape['a'].items()}}
Xe, We = reverse(XT, WT, zero, 0, TOT, writes_A)
e_bb0 = nrm(Xe - X0); e_w0 = nrm(We - W0)
log(f'  back WITH THE TAPE ERASED (all entries zero): brain-body error {e_bb0:.2f}, world error {e_w0:.2f}')
row('526 back to start with tape, brain-body', '7e-14', f'{e_bb:.1e}', 'yes' if e_bb < 1e-10 else 'no')
row('526 back to start with tape, world', '8e-15', f'{e_w:.1e}', 'yes' if e_w < 1e-10 else 'no')
row('526 tape erased, brain-body error', '5.6', f'{e_bb0:.2f}', 'order of magnitude' if 0.5 < e_bb0 < 60 else 'no')
row('526 tape erased, world error', '35.8', f'{e_w0:.2f}', 'order of magnitude' if 3 < e_w0 < 360 else 'no')
# every 100 ticks along the way (single places, not only the end)
dev = 0.0
for n in range(100, TOT + 1, 100):
    Xn, Wn = (XS[n - 1], WS[n - 1])
    Xr, Wr = reverse(Xn, Wn, tape, 0, n, writes_A)
    dev = max(dev, nrm(Xr - X0), nrm(Wr - W0))
log(f'  check (a): from the pair (state, tape) after n = 100,200,...,800 ticks the start is replayed to worst error {dev:.2e}')
CHK = {}
CHK['a'] = f'(state, tape) after n=100..800 steps replays to the start, worst error {dev:.1e} (n=800: brain-body {e_bb:.1e}, world {e_w:.1e}); the state alone is not enough, see b'

# (b) the state alone
lines_b = [f'tape erased: back-run misses the start by {e_bb0:.2f} (brain-body) and {e_w0:.2f} (world); the start itself has size {nrm(X0):.2f} and {nrm(W0):.2f}']
base_end = XT, WT
def end_of(Xs, Ws):
    x, w, _ = forward(Xs, Ws, 0, TOT, writes_A); return x, w
for name, mod in [('world start different by 1', 'w'), ('hidden start different by 1', 'h'), ('first code word different (16 bits flipped)', 'c')]:
    Xs, Ws = X0.copy(), W0.copy()
    if mod == 'w': v = rng.normal(size=(WC, 1)); Ws = Ws + v / nrm(v)
    if mod == 'h': v = rng.normal(size=(NH, 1)); Xs[NC:] += v / nrm(v)
    if mod == 'c': Xs[:NC][rng.permutation(NC)[:16]] *= -1
    d0 = np.sqrt(nrm(Xs - X0) ** 2 + nrm(Ws - W0) ** 2)
    xe, we = end_of(Xs, Ws)
    d1 = np.sqrt(nrm(xe - XT) ** 2 + nrm(we - WT) ** 2)
    lines_b.append(f'{name}: start apart {d0:.3f}, end states apart {d1:.2e} (same writes), so the end state alone cannot tell these starts' if d1 < 1e-3 * d0 else f'{name}: start apart {d0:.3f}, end states apart {d1:.2e}')
for s in lines_b: log('  check (b): ' + s)
CHK['b'] = ' | '.join(lines_b)

# (c2) the start from partial tapes
res_c2 = {}
for nm, kw in [('both', {}), ('alpha only', dict(use_r=False, use_s=False)), ('omega only', dict(use_a=False)), ('neither', dict(use_r=False, use_s=False, use_a=False))]:
    xr, wr = reverse(XT, WT, tape, 0, TOT, writes_A, **kw)
    res_c2[nm] = (nrm(xr - X0), nrm(wr - W0))
log('  check (c, replay form): start error of the back-run by tape used: ' + '; '.join(f'{k}: {v[0]:.2e} / {v[1]:.2e}' for k, v in res_c2.items()))

# ================= trajectories with and without the needle (527, 537...)
XA, WA, tapeA, XSA, WSA = forward(X0, W0, 0, TOT, writes_A, traj=True)
XB, WB, tapeB, XSB, WSB = forward(X0, W0, 0, TOT, writes_B, traj=True)
dX = XSA[NEEDLE] - XSB[NEEDLE]; dW = WSA[NEEDLE] - WSB[NEEDLE]
dc, dh = dX[:NC, 0], dX[NC:, 0]
log(f'needle at tick {NEEDLE}: size {nrm(dX):.3f}; code part {nrm(dc):.3f} ({100*(nrm(dc)/nrm(dX))**2:.2f}% of the square, {100*nrm(dc)/nrm(dX):.2f}% of the size), hidden part {nrm(dh):.4f}; world {nrm(dW):.1e}')
row('537 needle in the 32-bit code at the moment', '99.7% in code, 0.3% hidden', f'{100*nrm(dc)/nrm(dX):.2f}% in code (size), hidden fixed by the write-turn size I put in', 'put in, not a result')
log('run 527 healing (difference between history with and without the needle):')
heal = {}
for k in (0, 5, 50, 200):
    t = NEEDLE + k
    bits = int((XSA[t][:NC] != XSB[t][:NC]).sum())
    dh_ = nrm(XSA[t][NC:] - XSB[t][NC:]) / nrm(dX); dw_ = nrm(WSA[t] - WSB[t]) / nrm(dX)
    heal[k] = (bits, dh_, dw_)
    log(f'  {k:3d} ticks after: code bits differing {bits}, hidden {dh_:.3f}, world {dw_:.4f} (of needle size)')
row('527 word heals within 5 ticks (bits differing at 5, 50, 200 ticks)', '0, 0, 0 (15 at tick 0)', f'{heal[5][0]}, {heal[50][0]}, {heal[200][0]} ({heal[0][0]} at tick 0)', 'yes' if heal[5][0] == 0 and heal[50][0] == 0 else 'partly')
row('527 world difference at 5, 50, 200 ticks', '0.010, 0.020, 0.059 (units of its own)', f'{heal[5][2]:.4f}, {heal[50][2]:.4f}, {heal[200][2]:.4f} of needle size', 'compare shape only')
row('527 the heat scar stays (hidden difference 5 -> 200 ticks)', 'stays and spreads (mixing 0.71 -> 0.66)', f'{heal[5][1]:.3f} -> {heal[200][1]:.3f} of needle size', 'yes' if heal[200][1] > 0.5 * heal[5][1] else 'no')

# ---- the lens: response of the heat entries to each hidden direction (small perturbation, exact since affine)
T_END = 400
t0 = NEEDLE + 1
nrun = NH + 2
Xl = np.tile(XSB[NEEDLE], (1, nrun)); Wl = np.tile(WSB[NEEDLE], (1, nrun))
EPS = 0.05
for j in range(NH): Xl[NC + j, 1 + j] += EPS
Xl[:NC, NH + 1] = XSA[NEEDLE][:NC, 0]          # last column: the code displacement only (what the alpha eye gives)
XlE, WlE, trl = forward(Xl, Wl, t0, t0 + T_END, writes_B)   # later writes are the same in both histories
# no sign flips: the code is the same bits in every column except the last
bits_same = all(np.array_equal(XlE[:NC, 0], XlE[:NC, j]) for j in range(1, NH + 1))
def heat(tr, col):  # entries ordered by tick: 32 residues then the sun's old value
    return np.concatenate([tr['r'][:, :, col], tr['s'][:, col][:, None]], axis=1)   # (T, 33)
H0 = heat(trl, 0)
Hmat = np.stack([((heat(trl, 1 + j) - H0) / EPS).reshape(-1) for j in range(NH)], axis=1)   # (T*33, 216)
heat_c = (heat(trl, NH + 1) - H0).reshape(-1)       # response to the known code displacement alone
heat_true = (np.concatenate([tapeA['r'][t0:t0 + T_END, :, 0], tapeA['s'][t0:t0 + T_END, 0][:, None]], axis=1)
             - np.concatenate([tapeB['r'][t0:t0 + T_END, :, 0], tapeB['s'][t0:t0 + T_END, 0][:, None]], axis=1)).reshape(-1)
hid_signal = Hmat @ dh
resid = heat_true - heat_c - hid_signal
log(f'run 538 linearity: lens prediction of the hidden part vs measured residual of the tape: match {cos(hid_signal, heat_true-heat_c):.6f}, size ratio {nrm(hid_signal)/nrm(heat_true-heat_c):.6f}; mismatch {nrm(resid)/nrm(heat_true-heat_c):.1e}; same code bits in all lens columns: {bits_same}')
row('538 linearity: lens predicts needle tape signal', 'match 1.000, size ratio 1.000, no sign flips', f'match {cos(hid_signal, heat_true-heat_c):.4f}, ratio {nrm(hid_signal)/nrm(heat_true-heat_c):.4f}, no flips: {bits_same}', 'yes' if bits_same and abs(nrm(hid_signal)/nrm(heat_true-heat_c) - 1) < 1e-3 else 'no')
log(f'  heat signal of the needle: rms per entry {np.sqrt(np.mean(heat_true**2)):.2e}; heat entries themselves rms {np.sqrt(np.mean(heat(trl,0)**2)):.2e}')

def sel(T):  # rows of the first T ticks
    return slice(0, T * 33)
def reading(T, hv, mode):
    hh = heat_true if hv is None else hv
    if mode == 'alpha':
        return dc.copy(), np.zeros(NH)
    A = Hmat[sel(T)]
    if mode == 'omega':
        return np.zeros(NC), np.linalg.lstsq(A, hh[sel(T)], rcond=None)[0]
    return dc.copy(), np.linalg.lstsq(A, (hh - heat_c)[sel(T)], rcond=None)[0]
def score(chat, hhat):
    v = np.concatenate([chat, hhat]); tru = np.concatenate([dc, dh])
    return cos(v, tru), nrm(v - tru) / nrm(tru), cos(hhat, dh)
log('run 537 (80 ticks of tape):')
sc = {}
for mode in ('alpha', 'omega', 'both'):
    sc[mode] = score(*reading(80, None, mode))
    log(f'  {mode:6s} eye: match with true needle {sc[mode][0]:.4f}, error {sc[mode][1]:.3f}, hidden-part match {sc[mode][2]:.3f}')
row('537 alpha eye only: match / error', '0.9984 / 0.056', f'{sc["alpha"][0]:.4f} / {sc["alpha"][1]:.3f}', 'compare')
row('537 omega eye only: match / error', '0.019 / 1.00', f'{sc["omega"][0]:.3f} / {sc["omega"][1]:.2f}', 'compare')
row('537 both eyes: match / error', '0.9991 / 0.042', f'{sc["both"][0]:.4f} / {sc["both"][1]:.3f}', 'compare')
row('537 both eyes beat one eye', 'yes (0.042 < 0.056), not to zero', f'both {sc["both"][1]:.3f} vs alpha {sc["alpha"][1]:.3f}', 'yes' if sc['both'][1] < sc['alpha'][1] else 'no')
f20 = nrm(hid_signal[:20 * 33]) / nrm(hid_signal[:80 * 33])
log(f'  smear: the hidden part\'s heat signal in the first 20 of 80 ticks is {100*f20:.1f}% of its size over 80 ticks')
row('537 smear: needle heat signal in first 20 ticks (of 80)', '3%', f'{100*f20:.1f}%', 'compare')
log('run 539 (both eyes, longer tape):')
nb539 = {}
for T in (20, 80, 200, 400):
    s_ = score(*reading(T, None, 'both')); sv = np.linalg.svd(Hmat[sel(T)], compute_uv=False)
    rank = int((sv > sv[0] * 1e-12).sum())
    nb539[T] = s_
    log(f'  {T:3d} ticks: hidden-part match {s_[2]:.4f}, whole-needle error {s_[1]:.2e}; lens singular values weakest/strongest {sv[-1]/sv[0]:.1e}, numerical rank {rank} of {NH}')
for T, a, b in ((20, '0.26', '0.055'), (80, '0.66', '0.042'), (200, '0.963', '0.015'), (400, '1.0000', '0.00000')):
    row(f'539 {T} ticks of tape: hidden match / needle error', f'{a} / {b}', f'{nb539[T][2]:.4f} / {nb539[T][1]:.1e}', 'compare')
row('539 400 ticks returns the needle exactly', 'error 0.00000', f'error {nb539[400][1]:.1e}', 'yes' if nb539[400][1] < 1e-3 else 'no')
log('(the numerical ranks above also answer "do all 216 hidden directions show up in the heat within 80 ticks": see the 80-tick line)')

# ---- run 540: erase
Xrec = XSA[NEEDLE][:, [0]].copy(); Wrec = WSA[NEEDLE].copy()      # state recorded at the needle tick
# also really rewind with the tape from the end of the day to the needle tick, as run 526 says is possible
endA = XSA[t0 + T_END - 1]; endWA = WSA[t0 + T_END - 1]
Xback, Wback = reverse(endA, endWA, {'r': tapeA['r'][t0:], 's': tapeA['s'][t0:], 'a': tapeA['a']}, t0, t0 + T_END, writes_A)
rew = np.sqrt(nrm(Xback - Xrec) ** 2 + nrm(Wback - Wrec) ** 2)
log(f'rewind by the tape from tick {t0+T_END-1} to the needle tick: differs from the recorded state by {rew:.1e}')
XBend = XSB[t0 + T_END - 1]; WBend = WSB[t0 + T_END - 1]
heatB = np.concatenate([tapeB['r'][t0:t0 + T_END, :, 0], tapeB['s'][t0:t0 + T_END, 0][:, None]], axis=1)
aB = {t: v[:, 0] for t, v in tapeB['a'].items() if t0 <= t < t0 + T_END}
nsz = nrm(dX); hsig = nrm(heat_true)
def erase(chat, hhat):
    Xe_ = Xrec.copy(); Xe_[:NC, 0] -= chat; Xe_[NC:, 0] -= hhat
    xe, we, tre = forward(Xe_, Wrec, t0, t0 + T_END, writes_A)
    ht = np.concatenate([tre['r'][:, :, 0], tre['s'][:, 0][:, None]], axis=1)
    bits = sum(int((tre['a'][t][:, 0] != aB[t]).sum()) for t in aB)
    return nrm(xe - XBend) / nsz, nrm(we - WBend) / nsz, bits, nrm((ht - heatB).reshape(-1)) / hsig
log('run 540 erase (rewind to the needle, subtract the picture, replay 400 ticks; off = size of difference to the needle-free history, in needle size):')
er = {}
for nm, (ch, hh) in [('nothing', (np.zeros(NC), np.zeros(NH))), ('alpha eye only', reading(T_END, None, 'alpha')),
                     ('both eyes', reading(T_END, None, 'both')), ('true needle', (dc, dh))]:
    er[nm] = erase(ch, hh)
    log(f'  {nm:15s}: holon off {er[nm][0]:.2e}, world off {er[nm][1]:.2e}, readable bits differing {er[nm][2]}, heat tape off {er[nm][3]:.2e}')
row('540 nothing: holon off / world off', '0.09 / 0.066', f'{er["nothing"][0]:.3f} / {er["nothing"][1]:.3f}', 'compare')
row('540 alpha eye only: holon / world / heat tape', '0.053 / 0.040 / 0.61', f'{er["alpha eye only"][0]:.3f} / {er["alpha eye only"][1]:.3f} / {er["alpha eye only"][3]:.3f}', 'compare')
row('540 both eyes: holon / world / heat tape', '2.5e-8 / 8e-10 / 4.5e-9', f'{er["both eyes"][0]:.1e} / {er["both eyes"][1]:.1e} / {er["both eyes"][3]:.1e}', 'gone' if er['both eyes'][0] < 1e-3 else 'no')
row('540 both eyes: readable bits differing', '0', str(er['both eyes'][2]), 'yes' if er['both eyes'][2] == 0 else 'no')
row('540 true needle (control): holon / world / heat tape', '1e-15 / 3e-15 / 5e-12', f'{er["true needle"][0]:.0e} / {er["true needle"][1]:.0e} / {er["true needle"][3]:.0e}', 'yes' if er['true needle'][0] < 1e-9 else 'no')
row('540 the rewind to the needle tick by the tape', 'reaches it to 1e-14 (run 526)', f'{rew:.1e}', 'yes' if rew < 1e-9 else 'no')

# ---- run 541: noise on the heat entries
log('run 541 (noise on the heat entries, fraction of the needle\'s own heat signal per entry; alpha bits clean):')
rn = np.random.default_rng(541)
sig = np.sqrt(np.mean(heat_true ** 2))
nb541 = {}
for f in (0, 0.01, 0.1, 1, 10):
    hv = heat_true + f * sig * rn.normal(size=heat_true.shape)
    ch, hh = reading(T_END, hv, 'both')
    s_ = score(ch, hh); e_ = erase(ch, hh)
    nb541[f] = (s_[2], e_[0], e_[3])
    log(f'  noise {f:5}: hidden match {s_[2]:.3f}, holon off after erasing {e_[0]:.3g}, heat tape scar {e_[3]:.3g}')
for f, a, b, c in ((0, '1.000', '2.5e-8', '4.5e-9'), (0.01, '0.986', '0.010', '0.0013'), (0.1, '0.56', '0.085', '0.013'), (1, '0.04', '0.85', '0.13'), (10, '0.05', '11', '1.3')):
    v = nb541[f]
    row(f'541 noise {f}x: hidden match / holon off / scar', f'{a} / {b} / {c}', f'{v[0]:.3f} / {v[1]:.3g} / {v[2]:.3g}', 'compare')
row('541 it breaks with noise (erase no longer clean at 1x)', 'holon off 0.85 at 1x', f'holon off {nb541[1][1]:.3g} at 1x', 'yes' if nb541[1][1] > 0.1 else 'no')

# ---- check (c): the needle from alpha alone, omega alone, both (the lens form)
cc = {m: score(*reading(T_END, None, m)) for m in ('alpha', 'omega', 'both')}
log(f'  check (c, lens form, 400 ticks): needle error alpha only {cc["alpha"][1]:.3f} (hidden match {cc["alpha"][2]:.2f}), omega only {cc["omega"][1]:.3f} (hidden match {cc["omega"][2]:.2f}), both {cc["both"][1]:.1e} (hidden match {cc["both"][2]:.4f})')
CHK['c'] = (f'what was put in (the needle), 400 ticks of tape: alpha entries alone error {cc["alpha"][1]:.3f}, omega (heat) entries alone error {cc["omega"][1]:.3f}, both {cc["both"][1]:.1e}; '
            f'and the back-run to the start: both {res_c2["both"][0]:.1e}, alpha only {res_c2["alpha only"][0]:.2f}, omega only {res_c2["omega only"][0]:.2f}, neither {res_c2["neither"][0]:.2f} (brain-body error)')
log('  check (c, replay form): ' + CHK['c'])

log(f'done in {time.time()-t_start:.0f} s')
open(OUT + 'log.txt', 'w').write('\n'.join(L) + '\n')
json.dump({'table': TABLE, 'checks': CHK}, open(OUT + 'results.json', 'w'), indent=1)
