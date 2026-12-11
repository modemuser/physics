"""Run 1317: what a falling body writes per energy, against the horizon's mass. See lab_notes.md.
Run 1286's line and rule H (th = theta N). One round."""
import numpy as np, json, sys, itertools
from multiprocessing import Pool
OUT = '<local-path>'
X = 1500
x = np.arange(-X, X + 1).astype(float); r = np.maximum(np.abs(x), 1.0)
DELTAS = (0.5, 0.25, 0.1, 0.03, 0.0)

def field(RH):
    u = RH / r; return u, (1 - u) / (1 + u)

def packet(R0, w):
    A = np.exp(-(x - R0) ** 2 / (4 * w * w)).astype(complex); B = A.copy()
    n = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); return A / n, B / n

def one(args):
    RH, theta, hfac, w = args
    R0 = float(round(hfac * RH)); u, N = field(RH); th = theta * N
    c, s = np.cos(th), np.sin(th); inside = np.abs(x) < RH
    i0 = int(np.where(x == R0)[0][0]); N0 = N[i0]
    slope_w = ((1 + u[i0]) / (1 + u)) ** 2   # r2 weight: dth/du over its value at the start (H)
    A, B = packet(R0, w)
    # energy at the start: |arg <psi|U|psi>|
    A1 = np.roll(c * A - 1j * s * B, 1); B1 = np.roll(-1j * s * A + c * B, -1)
    E_c = abs(np.angle((np.conj(A) * A1 + np.conj(B) * B1).sum()))
    Tmax = 14000
    mid = np.zeros(Tmax); W = np.zeros(Tmax); W2 = np.zeros(Tmax); Wp = np.zeros(Tmax); Wn = np.zeros(Tmax)
    pos = np.zeros(len(x)); neg = np.zeros(len(x)); wholeP = np.zeros(Tmax); wholeN = np.zeros(Tmax); wholeNet = np.zeros(Tmax)
    tout = None; tin = None; T = Tmax; kturn = None
    for t in range(Tmax):
        e = abs(A) ** 2 + abs(B) ** 2; tot = e.sum(); mid[t] = (e * x).sum() / tot
        wr = 2 * (np.conj(A) * B).real
        W[t] = wr.sum(); W2[t] = (wr * slope_w).sum(); Wp[t] = wr[wr > 0].sum(); Wn[t] = wr[wr < 0].sum()
        pos += np.maximum(wr, 0); neg += np.maximum(-wr, 0)
        wholeP[t] = np.floor(pos).sum(); wholeN[t] = np.floor(neg).sum(); wholeNet[t] = np.floor(pos - neg).sum()
        if tin is None and mid[t] <= RH: tin = t
        if tin is not None and tout is None and t > tin and mid[t] > RH: tout = t
        if tout is not None and t > tout + 600: T = t + 1; break
        A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B
        A = np.roll(A2, 1); B = np.roll(B2, -1)
    mid = mid[:T]; kturn = int(np.argmin(mid))
    cW = np.cumsum(W[:T]); cW2 = np.cumsum(W2[:T])
    def at(t): return float(cW[t]) if t is not None else None
    res = {'RH': RH, 'M': 2 * RH, 'theta': theta, 'x0': R0, 'hfac': hfac, 'width': w, 'N0': float(N0), 'E_a': theta, 'E_b': float(theta * N0), 'E_c': float(E_c),
           'tin': tin, 'tturn': kturn, 'tout': tout, 'T': T, 'turn_place': float(mid[kturn]), 'W_to_tin': at(tin), 'W2_to_tin': float(cW2[tin]) if tin else None,
           'W_to_turn': at(kturn), 'W_to_tout': at(tout), 'W_end': float(cW[-1]),
           'whole_to_tin': [float(wholeP[tin]), float(wholeN[tin]), float(wholeNet[tin])] if tin else None,
           'whole_end': [float(wholeP[T - 1]), float(wholeN[T - 1]), float(wholeNet[T - 1])],
           'pos_to_tin': float(Wp[:tin].sum()) if tin else None, 'neg_to_tin': float(Wn[:tin].sum()) if tin else None,
           'W_inside_taken': float(W[tin:tout].sum()) if (tin and tout) else None, 'cuts': {}}
    for d in DELTAS:
        k = next((t for t in range(T) if mid[t] <= RH * (1 + d)), None)
        res['cuts'][str(d)] = {'tick': k, 'W': at(k)}
    # hand law (P1): integral N/sqrt(N0^2-N^2) dx from RH to x0 (finite, N between 0 and N0)
    xs = np.linspace(RH, R0, 400001); uu = RH / xs; NN = (1 - uu) / (1 + uu)
    f = NN / np.sqrt(np.maximum(N0 ** 2 - NN ** 2, 1e-300)); f[-1] = f[-2]
    # time integral with the singular endpoint at x0 handled by substitution: use midpoints
    xm = 0.5 * (xs[1:] + xs[:-1]); um = RH / xm; Nm = (1 - um) / (1 + um)
    res['hand_W_in'] = float(np.sum(Nm / np.sqrt(np.maximum(N0 ** 2 - Nm ** 2, 1e-300)) * np.diff(xs)))
    res['hand_t_in'] = float(np.sum(N0 / np.sqrt(np.maximum(N0 ** 2 - Nm ** 2, 1e-300)) * 0 + 1 / np.sqrt(np.maximum(1 - (Nm / N0) ** 2, 1e-300)) * np.diff(xs)))
    res['squares_kept'] = float(abs(tot - 1))
    return res

if __name__ == '__main__':
    # kappa and M from the field itself
    out = {'put_in': 'w = 2Re(conj A B) a place a tick (WAL-085); rule H th = theta N; M = 2 RH read off the far field; mark r1 = w (H has one slope sign)'}
    fk = {}
    for RH in (150, 225, 300, 450):
        u, N = field(RH); i = int(np.where(x == RH)[0][0])
        # far field: -r (N-1) at large r (areal radius ~ r at large r)
        far = float(-(x[-1]) * (N[-1] - 1)); far2 = float(-(x[-300]) * (N[-300] - 1))
        dNdx = (N[i + 1] - N[i - 1]) / 2.0; ruler = (1 + u[i]) ** 2    # proper length per place at the horizon
        kappa = dNdx / ruler
        fk[str(RH)] = {'M_far_field_x_at_1500': far, 'M_far_field_x_at_1200': far2, 'M_from_2RH': 2 * RH, 'kappa_from_field': float(kappa), 'one_over_4M_with_M_2RH': 1 / (8.0 * RH), 'two_pi_over_kappa': float(2 * np.pi / kappa), 'eight_pi_M': 16 * np.pi * RH}
    out['field'] = fk; print(json.dumps(fk, indent=1))
    cases = [(RH, th, h, 30.0) for RH in (150, 225, 300, 450) for th in (0.1, 0.2, 0.4, 0.8) for h in (1.5, 2.0, 3.0) if h * RH <= X - 120]
    cases += [(300, 0.4, 2.0, w) for w in (15.0, 60.0)]
    with Pool(8) as p: res = p.map(one, cases)
    out['runs'] = res
    json.dump(out, open(OUT + 'results.json', 'w'), indent=1)
    f = lambda v: 'None' if v is None else f'{v:.1f}'
    print('RH theta h w | tin tturn tout | W_in W_turn W_out W_end | hand | E_b W/E_b 16piRH')
    for q in res:
        print(q['RH'], q['theta'], q['hfac'], q['width'], '|', q['tin'], q['tturn'], q['tout'], '|', f(q['W_to_tin']), f(q['W_to_turn']), f(q['W_to_tout']), f(q['W_end']), '| hand', f(q['hand_W_in']), '| Eb', round(q['E_b'], 4), 'W/Eb', None if q['W_to_tin'] is None else round(q['W_to_tin'] / q['E_b']), '16piRH', round(16 * np.pi * q['RH']))
