"""The nuclear chart of paper/note.tex: deuterons A/2 across, lone neutrons N - Z up, five panels.

  (a) measured binding a nucleon, B/A (IAEA ground states, registry/data/iaea_ground_states.csv; measured values only)
  (b) the same from src/python/physics/nucleus.py, binding(Z, N)
  (c) measured less calculated, MeV a nucleus
  (d) measured half-life, log10 seconds (stable darkest)
  (e) the half-life from the formula's decay energies, by Sargent's rule (beta) and Geiger and Nuttall's (alpha); the three
      numbers of the clock's scale are read off the measured half-lives. The function is lifetimes() below.
The same half-life numbers are printed for the textbook's five-term formula (the form of sims/run2158/run.py, semf_cols, with
the coefficients that run fitted on the same nuclei), as a baseline.

Run from the repository root:   .venv/bin/python paper/figures/make_nuclear_chart.py
Writes nuclear_chart.svg next to this script and converts it to nuclear_chart.pdf with rsvg-convert.
Prints the numbers the caption uses. The textbook's five-term figure is read from sims/run2158/results.json (CRY-1869).
"""
import csv
import json
import math
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
import numpy as np
from scipy.stats import spearmanr

from physics.matter import nucleus as nu      # noqa: E402
from physics.tests.observer.nuclei import test_chart as T  # noqa: E402  (the loader of the measured table)

M = T.M                                                   # {(Z, N): measured binding, MeV}; Z, N >= 2
CALC = {k: nu.binding(*k) for k in M}
DIFF = {k: M[k] - CALC[k] for k in M}                     # measured less calculated
SYM = {int(r['z']): r['symbol'] for r in csv.DictReader(open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv')))
       if r['z'].strip().isdigit()}
CLOSED = [2, 8, 20, 28, 50, 82, 126]

# ---------------------------------------------------------------- colours

VIRIDIS = ['#440154', '#482878', '#3e4989', '#31688e', '#26828e', '#1f9e89', '#35b779', '#6ece58', '#b5de2b', '#fde725']
BLUE, GREY, RED = '#2166ac', '#d4d4d4', '#b2182b'
BA_LO, BA_HI = 7.0, 8.8                                   # MeV a nucleon; below 7.0 drawn as 7.0
D_END = 5.0                                               # MeV; beyond +-5 drawn as +-5
INK, AXIS = '#111111', '#555555'
FONT = 'Helvetica, Arial, sans-serif'


def _rgb(h):
    return [int(h[i:i + 2], 16) for i in (1, 3, 5)]


def _mix(a, b, f):
    a, b = _rgb(a), _rgb(b)
    return '#' + ''.join(f'{round(a[i] + (b[i] - a[i]) * f):02x}' for i in range(3))


def seq(v):
    f = min(max((v - BA_LO) / (BA_HI - BA_LO), 0), 1) * (len(VIRIDIS) - 1)
    i = min(int(f), len(VIRIDIS) - 2)
    return _mix(VIRIDIS[i], VIRIDIS[i + 1], f - i)


def div(v):
    f = min(max(v / D_END, -1), 1)
    return _mix(GREY, BLUE, f) if f >= 0 else _mix(GREY, RED, -f)


# ---------------------------------------------------------------- half-lives

ROW = {(int(r['z']), int(r['n'])): r for r in csv.DictReader(open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv')))
       if r['z'].strip().isdigit()}
STABLE = {k for k, v in T.MODES.items() if v[1]}
BETA = ('B-', 'EC', 'B+', 'EC+B+')
FIRST = {k: ROW[k].get('decay_1', '').strip() for k in M}


def _hl(k):
    try:
        x = float(ROW[k]['half_life_sec'])
    except ValueError:
        return None
    return math.log10(x) if x > 0 else None


T_MEAS = {k: _hl(k) for k in M if k not in STABLE and _hl(k) is not None}      # log10 seconds, the unstable ones
NH = T.NH                                                                      # neutron less hydrogen atom, MeV


def lifetimes(B, B_out):
    """The lifetimes of the nuclear chart's page, with the binding formula as an argument and the measured nuclei only.

    Beta: Sargent's rule, log10 t = a - 5 log10 Q. Alpha: Geiger and Nuttall, log10 t = b Z / sqrt(Q) + c (carried only above
    100 nucleons). A nucleon that is not held leaves at once (-20). a, b, c are read off the measured half-lives with the
    formula's own energies. B is the binding used for beta and alpha, B_out the one used for a nucleon leaving.
    Returns ({nucleus: log10 seconds}, {nucleus: way}, (a, b, c, beta decays used, alpha decays used), energies).
    """
    def rel(Bf, k, dz, dn, add):
        return Bf(k[0] + dz, k[1] + dn) + add - Bf(*k) if min(k[0] + dz, k[1] + dn) >= 2 else -1.0
    qm = {k: rel(B, k, 1, -1, NH) for k in M}
    qp = {k: rel(B, k, -1, 1, -NH) for k in M}
    qb = {k: max(qm[k], qp[k]) for k in M}
    qa = {k: rel(B, k, -2, -2, nu.HE4) for k in M}
    qn = {k: max(rel(B_out, k, 0, -1, 0), rel(B_out, k, 0, -2, 0)) for k in M}
    qpr = {k: max(rel(B_out, k, -1, 0, 0), rel(B_out, k, -2, 0, 0)) for k in M}
    t = T_MEAS
    kb = [k for k in t if FIRST[k] in BETA and qb[k] > 0.05]
    a = float(np.mean([t[k] + 5 * math.log10(qb[k]) for k in kb]))
    ka = [k for k in t if FIRST[k] == 'A' and qa[k] > 0.5]
    Xm = np.array([[k[0] / math.sqrt(qa[k]), 1.0] for k in ka])
    b, c = np.linalg.lstsq(Xm, np.array([t[k] for k in ka]), rcond=None)[0]
    life, mode = {}, {}
    for k in M:
        if max(qn[k], qpr[k]) > 0:
            life[k], mode[k] = -20.0, 'not held'
            continue
        v = [(a - 5 * math.log10(qb[k]), 'B-' if qm[k] >= qp[k] else 'EC+B+')] if qb[k] > 0 else []
        if qa[k] > 0.5 and k[0] + k[1] > 100:
            v.append((b * k[0] / math.sqrt(qa[k]) + c, 'A'))
        life[k], mode[k] = (min(min(v)[0], 20.0), min(v)[1]) if v else (20.0, 'stable')
    return life, mode, (a, float(b), float(c), len(kb), len(ka)), (qm, qp)


_C5 = None


def textbook(Z, N):
    """The five terms as in sims/run2158/run.py (semf_cols, Coulomb Z(Z-1)), with that run's coefficients on the same nuclei."""
    global _C5
    if _C5 is None:
        y = json.load(open(os.path.join(ROOT, 'sims', 'run2158', 'results.json')))['yardstick']
        _C5 = y['textbook, five terms, Coulomb Z(Z-1), fitted on all 2540']['coef']
    A = Z + N
    d = (1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0) / math.sqrt(A)
    cols = [A, -A ** (2 / 3), -Z * (Z - 1) / A ** (1 / 3), -(N - Z) ** 2 / A, d]
    return sum(c * x for c, x in zip(_C5, cols))


LIFE, MODE, CLOCK, QB = lifetimes(nu.binding, nu.payout_less_cost)
HL_LO, HL_HI = -3.0, 20.0                                 # log10 seconds; stable drawn as the upper end
YLGNBU = ['#fffacd', '#c7e9b4', '#7fcdbb', '#41b6c4', '#2c7fb8', '#253494', '#081d58']


def seq_hl(v):
    f = min(max((v - HL_LO) / (HL_HI - HL_LO), 0), 1) * (len(YLGNBU) - 1)
    i = min(int(f), len(YLGNBU) - 2)
    return _mix(YLGNBU[i], YLGNBU[i + 1], f - i)


def half_life_numbers(name, life, mode, clock, q):
    qm, qp = q
    t = T_MEAS
    print(f'half-lives, {name}:')
    print(f'   clock: a = {clock[0]:.2f} on {clock[3]} beta decays, b = {clock[1]:.2f}, c = {clock[2]:.1f} on {clock[4]} alpha decays')
    kb = [k for k in t if FIRST[k] in BETA]
    for nm, ks in (('beta decayers', kb), ('all with a measured half-life', list(t))):
        rho = spearmanr([t[k] for k in ks], [life[k] for k in ks])[0]
        held = [k for k in ks if -20 < life[k] < 20]
        rho2 = spearmanr([t[k] for k in held], [life[k] for k in held])[0]
        miss = float(np.mean([abs(t[k] - life[k]) for k in held]))
        print(f'   rank correlation of calculated with measured log half-life, {nm}: {rho:.3f} on {len(ks)} '
              f'({rho2:.3f} on the {len(held)} given a finite time and held; mean miss there {miss:.2f} powers of ten)')
    hit = tot = 0
    for k in M:                                           # as src/python/physics/tests/observer/nuclei/test_chart.py, test_direction_of_beta_decay
        if FIRST[k] in BETA:
            tot += 1
            hit += (qm[k] > (qp[k] if k[0] > 2 else -99)) == (FIRST[k] == 'B-')
    print(f'   direction of beta decay right: {hit} of {tot}')
    st = sum(1 for k in STABLE if mode[k] == 'stable')
    wrong = sum(1 for k in M if k not in STABLE and mode[k] == 'stable')
    print(f'   measured stable called stable: {st} of {len(STABLE)};  unstable called stable: {wrong} of {len(M) - len(STABLE)};  '
          f'measured nuclei called not held: {sum(1 for k in M if mode[k] == "not held")}')


# ---------------------------------------------------------------- layout, in points (the paper's text width is 476 pt)

W = 476.0
L, R = 34.0, 52.0                                         # left margin (axis), right margin (colour bars)
NP = 5
PH, GAP, TOP, BOT = 71.0, 5.0, 3.0, 27.0                  # a panel is 2.5 cm high
H = TOP + NP * PH + (NP - 1) * GAP + BOT
XMAX = 137.0                                              # deuterons
YLO, YHI = -11.0, 62.0                                     # lone neutrons
PW = W - L - R
FS, FT = 8.0, 7.0                                         # labels, ticks


def X(x):
    return L + x / XMAX * PW


def panel_top(i):
    return TOP + i * (PH + GAP)


def Y(i, y):
    return panel_top(i) + (YHI - y) / (YHI - YLO) * PH


def text(x, y, s, size=FT, anchor='start', rot=None, fill=INK, style=''):
    tr = f' transform="rotate({rot} {x:.1f} {y:.1f})"' if rot is not None else ''
    return (f'<text x="{x:.1f}" y="{y:.1f}" font-family="{FONT}" font-size="{size}" fill="{fill}" text-anchor="{anchor}"{style}{tr}>'
            f'{s}</text>')


def closure_lines(i, labels):
    """A fixed N is y = 2N - 2x, a fixed Z is y = 2x - 2Z; drawn over the measured nuclei of that line."""
    out = []
    for m in CLOSED:
        for kind in 'NZ':
            ks = [k for k in M if (k[1] if kind == 'N' else k[0]) == m]
            if not ks:
                continue
            xs = sorted((k[0] + k[1]) / 2 for k in ks)
            x0, x1 = xs[0] - 0.6, xs[-1] + 0.85
            f = (lambda x: 2 * m - 2 * x) if kind == 'N' else (lambda x: 2 * x - 2 * m)
            out.append(f'<line x1="{X(x0):.1f}" y1="{Y(i, f(x0)):.1f}" x2="{X(x1):.1f}" y2="{Y(i, f(x1)):.1f}" stroke="#000" '
                       f'stroke-width="0.45" stroke-opacity="{0.75 if i < 3 else 0.45}"/>')
            if labels:
                if kind == 'N':                           # below the proton-rich end
                    out.append(text(X(x1) + 2, Y(i, f(x1)) + 5.5, f'{m}', 6.5, 'start'))
                else:                                     # above the neutron-rich end
                    out.append(text(X(x1) + 1, Y(i, f(x1)) - 2.5, f'{m}', 6.5, 'middle'))
    return out


def colour_bar(y0, h, lo, hi, fn, ticks, title, fmt, low_note=None):
    x0, w, n = W - R + 12, 7.0, 60
    out = []
    for j in range(n):
        v = hi - (hi - lo) * (j + 0.5) / n
        out.append(f'<rect x="{x0:.1f}" y="{y0 + h * j / n:.2f}" width="{w}" height="{h / n + 0.3:.2f}" fill="{fn(v)}"/>')
    out.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{w}" height="{h:.1f}" fill="none" stroke="{AXIS}" stroke-width="0.5"/>')
    for t in ticks:
        yy = y0 + h * (hi - t) / (hi - lo)
        out.append(f'<line x1="{x0 + w:.1f}" x2="{x0 + w + 2.5:.1f}" y1="{yy:.1f}" y2="{yy:.1f}" stroke="{AXIS}" stroke-width="0.5"/>')
        lab = fmt(t)
        out.append(text(x0 + w + 4, yy + 2.5, lab))
    out.append(text(x0 - 4, y0 + h / 2, title, FS, 'middle', rot=-90))
    return out


def build():
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W:.0f}pt" height="{H:.0f}pt" viewBox="0 0 {W:.0f} {H:.0f}">',
         f'<rect width="{W:.0f}" height="{H:.0f}" fill="#ffffff"/>']
    cw = PW / XMAX / 2                                    # a nucleus is half a deuteron wide and two counts high
    chh = PH / (YHI - YLO) * 2
    names = ['(a) measured, B/A', '(b) calculated, B/A', '(c) measured less calculated, B', '(d) measured half-life',
             '(e) calculated half-life']
    for i in range(NP):
        t0 = panel_top(i)
        o.append(f'<rect x="{L}" y="{t0:.1f}" width="{PW:.1f}" height="{PH}" fill="#ffffff" stroke="{AXIS}" stroke-width="0.5"/>')
        yz = Y(i, 0)
        o.append(f'<line x1="{L}" x2="{L + PW:.1f}" y1="{yz:.1f}" y2="{yz:.1f}" stroke="#000" stroke-opacity="0.25" stroke-width="0.4"/>')
        cells = []
        for (Z, N) in M:
            k = (Z, N)
            if i < 3:
                v = (M[k] / (Z + N), CALC[k] / (Z + N), DIFF[k])[i]
                c = seq(v) if i < 2 else div(v)
            elif i == 3:
                v = 20.0 if k in STABLE else T_MEAS.get(k)
                c = '#c8c8c8' if v is None else seq_hl(v)
            else:
                c = seq_hl(LIFE[k])
            cells.append(f'<rect x="{X((Z + N) / 2) - cw / 2:.2f}" y="{Y(i, N - Z + 1):.2f}" width="{cw + 0.12:.2f}" height="{chh + 0.12:.2f}" fill="{c}"/>')
        o.append('<g shape-rendering="crispEdges">' + ''.join(cells) + '</g>')
        o += closure_lines(i, labels=(i == 0))
        o.append(text(L + 6, t0 + 12, names[i], FS))
        for d in range(0, 61, 20):
            o.append(f'<line x1="{L - 3}" x2="{L}" y1="{Y(i, d):.1f}" y2="{Y(i, d):.1f}" stroke="{AXIS}" stroke-width="0.5"/>')
            o.append(text(L - 5, Y(i, d) + 2.5, str(d), FT, 'end'))
        o.append(text(9, t0 + PH / 2, 'lone neutrons, N − Z' if i == 2 else 'N − Z', FS, 'middle', rot=-90))
        for a in range(0, 131, 10):
            y1 = t0 + PH
            o.append(f'<line x1="{X(a):.1f}" x2="{X(a):.1f}" y1="{y1:.1f}" y2="{y1 + (3 if a % 20 == 0 else 1.8):.1f}" stroke="{AXIS}" stroke-width="0.5"/>')
    yb = panel_top(NP - 1) + PH
    for a in range(0, 131, 20):
        o.append(text(X(a), yb + 11, str(a), FT, 'middle'))
    o.append(text(L + PW / 2, yb + 23, 'deuterons, A/2', FS, 'middle'))
    # the key to the closure numbers, once, in panel (a)
    o.append(text(L + 6, panel_top(0) + 23, 'lines: closed N (number below), closed Z (number above)', 6.5, fill='#333333'))
    o += colour_bar(panel_top(0) + 8, PH - 16, BA_LO, BA_HI, seq, [7.0, 7.5, 8.0, 8.5, 8.8], 'B/A, MeV',
                    lambda t: ('≤ 7.0' if t == BA_LO else f'{t:.1f}'))
    o += colour_bar(panel_top(2) + 8, PH - 16, -D_END, D_END, div, [-5, -2.5, 0, 2.5, 5], 'difference, MeV',
                    lambda t: ('≥ +5' if t == D_END else '≤ −5' if t == -D_END else f'{t:+g}'.replace('-', '−') if t else '0'))
    o += colour_bar(panel_top(3) + 8, PH - 16, HL_LO, HL_HI, seq_hl, [-3, 0, 5, 10, 15, 20], 'log₁₀ seconds',
                    lambda t: ('≤ −3' if t == HL_LO else 'stable' if t == HL_HI else f'{t:g}'))
    for i, ref in ((1, '(a)'), (4, '(d)')):
        o.append(text(W - R + 6, panel_top(i) + 12, 'colours', FT, fill='#333333'))
        o.append(text(W - R + 6, panel_top(i) + 21, 'as in ' + ref, FT, fill='#333333'))
    o.append('</svg>')
    return '\n'.join(o)


def numbers():
    n = len(M)
    ab = sorted(abs(v) for v in DIFF.values())
    mean = sum(ab) / n
    print(f'nuclei (measured, Z >= 2, N >= 2): {n};  A from {min(sum(k) for k in M)} to {max(sum(k) for k in M)};  '
          f'N - Z from {min(k[1] - k[0] for k in M)} to {max(k[1] - k[0] for k in M)}')
    print(f'mean absolute miss: {mean:.3f} MeV;  rms {(sum(v * v for v in ab) / n) ** .5:.3f};  median {ab[n // 2]:.3f}')
    for lim in (1, 2):
        c = sum(1 for v in ab if v < lim)
        print(f'within {lim} MeV: {c} of {n} = {100 * c / n:.1f} per cent')
    out = sum(1 for v in ab if v > D_END)
    print(f'beyond the diverging scale (+-{D_END:g} MeV): {out};  B/A below {BA_LO}: measured {sum(1 for k in M if M[k] / sum(k) < BA_LO)}, '
          f'calculated {sum(1 for k in M if CALC[k] / sum(k) < BA_LO)}')
    print('largest misses, measured less calculated (MeV):')
    for k in sorted(DIFF, key=lambda k: -abs(DIFF[k]))[:8]:
        print(f'   {SYM.get(k[0], "?")}-{sum(k)} (Z {k[0]}, N {k[1]}): {DIFF[k]:+.2f}')
    for nm, (Z, N) in (('Sn-100', (50, 50)), ('Sn-132', (50, 82)), ('Pb-208', (82, 126)), ('Ni-56', (28, 28)), ('Ca-48', (20, 28)), ('O-16', (8, 8))):
        if (Z, N) in DIFF:
            print(f'   at {nm}: {DIFF[(Z, N)]:+.2f}')
    bands = [('A < 16', lambda Z, N: Z + N < 16), ('16 <= A < 100', lambda Z, N: 16 <= Z + N < 100),
             ('100 <= A < 150', lambda Z, N: 100 <= Z + N < 150), ('150 <= A <= 208', lambda Z, N: 150 <= Z + N <= 208),
             ('A > 208', lambda Z, N: Z + N > 208), ('N = Z', lambda Z, N: N == Z), ('N or Z = 50', lambda Z, N: 50 in (Z, N)),
             ('N or Z = 82', lambda Z, N: 82 in (Z, N)), ('N = 126', lambda Z, N: N == 126)]
    print('by region: count, mean |miss|, mean signed (measured less calculated):')
    for nm, sel in bands:
        v = [DIFF[k] for k in M if sel(*k)]
        print(f'   {nm:16s} {len(v):5d}  {sum(abs(x) for x in v) / len(v):5.2f}  {sum(v) / len(v):+5.2f}')
    p = os.path.join(ROOT, 'sims', 'run2158', 'results.json')
    if os.path.exists(p):
        y = json.load(open(p))['yardstick']
        key = 'textbook, five terms, Coulomb Z(Z-1), fitted on all 2540'
        print(f"textbook five terms on the same {n} nuclei (five fitted; {os.path.relpath(p, ROOT)}, CRY-1869): mean miss {y[key]['mean']:.3f} MeV, "
              f"rms {y[key]['rms']:.3f};  ours there: {y['ours']['mean']:.3f}")
    print(f'nuclei with a measured half-life: {len(T_MEAS)} unstable and {len(STABLE)} stable, of {n};  '
          f'no half-life on file: {n - len(T_MEAS) - len(STABLE)}')
    half_life_numbers('src/python/physics/nucleus.py', LIFE, MODE, CLOCK, QB)
    if os.path.exists(p):
        miss5 = sum(abs(textbook(*k) - M[k]) for k in M) / n
        print(f'   (check: the five terms as coded here have mean miss {miss5:.3f} MeV)')
        half_life_numbers('the textbook five terms (baseline; same rules, its own energies and its own three clock numbers)',
                          *lifetimes(textbook, textbook))
    print(f'half-life scale: log10 s from {HL_LO:g} to {HL_HI:g}; stable, and longer than 1e20 s, drawn as the upper end; not held as the lower')
    print(f'fitted: PAIR {nu.PAIR} MeV, UNIT {nu.UNIT} MeV;  measured: B(He-4) {nu.HE4}, B(d) {nu.DEUTERON};  BIT = 20 ln 2 B(d) = {nu.BIT:.3f} MeV')
    print(f'scales: B/A {BA_LO} to {BA_HI} MeV (lower drawn as {BA_LO});  difference -{D_END:g} to +{D_END:g} MeV (beyond drawn as the ends)')


if __name__ == '__main__':
    svg = os.path.join(HERE, 'nuclear_chart.svg')
    open(svg, 'w').write(build())
    subprocess.run(['rsvg-convert', '-f', 'pdf', '-o', os.path.join(HERE, 'nuclear_chart.pdf'), svg], check=True)
    print('wrote', os.path.relpath(svg, ROOT), 'and nuclear_chart.pdf')
    numbers()
