import json, itertools, math
from fractions import Fraction as F
import sympy as sp

R = {}

# ---------- 1. mutual NOR loop of run 937, exact absorbing chain ----------
def nor_step(s, f):
    N = len(s)
    return tuple(int((sum(s) - s[i]) == 0 and (sum(f) - f[i]) == 0) for i in range(N))

def solve_loop(q):
    N = len(q)
    pats = list(itertools.product([0, 1], repeat=N))
    pf = {f: math.prod((q[i] if f[i] else 1 - q[i]) for i in range(N)) for f in pats}
    # states reachable from the two blink phases
    start = [tuple([0] * N), tuple([1] * N)]
    states, todo = set(start), list(start)
    trans = {}
    while todo:
        s = todo.pop()
        if sum(s) == 1:
            continue
        d = {}
        for f in pats:
            n = nor_step(s, f); d[n] = d.get(n, 0) + pf[f]
            if n not in states: states.add(n); todo.append(n)
        trans[s] = d
    trans_states = [s for s in states if sum(s) != 1]
    idx = {s: k for k, s in enumerate(trans_states)}
    out = []
    for k in range(N):
        tgt = tuple(int(j == k) for j in range(N))
        M = sp.zeros(len(trans_states)); b = sp.zeros(len(trans_states), 1)
        for s in trans_states:
            i = idx[s]; M[i, i] += 1
            for n, p in trans[s].items():
                if sum(n) == 1:
                    if n == tgt: b[i] += sp.Rational(p.numerator, p.denominator)
                else:
                    M[i, idx[n]] -= sp.Rational(p.numerator, p.denominator)
        x = M.LUsolve(b)
        v = sum(x[idx[s]] for s in start) / 2
        out.append(F(int(v.p), int(v.q)))
    return out, len(trans_states)

def odds_norm(q):
    o = [x / (1 - x) for x in q]; S = sum(o); return [x / S for x in o]

loop_ok = []
for w in ([F(1,2),F(3,10),F(1,5)], [F(2,3),F(1,3)], [F(1,2),F(1,4),F(1,8),F(1,8)]):
    for T in (2, 3, 7, 24):
        q = [x / T for x in w]
        P, ns = solve_loop(q)
        loop_ok.append(P == odds_norm(q))
R['loop_exact_equals_odds'] = {'cases': len(loop_ok), 'all_equal': all(loop_ok), 'reachable_states_besides_absorbing': ns}

# ---------- 2. tie rules, exact with rational q = w/T ----------
def fires_dist(q, i):
    N = len(q); d = [F(1)] + [F(0)] * (N)
    for j in range(N):
        if j == i: continue
        nd = [F(0)] * (N + 1)
        for k in range(N):
            nd[k] += d[k] * (1 - q[j]); nd[k + 1] += d[k] * q[j]
        d = nd
    return d
def rule_probs(q, rule):
    N = len(q)
    if rule == 'redraw':
        return odds_norm(q)
    win = []
    for i in range(N):
        d = fires_dist(q, i)
        if rule == 'uniform':
            win.append(q[i] * sum(d[k] / (k + 1) for k in range(N)))
        elif rule == 'lowest':
            # i wins ties if no lower-index fires
            p = q[i]
            for j in range(i): p *= (1 - q[j])
            win.append(p)
    S = sum(win); return [x / S for x in win]

def comps(N, D):
    for c in itertools.product(range(1, D), repeat=N - 1):
        r = D - sum(c)
        if r >= 1: yield [F(x, D) for x in c] + [F(r, D)]

# first-order coefficient: (P_i - w_i)*T at huge T, exact; compare with formulas
bigT = 10**9
res = {}
for lawname in ('lin',):
    for rule in ('redraw', 'uniform', 'lowest'):
        worst_formula = F(0); maxcoef = F(0); n = 0
        for N in (2, 3, 4):
            for w in comps(N, 6):
                q = [x / bigT for x in w]
                P = rule_probs(q, rule)
                S2 = sum(x * x for x in w)
                coef = [(P[i] - w[i]) * bigT for i in range(N)]
                if rule == 'redraw':
                    pred = [w[i] ** 2 - w[i] * S2 for i in range(N)]       # constant 1
                elif rule == 'uniform':
                    pred = None
                else:
                    pred = None
                maxcoef = max(maxcoef, max(abs(c) for c in coef)); n += 1
                if pred is not None and rule == 'redraw':
                    worst_formula = max(worst_formula, max(abs(coef[i] - pred[i]) for i in range(N)))
        res[f'lin/{rule}'] = {'vectors': n, 'max |T(P-w)|': float(maxcoef),
                              'worst gap to formula (redraw only)': float(worst_formula) if rule=='redraw' else None}
R['bend_first_order_numeric_linear_q'] = res

# series by sympy for the exp clock and the linear clock, N = 2 and 3 symbolic weights
e = sp.symbols('e', positive=True)
def series_coef(wsyms, qfun, rule, order=3):
    N = len(wsyms); q = [qfun(w) for w in wsyms]
    if rule == 'redraw':
        o = [x / (1 - x) for x in q]; S = sum(o); P = [x / S for x in o]
    else:
        win = []
        for i in range(N):
            others = [q[j] for j in range(N) if j != i]
            tot = 0
            for f in itertools.product([0, 1], repeat=N - 1):
                pr = sp.Integer(1)
                for j, fj in enumerate(f): pr *= (others[j] if fj else 1 - others[j])
                tot += pr / (1 + sum(f))
            win.append(q[i] * tot)
        S = sum(win); P = [x / S for x in win]
    out = []
    for i in range(N):
        s = sp.series(P[i], e, 0, order).removeO()
        out.append([sp.simplify(sp.expand(s).coeff(e, k)) for k in range(order)])
    return out
w1, w2 = sp.symbols('w1 w2', positive=True)
w3 = 1 - w1 - w2
S2 = w1**2 + w2**2 + w3**2
ws = [w1, w2, w3]
sym = {}
for law, qf in (('exp', lambda w: 1 - sp.exp(-w * e)), ('lin', lambda w: w * e)):
    for rule in ('redraw', 'uniform'):
        co = series_coef(ws, qf, rule, 3)
        # first-order term of P_i - w_i, in units of e (e = 1/T), with sum w = 1
        first = [sp.simplify(c[1] .subs({}) ) for c in co]
        d0 = [sp.simplify(c[0] - w) for c, w in zip(co, ws)]
        sym[f'{law}/{rule}'] = {'zeroth_minus_w': [str(x) for x in d0],
                                'first_order_coef(e^1)': [str(sp.factor(x)) for x in first],
                                'equals (w^2-w*S2)/2 ?': [sp.simplify(first[i] - (ws[i]**2 - ws[i]*S2) / 2) == 0 for i in range(3)],
                                'equals (w^2-w*S2) ?': [sp.simplify(first[i] - (ws[i]**2 - ws[i]*S2)) == 0 for i in range(3)],
                                'is zero ?': [sp.simplify(first[i]) == 0 for i in range(3)]}
R['bend_first_order_symbolic_N3'] = sym

# exhaustive exact check of the sign/size claims at finite T with rational q=w/T, all rules
fin = {}
for rule in ('redraw', 'uniform', 'lowest'):
    rows = []
    for T in (10, 100, 1000, 10**4):
        m = F(0)
        for N in (2, 3, 4):
            for w in comps(N, 6):
                P = rule_probs([x / T for x in w], rule)
                m = max(m, max(abs(P[i] - w[i]) for i in range(N)))
        rows.append({'T': T, 'max_dev': float(m), 'max_dev*T': float(m * T), 'max_dev*T^2': float(m * T * T)})
    fin[rule] = rows
R['finite_T_rational_q_all_vectors_den6_N2to4'] = fin

# exp clock, uniform ties: high-precision numeric check that the bend is order 1/T^2
import mpmath as mp
mp.mp.dps = 60
def P_exp(w, T, rule):
    q = [1 - mp.e ** (-mp.mpf(x.numerator) / x.denominator / T) for x in w]
    N = len(w)
    if rule == 'redraw':
        o = [x / (1 - x) for x in q]; S = sum(o); return [x / S for x in o]
    win = []
    for i in range(N):
        tot = mp.mpf(0)
        for f in itertools.product([0, 1], repeat=N - 1):
            pr = mp.mpf(1); oth = [q[j] for j in range(N) if j != i]
            for j, fj in enumerate(f): pr *= (oth[j] if fj else 1 - oth[j])
            tot += pr / (1 + sum(f))
        win.append(q[i] * tot)
    S = sum(win); return [x / S for x in win]
ex = {}
for rule in ('redraw', 'uniform'):
    rows = []
    for T in (10, 100, 1000):
        m = 0
        for N in (2, 3, 4):
            for w in comps(N, 6):
                P = P_exp(w, T, rule); m = max(m, max(abs(P[i] - mp.mpf(w[i].numerator)/w[i].denominator) for i in range(N)))
        rows.append({'T': T, 'max_dev*T': float(m * T), 'max_dev*T^2': float(m * T * T)})
    ex[rule] = rows
R['exp_clock_numeric_mp60_all_vectors_den6'] = ex

# ---------- 4. remove chance: carry clocks, all starts counted ----------
def carry_winner(r, c0, cap=100000):
    N = len(r); c = list(c0)
    for t in range(1, cap):
        fired = []
        for i in range(N):
            c[i] += r[i]
            if c[i] >= 1: c[i] -= 1; fired.append(i)
        if len(fired) == 1: return fired[0]
    return None
def carry_race(w, T, m):
    r = [x / T for x in w]; N = len(w); cnt = [0] * N; tot = 0
    for st in itertools.product(range(m), repeat=N):
        wi = carry_winner(r, [F(k, m) for k in st])
        if wi is not None: cnt[wi] += 1; tot += 1
    return [F(c, tot) for c in cnt]
car = []
for w in ([F(2,3), F(1,3)], [F(1,2), F(1,3), F(1,6)]):
    for T in (6, 12, 24):
        m = 12 if len(w) == 3 else 24
        P = carry_race(w, T, m)
        q = [x / T for x in w]; O = odds_norm(q)
        car.append({'w': [str(x) for x in w], 'T': T, 'starts_per_clock': m,
                    'P': [round(float(x), 5) for x in P], 'Born': [round(float(x), 5) for x in w],
                    'redraw_odds': [round(float(x), 5) for x in O],
                    'dev_from_Born*T': round(float(max(abs(P[i] - w[i]) for i in range(len(w))) * T), 4),
                    'dev_from_redraw*T': round(float(max(abs(P[i] - O[i]) for i in range(len(w))) * T), 4)})
R['carry_clocks_all_starts_ties_thrown_away'] = car


# ---------- 4b. same, with starts on a grid finer than one step (integer counters) ----------
def carry_race_int(w, T, k):
    N = len(w); U = 6 * T * k
    step = [int(x * U / T) for x in w]
    assert all(F(step[i], U) * T == w[i] for i in range(N))
    cnt = [0] * N; tot = 0
    for st in itertools.product(range(U), repeat=N):
        c = list(st); wi = None
        for t in range(1, 100000):
            fired = []
            for i in range(N):
                c[i] += step[i]
                if c[i] >= U: c[i] -= U; fired.append(i)
            if len(fired) == 1: wi = fired[0]; break
        cnt[wi] += 1; tot += 1
    return [F(c, tot) for c in cnt]
car2 = []
for w, Ts, k in (([F(2,3), F(1,3)], (6, 12, 24), 2), ([F(1,2), F(1,3), F(1,6)], (6, 12), 1)):
    for T in Ts:
        P = carry_race_int(w, T, k)
        O = odds_norm([x / T for x in w])
        car2.append({'w': [str(x) for x in w], 'T': T, 'starts': (6*T*k)**len(w),
                     'P': [round(float(x), 5) for x in P], 'Born': [round(float(x), 5) for x in w],
                     'redraw_odds': [round(float(x), 5) for x in O],
                     'dev_from_Born*T': round(float(max(abs(P[i] - w[i]) for i in range(len(w))) * T), 4),
                     'dev_from_redraw*T': round(float(max(abs(P[i] - O[i]) for i in range(len(w))) * T), 4)})
R['carry_clocks_fine_start_grid'] = car2

# ---------- QUA-113: the one exact piece: rho = 1/d + ad(h), h in the Cartan ----------
# sl3 (d=8): ad h is diagonal in the root basis with eigenvalues alpha(h) on 6 roots and 0 on 2 Cartan slots.
a, b = sp.symbols('a b', real=True)         # h = diag(a, b, -a-b): roots e_i - e_j
vals = [a-b, b-a, a+a+b, -(2*a+b), b+a+b, -(a+2*b)]
d = 8
eig = [sp.Rational(1, d)] * 2 + [sp.Rational(1, d) + v for v in vals]
tr = sp.simplify(sum(eig))
purity = sp.expand(sum(x**2 for x in eig))
R['qua113_sl3_toy'] = {'trace': str(tr), 'purity_tr_rho2': str(purity),
    'positive_iff': 'every root value of h is >= -1/8 (the roots come in +/- pairs, so |alpha(h)| <= 1/8)'}
# E8 by hand: roots come in +/- pairs so trace(ad h)=0 and tr rho = 1; positive iff |alpha(h)|<=1/248 for all 240 roots;
# then tr rho^2 = 1/248 + sum alpha(h)^2 <= 1/248 + 240/248^2.
bound = F(1, 248) + F(240, 248**2)
R['qua113_E8_purity_bound_by_hand'] = {'max_purity': str(bound), 'as_float': float(bound), 'pure_would_be': 1,
    'note': 'the bound uses only the count 240 of roots (MAT-046); no E8 data other than the counts'}
json.dump(R, open(__file__.rsplit('/',1)[0] + '/results.json', 'w'), indent=1, default=str)
print(json.dumps(car2, indent=1))
