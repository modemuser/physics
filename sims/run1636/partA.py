"""run1636 part A: exact infinite-lattice solution (body + ring unknowns, lattice Green function), closed form, Gauss law, box check.
Writes <local-path>"""
import sys, json, itertools, time, numpy as np
import sympy as SY
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from green import G as _G
from lib import build, solve_static, SIG, REV
OUT = {}
_cache = {}
def Gl(v):
    k = tuple(sorted(abs(int(x)) for x in v))
    if k not in _cache: _cache[k] = _G(*k, 40, 16) if sum(k) < 60 else _G(*k, 40, 16)
    return _cache[k]
G0 = Gl((0, 0, 0))

def cluster_solve(bodies, q, T=1.0):
    """bodies: list of doubled coords. Returns dict: Z list, In array, delta array, s dict, m (marks per tick for each body)."""
    bset = set(map(tuple, bodies))
    Z = set(bset)
    for b in bset:
        for sg in SIG: Z.add(tuple(np.array(b) + sg))
    Z = sorted(Z); ix = {z: i for i, z in enumerate(Z)}; n = len(Z)
    s = {z: (1 - q if z in bset else 1.0) for z in Z}
    D = np.zeros((n, n))
    for z in Z:
        for sg in SIG:
            y = tuple(np.array(z) + sg)
            sz = s[z]; sy = s.get(y, 1.0)
            if sz == 1 and sy == 1: continue
            den = 1 - sz * sy / 4
            # g = (sy In(y)/16 + sy sz In(z)/32)/den ; std = In(y)/12 + In(z)/24
            D[ix[z], ix[y]] += sy / 16 / den - 1 / 12
            D[ix[z], ix[z]] += sy * sz / 32 / den - 1 / 24
    Gm = np.array([[Gl(np.array(a) - np.array(b)) for b in Z] for a in Z])
    I = np.eye(n)
    In = np.linalg.solve(I - 1.5 * Gm @ D, T / 2 * np.ones(n))
    delta = D @ In
    return dict(Z=Z, ix=ix, In=In, delta=delta, s=s, bset=bset, q=q, T=T)

def field(sol, x):
    """arrival count In(x) of ticks at x (infinite lattice), x any lattice site."""
    x = np.array(x)
    return sol['T'] / 2 + 1.5 * sum(d * Gl(x - np.array(z)) for z, d in zip(sol['Z'], sol['delta']) if d != 0.0)

def one_body(q):
    s = solve_one(q); return s

if __name__ == '__main__':
    # ---- closed form (sympy) for one place
    G0s, q, T = SY.symbols('G0 q T', positive=True)
    b, r = SY.symbols('b r')
    s = 1 - q
    dB = 8 * ((r / 16 + s * b / 32) / (1 - s / 4) - r / 12 - b / 24)
    dr = (s * b / 16 + s * r / 32) / (1 - s / 4) - b / 12 - r / 24
    eqs = [SY.Eq(b, T / 2 + SY.Rational(3, 2) * (dB * G0s + 8 * dr * (G0s - 1))),
           SY.Eq(r, T / 2 + SY.Rational(3, 2) * (dB * (G0s - 1) + 8 * dr * (G0s - 1)))]
    sol = SY.solve(eqs, [b, r], dict=True)[0]
    bq = SY.simplify(sol[b]); rq = SY.simplify(sol[r])
    mq = SY.simplify(q * bq)
    print('In(B) =', SY.factor(bq)); print('In(ring) =', SY.factor(rq)); print('m = q In(B) =', SY.factor(mq))
    OUT['closed_form'] = {'In_B': str(SY.factor(bq)), 'In_ring': str(SY.factor(rq)), 'm': str(SY.factor(mq))}
    m1 = SY.simplify(mq.subs(q, 1)); print('m(q=1) =', SY.factor(m1), float(m1.subs({G0s: 1.3932039296856769, T: 1})))
    OUT['m_q1_closed'] = str(SY.factor(m1))
    g0 = 1.3932039296856769
    fm = SY.lambdify((q, G0s, T), mq)
    OUT['m_of_q'] = {str(qq): fm(qq, g0, 1.0) for qq in (0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0)}
    print(OUT['m_of_q'])
    # numeric check against general cluster solver
    for qq in (0.25, 0.5, 1.0):
        sol1 = cluster_solve([(0, 0, 0)], qq)
        mnum = qq * sol1['In'][sol1['ix'][(0, 0, 0)]]
        print('q', qq, 'cluster m', mnum, 'closed', fm(qq, g0, 1.0), 'sum delta', sol1['delta'].sum(), '-2m', -2 * mnum)
        OUT.setdefault('cluster_vs_closed', []).append(dict(q=qq, m_cluster=mnum, m_closed=float(fm(qq, g0, 1.0)), sum_delta=float(sol1['delta'].sum()), minus_2m=float(-2 * mnum)))
    json.dump(OUT, open('<local-path>', 'w'), indent=1)
