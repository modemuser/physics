"""run1624 part A: Salem data of T_N, N=10..13, irrational angles, where the planes sit, equidistribution."""
import sympy as sp, json, numpy as np, mpmath as mp
from sympy import Matrix, eye, zeros, Rational, symbols
mp.mp.dps = 60
OUT = {}
x = symbols('x')
def P(*a): print(*a, flush=True)

def cartan(N):
    C = zeros(N, N)
    for i in range(N): C[i, i] = 2
    ed = [(1,3),(3,4),(4,2),(4,5)] + [(k,k+1) for k in range(5,N)]
    ed = [e for e in ed if e[1] <= N and e[0] <= N]
    for a,b in ed: C[a-1,b-1] = C[b-1,a-1] = -1
    return C
def refl(C, k):
    n = C.shape[0]; M = eye(n)
    for j in range(n): M[k-1, j] -= C[k-1, j]
    return M
def turn(N):
    C = cartan(N)
    Fn = [i for i in range(1, N+1) if i in (2,3) or (i >= 5 and i % 2 == 1)]
    Gn = [i for i in range(1, N+1) if i not in Fn]
    Fm = eye(N)
    for k in Fn: Fm = refl(C, k) * Fm
    Gm = eye(N)
    for k in Gn: Gm = refl(C, k) * Gm
    return C, Gm * Fm

def trace_poly(f):
    """f reciprocal monic deg 2s -> R of deg s with f = x^s R(x+1/x)."""
    p = sp.Poly(f, x); s = p.degree()//2
    cur = sp.Poly(f, x); coeffs = []
    # build by matching: x^s R(x+1/x) ; use sympy: solve via chebyshev-like recursion
    y = symbols('y')
    # powers u_k(y) = x^k + x^-k as polynomial in y
    u = [sp.Integer(2), y]
    for k in range(2, s+1): u.append(sp.expand(y*u[-1]-u[-2]))
    c = p.all_coeffs()[::-1]  # c[0]..c[2s]
    R = c[s] + sum(c[s+k]*u[k] for k in range(1, s+1))
    return sp.Poly(sp.expand(R), y)

def cyclo_index(f):
    deg = sp.degree(f, x)
    for m in range(1, 200):
        if sp.degree(sp.cyclotomic_poly(m, x), x) == deg and sp.cyclotomic_poly(m, x) == sp.Poly(f,x).monic().as_expr():
            return m
    return None

for N in (10, 11, 12, 13):
    C, T = turn(N)
    cp = T.charpoly(x).as_expr()
    fl = sp.factor_list(cp)[1]
    info = {'charpoly': str(sp.factor(cp)), 'factors': []}
    P("N", N, sp.factor(cp))
    for f, mult in fl:
        m = cyclo_index(f)
        rec = {'f': str(f), 'mult': mult, 'cyclotomic_index': m}
        if m is None:
            rts = mp.polyroots([int(c) for c in sp.Poly(f, x).all_coeffs()], maxsteps=500, extraprec=400)
            lam = max(rts, key=lambda r: abs(r))
            rec['lambda'] = mp.nstr(abs(lam), 30)
            rec['n_outside'] = sum(1 for r in rts if abs(r) > 1+mp.mpf(10)**-20)
            rec['n_on_circle'] = sum(1 for r in rts if abs(abs(r)-1) < mp.mpf(10)**-20)
            ang = sorted([abs(mp.arg(r)) for r in rts if abs(abs(r)-1) < mp.mpf(10)**-20 and mp.im(r) > 0])
            rec['angles_theta'] = [mp.nstr(a, 32) for a in ang]
            rec['theta_over_pi'] = [mp.nstr(a/mp.pi, 32) for a in ang]
            rec['reciprocal'] = sp.Poly(f, x).all_coeffs() == sp.Poly(f, x).all_coeffs()[::-1]
            R = trace_poly(f)
            rec['trace_poly'] = str(R.as_expr()); rec['trace_poly_irreducible'] = R.is_irreducible
            # Dedekind-style: cycle types mod primes
            cts = set()
            for pr in sp.primerange(5, 200):
                try:
                    fac = sp.factor_list(R.as_expr(), modulus=pr)[1]
                    if all(m_ == 1 for _, m_ in fac):
                        cts.add(tuple(sorted(sp.degree(g, sp.Symbol('y')) for g, _ in fac)))
                except Exception: pass
            rec['frobenius_cycle_types_trace_poly'] = sorted(cts)
            # PSLQ for relations among theta_j and pi at 60 digits
            if ang:
                vec = list(ang) + [mp.pi]
                rel = mp.pslq(vec, maxcoeff=10**8, maxsteps=10**6)
                rec['pslq_theta_pi_relation(maxcoeff 1e8)'] = rel
                relp = mp.pslq([a/mp.pi for a in ang] + [mp.mpf(1)], maxcoeff=10**8, maxsteps=10**6)
                rec['pslq_theta_over_pi_with_1'] = relp
            P("  Salem", f, "lambda", rec['lambda'], "angles/pi", rec['theta_over_pi'])
            P("   trace poly", rec['trace_poly'], "irred", rec['trace_poly_irreducible'], "cycle types", rec['frobenius_cycle_types_trace_poly'], "pslq", rec.get('pslq_theta_pi_relation(maxcoeff 1e8)'))
            rec['torus_dim'] = len(ang) - 1 if False else len(ang)  # unit-circle conjugate pairs; angles independent -> torus of this dim
        info['factors'].append(rec)
    OUT[N] = info

json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
