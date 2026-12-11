# Large-|n| expansion of the BCC lattice Green function. G(n) ~ 4 FT[1/E], E = -sum_j ln cos k_j, n doubled coords, r = |n|/2.
import sympy as sp, pickle
k1,k2,k3,w,tt = sp.symbols('k1 k2 k3 w tt')
K = (k1,k2,k3)
kk = k1**2+k2**2+k3**2
N = 5; M = 4
x = sp.symbols('x')
ser = sp.series(sp.log(sp.cos(x)), x, 0, 2*N+1).removeO()
coef = {p: ser.coeff(x, 2*p) for p in range(1, N+1)}
print(coef)
# eps = (E - kk/2)/(kk/2) = w * 2 * sum_{p>=2} (-coef[p]) P_{2p};  tt^(p-1) tracks degree 2(p-1)
a = {p: sp.expand(-2*coef[p]*sum(kj**(2*p) for kj in K)) for p in range(2, N+1)}
eps = sum(tt**(p-1)*w*a[p] for p in a)
def trunc(e):
    e = sp.expand(e)
    return sum(e.coeff(tt, m)*tt**m for m in range(0, M+1))
inv = 1; term = 1
for j in range(1, M+1):
    term = trunc(term*(-eps))
    inv += term
inv = sp.expand(inv)
res = {}
def harmonic_decomp(Q, d):
    parts = []; unknowns = []
    for s in range(0, d//2+1):
        deg = d - 2*s
        mons = [k1**i*k2**j*k3**(deg-i-j) for i in range(deg+1) for j in range(deg+1-i)]
        cs = sp.symbols(f'c{s}_0:{len(mons)}')
        parts.append((s, sum(c*m for c, m in zip(cs, mons)), cs)); unknowns += list(cs)
    eqs = list(sp.Poly(sp.expand(sum(kk**s*P for s, P, _ in parts) - Q), *K).coeffs())
    for s, P, cs in parts:
        eqs += list(sp.Poly(sp.expand(sum(sp.diff(P, v, 2) for v in K)), *K).coeffs())
    sol = sp.solve(eqs, unknowns, dict=True)[0]
    return [(s, sp.expand(P.subs(sol).subs({c: 0 for c in cs}))) for s, P, cs in parts]
n1,n2,n3 = sp.symbols('n1 n2 n3')
nn = n1**2+n2**2+n3**2
for m in range(0, M+1):
    c = sp.expand(2*w*inv.coeff(tt, m))     # (2/kk) * ...
    if c == 0: continue
    contrib = 0
    # group by power of w: c = sum_q poly_q * w^q
    for q in range(1, 2*M+3):
        num = sp.expand(c.coeff(w, q))
        if num == 0: continue
        d = sp.Poly(num, *K).total_degree()
        for s, H in harmonic_decomp(num, d):
            if H == 0: continue
            ell = d - 2*s; alpha = 2*q - 2*s
            if alpha <= 0: continue
            Hn = H.subs({k1: n1, k2: n2, k3: n3}, simultaneous=True)
            cF = sp.pi**sp.Rational(3,2)*2**(3+ell-alpha)*sp.I**ell*sp.gamma(sp.Rational(3+2*ell-alpha, 2))/sp.gamma(sp.Rational(alpha, 2))
            contrib += cF/(2*sp.pi)**3*Hn*nn**sp.Rational(alpha-3-2*ell, 2)
    contrib = sp.simplify(4*contrib)
    res[m] = contrib
    print("m =", m, " ~ |n|^-%d :" % (2*m+1), contrib, flush=True)
pickle.dump({m: str(v) for m, v in res.items()}, open("asym.pkl", "wb"))
