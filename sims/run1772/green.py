import mpmath as mp
def term(m, n):
    t = mp.mpf(1)
    for a in n:
        t *= mp.exp(mp.loggamma(m+1) - mp.loggamma((m+a)/2+1) - mp.loggamma((m-a)/2+1) - m*mp.log(2))
    return t
def G(n, dps=30, K=9, Jmin=120):
    """Visits of three independent 1D +-1 walks: G(n) = sum_m prod_i P_m(n_i); exact sum to J, Euler-Maclaurin tail."""
    mp.mp.dps = dps + 40
    n = [abs(int(a)) for a in n]
    m0 = max(n)
    J = int(max(Jmin, (m0*m0)//4))
    f = lambda j: term(m0 + 2*mp.mpf(j), n) if True else 0
    S = mp.mpf(0)
    # exact terms (terms with m < max n vanish; m0 start ok, parity ok)
    for j in range(J):
        S += term(m0 + 2*j, n)
    # tail: sum_{j>=J} f(j)
    I = mp.quad(f, [J, 2*J, 8*J, 64*J, mp.inf])
    tay = mp.taylor(f, J, 2*K)
    der = lambda k: tay[k]*mp.factorial(k)
    tail = I + f(J)/2
    for k in range(1, K+1):
        tail -= mp.bernoulli(2*k)/mp.factorial(2*k) * der(2*k-1)
    r = S + tail
    mp.mp.dps = dps
    return +r
if __name__ == "__main__":
    mp.mp.dps = 40
    G0x = mp.gamma(mp.mpf(1)/4)**4/(4*mp.pi**3)
    print("Watson", mp.nstr(G0x, 30))
    for K, Jm in [(9, 120), (12, 200)]:
        v = G((0,0,0), 30, K, Jm); mp.mp.dps = 40; print(K, Jm, mp.nstr(v, 30), mp.nstr(v-G0x, 5))
