import numpy as np
h, T = 0.01, 200
u0 = np.array([0.0, 0.1, 0.3, 0.6])
def counts(t):
    e0, t0 = (1 + u0) / 2, (1 - u0) / 2
    return t0 * np.cosh(h * t) + e0 * np.sinh(h * t), e0 * np.cosh(h * t) + t0 * np.sinh(h * t)
def run(rule, D, sub=2000):
    A = D
    tau, eta = counts(0.0)
    n = A * eta ** 2 / (D * (tau + eta) ** 2 if rule == 0 else D)   # start in the steady state
    dt = 1.0 / sub
    f = lambda n, t: (lambda tau, eta: A * eta ** 2 - D * ((tau + eta) ** 2 if rule == 0 else 1.0) * n)(*counts(t))
    for s in range(T * sub):
        t = s * dt
        k1 = f(n, t); k2 = f(n + dt / 2 * k1, t + dt / 2); k3 = f(n + dt / 2 * k2, t + dt / 2); k4 = f(n + dt * k3, t + dt)
        n = n + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return n
tau, eta = counts(T)
want = (eta / eta[0]) ** 2
print("budget grew by", (tau + eta)[0], "; wanted ruler against far away", want)
for D in (0.25, 1.0):
    n = run(0, D)
    print(f"R0 paper one, D={D}: n(far) {n[0]:.6f} (start 0.25); ruler against far {n / n[0]}; paper one's {(1 + u0) ** 2}")
    n = run(1, D)
    r = n / n[0]
    # exact: p = e^{ht}/2, q = u0 e^{-ht}/2
    p, q = np.exp(h * T) / 2, u0 * np.exp(-h * T) / 2
    ex = D * (p ** 2 / (D + 2 * h) + q ** 2 / (D - 2 * h) + 2 * p * q / D)
    print(f"R1 fixed rate, D={D}: n(far)/budget^2 {n[0] / (tau + eta)[0] ** 2 * 4:.6f}; ruler against far {r}")
    print(f"     closed form misfit {np.abs(n - ex).max():.2e}; (ruler-1)/(wanted-1) {(r[1:] - 1) / (want[1:] - 1)}; 1+2h/D = {1 + 2 * h / D:.4f}")
n = eta ** 2
print("R2 pairs: ruler against far, misfit", np.abs(n / n[0] - want).max())
# whole numbers: N walkers, each in the cell with chance pc, each a bit with chance theta
rng = np.random.default_rng(1159)
for N, pc in ((5, 0.5), (40, 0.25)):
    th = eta / (tau + eta)
    draws = 4_000_000
    w = rng.binomial(N, pc, size=draws)
    m = []
    for t_ in th:
        b = rng.binomial(w, t_)
        m.append((b * (b - 1) / 2).mean())
    m = np.array(m)
    se = 1 / np.sqrt(draws)
    print(f"R2 whole numbers N={N}: mean pairs against far {m / m[0]}; (theta/theta_far)^2 {(th / th[0]) ** 2}; exact mean {N * (N - 1) / 2 * pc ** 2 * th ** 2}, drawn {m}")
