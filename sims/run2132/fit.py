"""run2132: read off the 1PN two-body equations of motion of each rule, coefficient by coefficient.
Basis (body 1; n = (x1 - x2)/r; body 2 by exchange 1<->2, n -> -n):
  a1 = -m2 n/r^2 + (m2/r^2){ n[a1 v1^2 + a2 v1.v2 + a3 v2^2 + a4 (n.v1)^2 + a5 (n.v1)(n.v2) + a6 (n.v2)^2
                                 + a7 m1/r + a8 m2/r] + v1[b1 n.v1 + b2 n.v2] + v2[b3 n.v1 + b4 n.v2] }
Extraction: dimensionless states (M = 1, r = 1/eps, v = sqrt(eps) w) fixed, scaled; g(eps) = (a - a_N)/(m_j/r^2)/eps
= Y1 + eps Y2 + eps^2 Y3; two-level Richardson over eps, eps/2, eps/4 leaves Y1 + O(eps^3)."""
import sys, json, numpy as np, warnings; warnings.filterwarnings('ignore')
sys.path.insert(0, '<local-path>')
import geo, batch2128 as b

NAMES = ['a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7', 'a8', 'b1', 'b2', 'b3', 'b4']
EIH = np.array([-1, 4, -2, 0, 0, 1.5, 5, 4, 4, -3, -4, 3], float)

def unit_states(n, seed):
    rng = np.random.default_rng(seed)
    q = rng.uniform(0.2, 1, n); m1 = 1 / (1 + q); m = np.stack([m1, 1 - m1], 1)
    ph = rng.uniform(0, 2 * np.pi, n); X = np.zeros((n, 2, 2)); X[:, 1] = np.stack([np.cos(ph), np.sin(ph)], 1)
    W = rng.normal(size=(n, 2, 2)); W /= np.linalg.norm(W, axis=2, keepdims=True)
    W *= rng.uniform(0.3, 1.3, (n, 2, 1))
    return X, W, m          # X: positions at r = 1, W: velocities in units of sqrt(eps)

def design(X, W, m):
    """rows: for each state, body, component; regressors are dimensionless (eps scaled out)."""
    rows = []
    for i, j in ((0, 1), (1, 0)):
        d = X[:, i] - X[:, j]; r = np.linalg.norm(d, axis=1); n = d / r[:, None]
        vi, vj = W[:, i], W[:, j]; nvi = (n * vi).sum(1); nvj = (n * vj).sum(1)
        mi = m[:, i]; mj = m[:, j]     # M/r = 1 at eps scaling: m/r -> m * eps, scaled out
        sc = [(vi * vi).sum(1), (vi * vj).sum(1), (vj * vj).sum(1), nvi ** 2, nvi * nvj, nvj ** 2, mi / r, mj / r]
        cols = [s[:, None] * n for s in sc] + [vi * nvi[:, None], vi * nvj[:, None], vj * nvi[:, None], vj * nvj[:, None]]
        rows.append(np.stack(cols, -1))   # (n, 2comp, 12)
    return np.stack(rows, 1).reshape(-1, 12)

def g_of(accf, X, W, m, eps):
    x = X / eps; v = W * np.sqrt(eps); a = accf(x, v, m)
    out = []
    for i, j in ((0, 1), (1, 0)):
        d = x[:, i] - x[:, j]; r = np.linalg.norm(d, axis=1); n = d / r[:, None]
        aN = -(m[:, j] / r ** 2)[:, None] * n
        out.append((a[:, i] - aN) / (m[:, j] / r ** 2)[:, None] / eps)
    return np.stack(out, 1).reshape(-1)

def extract(accf, X, W, m, eps, levels=2):
    g = [g_of(accf, X, W, m, eps / 2 ** k) for k in range(levels + 1)]
    if levels >= 1: g = [2 * g[k + 1] - g[k] for k in range(len(g) - 1)]
    if levels >= 2: g = [(4 * g[k + 1] - g[k]) / 3 for k in range(len(g) - 1)]
    return g[0]

def fit(A, y):
    c, res, rk, sv = np.linalg.lstsq(A, y, rcond=None)
    r = y - A @ c; dof = len(y) - A.shape[1]; s2 = (r @ r) / dof
    cov = s2 * np.linalg.inv(A.T @ A); err = np.sqrt(np.diag(cov))
    return c, err, rk, np.sqrt((r @ r) / (y @ y)), sv

RULES = {
    'EIH (control)': lambda x, v, m: b.eih_acc(x, v, m),
    'D = B_acc(c=2, gm_dot)': lambda x, v, m: b.B_acc(x, v, m, 2., True),
    'D0 = B_acc(c=0, gm_dot)': lambda x, v, m: b.B_acc(x, v, m, 0., True),
    'A (c=2)': lambda x, v, m: geo.geo_acc(x, v, m, np.full(len(x), 2.), np.zeros(len(x), int)),
    'B2 (c=2)': lambda x, v, m: geo.geo_acc(x, v, m, np.full(len(x), 2.), np.full(len(x), 2)),
    'B1 (c=2)': lambda x, v, m: geo.geo_acc(x, v, m, np.full(len(x), 2.), np.full(len(x), 1)),
    'B1 (c=10)': lambda x, v, m: geo.geo_acc(x, v, m, np.full(len(x), 10.), np.full(len(x), 1)),
}

if __name__ == '__main__':
    X, W, m = unit_states(300, 2132); Am = design(X, W, m)
    print('design rank', np.linalg.matrix_rank(Am), 'of 12; singular values min/max', *np.linalg.svd(Am, compute_uv=False)[[-1, 0]])
    out = {}
    for name, f in RULES.items():
        analytic = name.startswith(('EIH', 'D'))
        for eps in ((1e-3, 1e-4) if analytic else (0.02, 0.01)):
            y = extract(f, X, W, m, eps); c, err, rk, rel, _ = fit(Am, y)
            key = f'{name} | eps0={eps}'
            out[key] = dict(coef=dict(zip(NAMES, c.tolist())), err=dict(zip(NAMES, err.tolist())), rel_resid=rel, rank=int(rk),
                            minus_EIH=dict(zip(NAMES, (c - EIH).tolist())))
            print(f'{key:38s} rel.resid {rel:.1e}  ' + ' '.join(f'{k}={v:+.5f}' for k, v in zip(NAMES, c)))
            print(f'{"":38s} max err {err.max():.1e}  minus EIH: ' + ' '.join(f'{v:+.4f}' for v in c - EIH))
    json.dump(out, open('<local-path>', 'w'), indent=1)
