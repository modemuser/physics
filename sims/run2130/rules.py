"""run2130 common code: rules of motion (swappable), RK4 driver that stores trajectories,
the 1PN conserved quantities of the harmonic-gauge EIH system, and the periastron estimator.

An acceleration function has the signature acc(x, v, m) -> a with shapes (K,2,2), (K,2,2), (K,2):
K binaries, 2 bodies, 2 plane components. Any new rule (e.g. run2129's full geodesic) can be
added to RULES without touching the drivers."""
import sys, numpy as np
sys.path.insert(0, '<local-path>')
import batch  # run2128: eih_acc, B_acc, static_acc (read only)

def static_rule_acc(x, v, m):
    """run2123's static rule: each body follows the geodesic of the other's static modem metric,
    no boost, no source factor, no acceleration term (same dynamics as H = N sqrt(m^2 + p^2/psi^4))."""
    K = len(x); a = np.zeros_like(x); z = np.zeros((K, 1))
    for i, j in ((0, 1), (1, 0)):
        xr = np.hstack([x[:, i] - x[:, j], z]); vr = np.hstack([v[:, i], z])
        a[:, i] = batch.static_acc(xr, vr, m[:, j])[:, :2]
    return a

def static2123_acc(x, v, m):
    """run2123's static rule exactly (H_a = N_b sqrt(m_a^2 + p_a^2/psi_b^4), u_b = m_b/(2|x_a - x_b|), x_b(t) moving):
    the geodesic of the instantaneous static metric INCLUDING its time change through the source's motion,
    d_t = -v_b . grad. For g_00 = -N^2, g_ij = A delta_ij (A = psi^4) the extra coordinate acceleration is
      a_extra = v_a [ d_t N/N - d_t A/A + v_a^2 d_t A/(2 N^2) ]."""
    a = static_rule_acc(x, v, m)
    for i, j in ((0, 1), (1, 0)):
        d = x[:, i] - x[:, j]; r = np.linalg.norm(d, axis=1); u = m[:, j] / (2 * r)
        gu = -(m[:, j] / 2)[:, None] * d / r[:, None] ** 3
        dtu = -(v[:, j] * gu).sum(1); psi = 1 + u; N = (1 - u) / (1 + u)
        dtN = -2 * dtu / psi ** 2; dtA = 4 * psi ** 3 * dtu; A = psi ** 4
        v2 = (v[:, i] * v[:, i]).sum(1)
        a[:, i] += v[:, i] * (dtN / N - dtA / A + v2 * dtA / (2 * N ** 2))[:, None]
    return a

RULES = {
    'EIH':    lambda x, v, m: batch.eih_acc(x, v, m),
    'D2':     lambda x, v, m: batch.B_acc(x, v, m, 2., True),   # the rule under test
    'B0':     lambda x, v, m: batch.B_acc(x, v, m, 0., False),  # boosted field, no source factor, no d_t term
    'static_nodt': static_rule_acc,                             # run2123's metric with its time change dropped (SLIP: first used as 'static')
    'static': static2123_acc,                                   # run2123's rule exactly
}

def initial(m1, m2, a, e):
    """apastron on the x axis, Newtonian centre of mass at rest at the origin (as batch.run)"""
    m1, m2, a, e = [np.atleast_1d(np.asarray(z, float)) for z in (m1, m2, a, e)]
    K = len(m1); M = m1 + m2; ra = a * (1 + e); vrel = np.sqrt(M * (1 - e) / (a * (1 + e)))
    x = np.zeros((K, 2, 2)); v = np.zeros((K, 2, 2))
    x[:, 0, 0] = -m2 / M * ra; x[:, 1, 0] = m1 / M * ra
    v[:, 0, 1] = -m2 / M * vrel; v[:, 1, 1] = m1 / M * vrel
    return x, v, np.stack([m1, m2], 1)

def integrate(acc, x, v, m, dt, n, every=1, progress=None):
    """RK4, dt per binary (K,). Returns stored X, V of shape (n//every+1, K, 2, 2), t (.., K)."""
    D = np.asarray(dt, float)[:, None, None]; f = lambda x, v: acc(x, v, m)
    ns = n // every + 1; X = np.empty((ns,) + x.shape); V = np.empty_like(X)
    X[0] = x; V[0] = v; k = 1
    for s in range(1, n + 1):
        k1x, k1v = v, f(x, v)
        k2x, k2v = v + D / 2 * k1v, f(x + D / 2 * k1x, v + D / 2 * k1v)
        k3x, k3v = v + D / 2 * k2v, f(x + D / 2 * k2x, v + D / 2 * k2v)
        k4x, k4v = v + D * k3v, f(x + D * k3x, v + D * k3v)
        x = x + D / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); v = v + D / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
        if s % every == 0: X[k] = x; V[k] = v; k += 1
        if progress and s % 4000 == 0: progress(s / n)
    t = np.arange(ns)[:, None] * (np.asarray(dt, float)[None, :] * every)
    return X, V, t

def conserved(X, V, m):
    """1PN harmonic-gauge EIH integrals (Blanchet, Living Rev. Rel. 17 (2014) 2, eq. (4.4) at 1PN;
    = Noether integrals of the EIH Lagrangian). Shapes X,V: (T,K,2,2); m: (K,2).
      P = sum_a m_a v_a (1 + v_a^2/2 - m_b/(2r)) - (m1 m2/(2r)) (n.v1 + n.v2) n
      G = sum_a m_a x_a (1 + v_a^2/2 - m_b/(2r))
      E = sum_a [m_a v_a^2/2 + 3/8 m_a v_a^4] - m1 m2/r
          + m1 m2/(2r) [3(v1^2 + v2^2) - 7 v1.v2 - (n.v1)(n.v2)] + m1 m2 (m1 + m2)/(2 r^2)
    Also returns the Newtonian P_N = sum m v and G_N = sum m x."""
    d = X[:, :, 0] - X[:, :, 1]; r = np.linalg.norm(d, axis=-1); n = d / r[..., None]
    m1 = m[None, :, 0]; m2 = m[None, :, 1]; v1 = V[:, :, 0]; v2 = V[:, :, 1]
    v1s = (v1 * v1).sum(-1); v2s = (v2 * v2).sum(-1)
    f1 = 1 + v1s / 2 - m2 / (2 * r); f2 = 1 + v2s / 2 - m1 / (2 * r)
    nv1 = (n * v1).sum(-1); nv2 = (n * v2).sum(-1)
    P = (m1 * f1)[..., None] * v1 + (m2 * f2)[..., None] * v2 - (m1 * m2 / (2 * r) * (nv1 + nv2))[..., None] * n
    G = (m1 * f1)[..., None] * X[:, :, 0] + (m2 * f2)[..., None] * X[:, :, 1]
    E = (m1 * v1s / 2 + m2 * v2s / 2 + 3 / 8 * (m1 * v1s ** 2 + m2 * v2s ** 2) - m1 * m2 / r
         + m1 * m2 / (2 * r) * (3 * (v1s + v2s) - 7 * (v1 * v2).sum(-1) - nv1 * nv2)
         + m1 * m2 * (m1 + m2) / (2 * r ** 2))
    PN = m1[..., None] * v1 + m2[..., None] * v2
    GN = m1[..., None] * X[:, :, 0] + m2[..., None] * X[:, :, 1]
    return dict(P=P, G=G, E=E, PN=PN, GN=GN, r=r, rel=-d)

def periastra(t, rel):
    """batch.run's estimator: discrete minima of r, parabolic refinement of the angle and time.
    t: (T,), rel: (T,2) relative vector (body 2 - body 1). Returns times and angles of periastra."""
    r = np.hypot(rel[:, 0], rel[:, 1]); ang = np.unwrap(np.arctan2(rel[:, 1], rel[:, 0]))
    i = np.where((r[1:-1] < r[:-2]) & (r[1:-1] <= r[2:]))[0] + 1
    y0, y1, y2 = r[i - 1], r[i], r[i + 1]; o = 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2)
    p = ang[i] + o * (ang[i + 1] - ang[i - 1]) / 2
    tp = t[i] + o * (t[i + 1] - t[i - 1]) / 2
    return tp, p
