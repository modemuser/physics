"""Run 1147: six events with link lengths from rules, against the true straightest paths (see lab_notes.md)."""
import os, json, numpy as np
S9 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1139", "six1139.py")
exec(open(S9).read().split("res = []")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % S9)); HERE = os.path.dirname(os.path.abspath(__file__))
def d2metric(x, m, h):
    out = np.zeros((4, 4, 4, 4))                     # out[c, d, a, b] = d_c d_d g_ab
    for c in range(1, 4):
        e = np.zeros(4); e[c] = h; out[c] = (dmetric(x + e, m) - dmetric(x - e, m)) / (2 * h)
    return out
def dmetric_fd(x, m, h):
    out = np.zeros((4, 4, 4))
    for c in range(1, 4):
        e = np.zeros(4); e[c] = h; out[c] = (metric(x + e, m) - metric(x - e, m)) / (2 * h)
    return out
def d2metric_fd(x, m, h):
    out = np.zeros((4, 4, 4, 4)); g0 = metric(x, m); E = np.eye(4) * h
    for c in range(1, 4):
        for d_ in range(1, 4):
            out[c, d_] = (metric(x + E[c] + E[d_], m) - metric(x + E[c] - E[d_], m) - metric(x - E[c] + E[d_], m) + metric(x - E[c] - E[d_], m)) / (4 * h * h)
    return out
def full_rule(p, q, m, fd):
    mid = (p + q) / 2; D = q - p; g = metric(mid, m); h = np.abs(D[1:]).max() if fd else 1e-4
    dg = dmetric_fd(mid, m, h) if fd else dmetric(mid, m); d2 = d2metric_fd(mid, m, h) if fd else d2metric(mid, m, h)
    t = dg.transpose(1, 0, 2) + dg.transpose(1, 2, 0) - dg; Gl = 0.5 * t          # Gl[f, a, b] = Gamma_f,ab (index down)
    GD = np.einsum('fab,a,b->f', Gl, D, D); second = 0.5 * np.einsum('cdab,a,b,c,d', d2, D, D, D, D); slopes = GD @ np.linalg.inv(g) @ GD
    return D @ g @ D + (second - slopes) / 12, D @ g @ D + second / 12
out = []
for s in (1.0, 0.5, 0.25):
    m = 1.0; g0 = metric(P0, m); E = np.diag(1 / np.sqrt(np.abs(np.diag(g0)))); xi = s * XI; pts = [expmap(P0, E @ x, m) for x in xi]; n = 6
    S = {k: np.zeros((n, n)) for k in "tabcef"}
    for i in range(n):
        for j in range(i + 1, n):
            p, q = pts[i], pts[j]; D = q - p
            v = dict(t=interval(p, q, m), a=D @ metric((p + q) / 2, m) @ D, b=D @ (metric(p, m) + metric(q, m)) @ D / 2)
            v['e'], v['c'] = full_rule(p, q, m, False); v['f'], _ = full_rule(p, q, m, True)
            for k in S: S[k][i, j] = S[k][j, i] = v[k]
    mt = mismatch(S['t']); iu = np.triu_indices(n, 1); row = dict(s=s, true=mt)
    print("s = %g: true disagreement %+.5e" % (s, mt))
    for k, name in (("a", "middle of the link"), ("b", "mean of the two ends"), ("c", "second difference only"), ("e", "full rule, exact slopes"), ("f", "full rule, differences")):
        miss = np.abs((S[k] - S['t'])[iu] / S['t'][iu]).max(); r = mismatch(S[k]) / mt; row[k] = [float(miss), float(r)]
        print("   %-26s worst miss of a link %.2e of itself; disagreement over the true one %.4f" % (name, miss, r))
    out.append(row)
json.dump(out, open(os.path.join(HERE, "res.json"), "w"), indent=1)
