"""Run 940 checks: fire-set tuning residuals; vectorised race_stats vs a slow per-start loop."""
import numpy as np, race940 as rc
worst = 0
for N in (3, 8):
    for T in rc.TGRID:
        tb, got, tgt = rc.tables(N, T)
        worst = max(worst, np.max((tgt - got) / tgt))
        assert np.all(got <= tgt + 1e-15)
        assert np.allclose(rc.WORD_P[tb].reshape(N, -1).sum(1) if False else [rc.WORD_P[t].sum() for t in tb], got)
print("worst relative tuning residual", worst)
print("cold bits per outcome N=3, T=4/62/3000:", [np.round(rc.zeros_profile(3, T), 2).tolist() for T in (4, 62, 3000)])
print("cold bits per outcome N=8, T=3000:", np.round(rc.zeros_profile(8, 3000), 2).tolist())
# slow loop check
rng = np.random.default_rng(1)
n, C, N = 400, 3, 3
F = rng.random((n, C, N)) < np.array([0.05, 0.08, 0.03])
F[50:60, 0, 1] = True; F[100:104, 1, :2] = True    # clusters and ties
st = rc.race_stats(F)
for c in range(C):
    single = F[:, c].sum(1) == 1
    u = np.flatnonzero(single)
    gs = np.zeros(N); durs = 0
    for s in range(u[-1] + 1):
        e = u[u >= s][0]; w = np.argmax(F[e, c]); gs[w] += 1; durs += e - s + 1
    w_seq = np.argmax(F[u, c], 1)
    rep = np.zeros(N); nmk = np.zeros(N)
    for a, b in zip(w_seq[:-1], w_seq[1:]):
        nmk[a] += 1; rep[a] += a == b
    assert np.allclose(st["gapsum"][c], gs) and np.isclose(st["durs"][c], durs)
    assert np.allclose(st["rep"][c], rep) and np.allclose(st["nmk"][c], nmk)
    assert np.allclose(st["b2b"][c], np.bincount(w_seq, minlength=N))
    assert np.allclose(st["entries"][c], (F[1:, c] & ~F[:-1, c]).sum(0))
# delta path vs manual subsample
R = 2
Fd = rng.random((64, R, N)) < 0.2
sd = rc.race_stats_delta(Fd, R, 4)
man = sum(rc.race_stats(Fd[o::4])["gapsum"] for o in range(4))
assert np.allclose(sd["gapsum"], man)
print("race_stats matches slow loop; delta path matches manual subsampling")
