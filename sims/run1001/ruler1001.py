"""Run 1001: does the ruler survive a conversion chance that depends on the heat nearby?

One cell and a reservoir, as in the one-cell example of the Lean files. Each step, each of W walkers lands in the
cell with chance 1/2, as a tick; then it converts to heat with chance q.
  absorber:  q = k, always.
  clocked:   q = k * c / (c + h_prev), h_prev = heat walkers in the cell at the previous step, c = mean heat count
             (so the chance is paced by the heat that is there, around the same mean).
The ruler reads heat pairs over all pairs. With independent type coins E[heat pairs] = theta^2 E[pairs], theta the
heat fraction (Lean: exact for the absorber). Measured: R = E[h(h-1)] / (theta^2 E[m(m-1)]),  theta = E[h]/E[m].
R = 1 means the ruler is H^2; R - 1 is its relative error."""
import numpy as np, json, os, time
rng = np.random.default_rng(1001); OUT = {}
k = 0.5; steps = 400_000
for W in (4, 16, 64, 256, 1024):
    for rule in ("absorber", "clocked"):
        t0 = time.time()
        m = rng.binomial(W, 0.5, size=steps)
        c = k * W / 2 * (1.0 if rule == "absorber" else 0.72)       # rough mean heat count; refined below for clocked
        if rule == "absorber":
            h = rng.binomial(m, k)
        else:
            for _ in range(3):                                         # settle c at the realised mean heat count
                h = np.empty(steps, dtype=np.int64); hp = int(round(c))
                u = rng.random(steps)
                for i in range(steps):
                    q = k * c / (c + hp)
                    hp = rng.binomial(m[i], q); h[i] = hp
                c = h.mean()
        th = h.mean() / m.mean()
        R = (h * (h - 1.0)).mean() / (th ** 2 * (m * (m - 1.0)).mean())
        # error bar from 20 blocks
        B = 20; hb = h.reshape(B, -1); mb = m.reshape(B, -1)
        Rb = [(a * (a - 1.0)).mean() / ((a.mean() / b.mean()) ** 2 * (b * (b - 1.0)).mean()) for a, b in zip(hb, mb)]
        se = float(np.std(Rb) / np.sqrt(B))
        OUT[f"W{W}_{rule}"] = dict(theta=float(th), mean_heat=float(h.mean()), R=float(R), se=se)
        print(f"1001 W={W:5d} {rule:8s}: mean walkers in the cell {m.mean():7.1f}, mean heat {h.mean():7.2f}, heat fraction {th:.4f}; "
              f"R - 1 = {R - 1:+.5f} +- {se:.5f};  (R - 1) x mean heat = {(R - 1) * h.mean():+.3f}   [{time.time() - t0:.0f} s]", flush=True)
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res1001.json"), "w"), indent=1)
