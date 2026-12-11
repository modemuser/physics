import numpy as np
rng = np.random.default_rng(1172); Ncell = 4000; w = 4; T = 4_000_000
def run(marked, V):
    shift = 0; pos = 0; wait = 0; lab = 0
    sh = rng.random(T) < V
    for t in range(T):
        s = 1 if sh[t] else 0
        if wait > 0:
            wait -= 1; pos += s; lab += s          # carried with the pattern while it waits
        else:
            pos += 1; lab += 1
            if s == 0 and marked[(pos - shift) % Ncell]: wait = w   # it has come to a new cell of the pattern
        shift += s
    return lab / T
for c, rho in ((0.5, 0.25), (0.8, 0.0625)):
    marked = np.zeros(Ncell, bool); marked[rng.choice(Ncell, int(round(rho * Ncell)), replace=False)] = True   # one set, exact share
    for V in (0.0, 0.02, 0.05, 0.1):
        v = run(marked, V); c0 = 1 / (1 + rho * w); form = V + (1 - V) * c0 / (c0 + (1 - c0) * (1 - V))
        print("c = %.2f, V = %.2f: speed %.5f; formula %.5f; (speed - c)/V %s; 1 - c^2 = %.3f" % (c0, V, v, form, "%.4f" % ((v - c0) / V) if V > 0 else "-", 1 - c0 ** 2))
