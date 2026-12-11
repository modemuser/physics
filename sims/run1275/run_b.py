"""Run 1275 part B (added after S2 failed as worded, same round): the start that S2 meant read exactly.
All bits on the NOR side (its still state), all ticks in the NAND stretch (its five-tick clock).
In the labelling that calls the NOR side the other way round (AND form there) this is the empty state."""
import json, importlib.util, numpy as np
spec = importlib.util.spec_from_file_location("r", "<local-path>")
r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
out = {}
T = 4096
for w in [1, 2, 3, 4, 8, 16]:
    L = w + 2 * T + 64; a = T + 32
    kinds = np.zeros(L, dtype=np.uint8); kinds[a:a + w] = 1
    x0 = np.ones((L, 3), dtype=np.uint8); x0[a:a + w] = 0
    W, _ = r.run_line(L, kinds, x0, T)
    bg = np.ones((T, L), dtype=np.uint8)
    bg[:, a:a + w] = r.uniform_written(1, T, (0, 0, 0))[:, None]
    D = W != bg
    edges = []
    for t in [4, 16, 64, 256, 1024, 2048, 4095]:
        idx = np.nonzero(D[t])[0]
        edges.append([t, int(idx.min() - a) if len(idx) else None, int(idx.max() - (a + w - 1)) if len(idx) else None, int(len(idx))])
    st = {}
    for d in [-200, -50, -10, -1, 1, 10, 50]:
        i = a + d if d < 0 else a + w - 1 + d
        s = W[T - 1024:, i]
        st[str(d)] = {"ones": int(s.sum()), "of": 1024, "period": r.period_of(s)}
    s = W[T - 1024:, a]; st["inside0"] = {"ones": int(s.sum()), "of": 1024, "period": r.period_of(s)}
    # does the stretch keep its five-tick clock?
    inside_clock = [int(D[t, a:a + w].sum()) for t in [1, 4, 16, 64, 256, 1024, 4095]]
    out[f"w={w}"] = {"edges_[t,left,right,count]": edges, "streams": st, "inside_differs_from_clock": inside_clock}
    print(w, edges, inside_clock, st, flush=True)
json.dump(out, open("<local-path>", "w"), indent=1)
