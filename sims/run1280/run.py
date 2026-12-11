"""Run 1280: does a NAND stretch run a two-input recursion? numpy only, exact, no chance."""
import json, importlib.util, sys, itertools
import numpy as np
spec = importlib.util.spec_from_file_location("r", "<local-path>")
r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
T = 8192; TAIL = T // 2; D = 16
NAMES = {(1,1,1,0): "NAND", (1,0,0,0): "NOR", (0,0,0,1): "AND", (0,1,1,1): "OR", (0,1,1,0): "XOR", (1,0,0,1): "XNOR"}
# table order: index 2A+B -> value ; NAND: 11->0 : (1,1,1,0)

def build(w, wiring="main", turn="main"):
    if wiring == "mirror":
        r.SH[:] = [1, -1, 1]
    else:
        r.SH[:] = [-1, 1, -1]
    r.PI[:] = [1, 2, 0] if turn == "main" else [2, 0, 1]
    L = w + 2 * T + 64; a = T + 32
    kinds = np.zeros(L, dtype=np.uint8); kinds[a:a + w] = 1
    x0 = np.ones((L, 3), dtype=np.uint8); x0[a:a + w] = 0
    W, _ = r.run_line(L, kinds, x0, T)
    return W, a

def search(W, m, lo, hi, D=D, offs=range(-2, 3)):
    """all (a,u,b,v) with a<=b, delays 1..D, offsets u,v, and a total function table y[t]=f(A,B) for t>=TAIL.
    returns list of dicts with exact t0 (last violation + 1 against the tail's table, over t in D..T-1)."""
    y = W[:, m].astype(np.int8); hits = []
    ts = np.arange(D, T)
    for a in range(1, D + 1):
        for b in range(a, D + 1):
            for u in offs:
                A = W[ts - a, m + u].astype(np.int8)
                for v in offs:
                    if (a, u) == (b, v): continue
                    B = W[ts - b, m + v].astype(np.int8)
                    idx = 2 * A + B
                    tab = []
                    ok = True
                    tl = idx[TAIL - D:]; yt = y[TAIL:]
                    for c in range(4):
                        vals = yt[tl == c]
                        if len(vals) == 0: tab.append(-1)
                        elif vals.min() == vals.max(): tab.append(int(vals[0]))
                        else: ok = False; break
                    if not ok: continue
                    seen = [c for c in range(4) if tab[c] != -1]
                    cons = [nm for tb, nm in NAMES.items() if all(tb[c] == tab[c] for c in seen)]
                    # degenerate: the seen combos are explained by a constant or a copy of one input
                    def explained(f): return all(f(c) == tab[c] for c in seen)
                    deg = (explained(lambda c: 0) or explained(lambda c: 1) or explained(lambda c: c >> 1) or explained(lambda c: c & 1)
                           or explained(lambda c: 1 - (c >> 1)) or explained(lambda c: 1 - (c & 1)))
                    if len(seen) < 3 and not deg:
                        pass
                    # exact t0 against the named gate if consistent, else against the seen table
                    for nm in (cons if cons else [None]):
                        tb = [t for t, n in NAMES.items() if n == nm][0] if nm else None
                        if tb is None: continue
                        pred = np.array(tb, dtype=np.int8)[idx]
                        bad = np.nonzero(pred != y[D:])[0]
                        t0 = int(ts[bad[-1]] + 1) if len(bad) else D
                        hits.append({"fn": nm, "seen": len(seen), "a": a, "du": u, "b": b, "dv": v, "t0": t0, "degenerate": bool(deg)})
    return hits

def summarize(hits):
    nd = [h for h in hits if not h["degenerate"]]
    out = {"n_nondegenerate": len(nd)}
    for fn in ["NAND", "NOR"]:
        s = sorted([h for h in nd if h["fn"] == fn], key=lambda h: (h["t0"], h["a"] + h["b"]))
        out[fn] = s[:6]
        out[fn + "_count"] = len([h for h in nd if h["fn"] == fn])
        out[fn + "_min_t0"] = min([h["t0"] for h in nd if h["fn"] == fn], default=None)
        out[fn + "_from_start(t0<=16)"] = len([h for h in nd if h["fn"] == fn and h["t0"] <= 16])
    return out

if __name__ == "__main__":
    cfgs = json.loads(sys.argv[1])
    res = {}
    for c in cfgs:
        w, wiring, turn = c
        W, a = build(w, wiring, turn)
        left = (wiring != "mirror") and True
        key = f"w={w},{wiring},{turn}"
        # settled streams at a few places
        info = {}
        for name, m in ([("stretch_%d" % i, a + i) for i in range(w)] + [("left%d" % d, a - d) for d in (1, 2, 3, 6, 12)] + [("right%d" % d, a + w - 1 + d) for d in (1, 2, 3, 6, 12)]):
            s = W[T - 1024:, m]
            P = r.period_of(s); full = W[:, m]
            settle = None
            if P is not None:
                badt = [t for t in range(P, T) if full[t] != full[t - P]]
                settle = (badt[-1] + 1) if badt else 0
            info[name] = {"ones": int(s.sum()), "of": 1024, "period": P, "locks_from_tick": settle}
        targets = [("stretch_%d" % i, a + i) for i in range(w)] + [("left%d" % d, a - d) for d in (1, 2, 3, 6)] + [("right%d" % d, a + w - 1 + d) for d in (1, 2)]
        if w > 6: targets = [t for t in targets if t[0].startswith(("left", "right")) or t[0] in ("stretch_0", "stretch_%d" % (w - 1))]
        sres = {}
        for name, m in targets:
            h = search(W, m, 0, 0)
            sres[name] = summarize(h)
        res[key] = {"streams": info, "search": sres}
        print(key, json.dumps({k: (v["NAND_count"], v["NAND_min_t0"], v["NOR_count"], v["NOR_min_t0"]) for k, v in sres.items()}), flush=True)
        json.dump(res, open(f"<local-path>]}.json", "w"), indent=1)
