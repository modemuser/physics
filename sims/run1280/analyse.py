"""Run 1280 part 2: the exact rule at every place, the frozen interior chain, and own-place recursions. Exact, T=8192."""
import json, importlib.util, sys
import numpy as np
spec = importlib.util.spec_from_file_location("q", "<local-path>")
q = importlib.util.module_from_spec(spec); spec.loader.exec_module(q)
T = q.T
FN = {"NAND": lambda a, b: 1 - (a & b), "NOR": lambda a, b: 1 - (a | b), "AND": lambda a, b: a & b, "OR": lambda a, b: a | b, "XOR": lambda a, b: a ^ b}
def lock(y):
    P = q.r.period_of(y[T - 1024:])
    if P is None: return None, None
    bad = [t for t in range(P, T) if y[t] != y[t - P]]
    return P, (bad[-1] + 1 if bad else 0)
def exact_from(pred, y, t_start):
    bad = np.nonzero(pred != y[t_start:])[0]
    return int(bad[-1] + 1 + t_start) if len(bad) else t_start
out = {}
for wiring in ["main", "mirror"]:
    for w in [1, 2, 3, 4, 5, 6, 7, 8, 16]:
        if wiring == "mirror" and w not in (1, 2, 4, 6): continue
        W, a = q.build(w, wiring, "main")
        W = W.astype(np.int8)
        sgn = -1 if wiring == "main" else 1             # leak direction: place m + sgn
        s0 = a if wiring == "main" else a + w - 1       # leaking-edge place of the stretch
        inward = -sgn                                    # direction into the stretch (the xor-term side is m - sgn*... see below)
        rec = {}
        # exact machine rule at every place, every tick >= 3, main wiring (shifts -1,1,-1): a(m,t)=a(m+1,t-3) xor g(a(m,t-2), a(m-1,t-1))
        # mirror: a(m,t)=a(m-1,t-3) xor g(a(m,t-2), a(m+1,t-1))
        ts = np.arange(3, T)
        kinds = np.zeros(W.shape[1], dtype=np.int8); kinds[a:a + w] = 1
        lo, hi = a - 40, a + w + 40
        ok = True
        for m in range(lo, hi):
            if wiring == "main": x, A, B = W[ts - 3, m + 1], W[ts - 2, m], W[ts - 1, m - 1]
            else: x, A, B = W[ts - 3, m - 1], W[ts - 2, m], W[ts - 1, m + 1]
            g = FN["NAND"](A, B) if kinds[m] else FN["NOR"](A, B)
            if not (W[3:, m] == (x ^ g)).all(): ok = False
        rec["machine_rule_exact_all_ticks_t>=3_places_a-40..a+w+40"] = bool(ok)
        # stretch places: constants and lock ticks
        chain = []
        for i in range(w):
            m = a + i
            P, L = lock(W[:, m]); chain.append({"i": i, "period": P, "locks_from": L, "ones_of_1024": int(W[T - 1024:, m].sum())})
        rec["stretch"] = chain
        # leak places
        leak = []
        for d in (1, 2, 3, 6, 12, 40):
            m = s0 + sgn * d
            P, L = lock(W[:, m]); leak.append({"d": d, "period": P, "locks_from": L, "ones_of_1024": int(W[T - 1024:, m].sum()), "first_period_block": W[L:L + (P or 0), m].tolist() if P else None})
        rec["leak"] = leak
        # own-place two-input recursions at s0 and at the leak places: all functions, delays 1..16, same place only
        own = {}
        for name, m in [("edge_place", s0)] + [("leak%d" % d, s0 + sgn * d) for d in (1, 3)]:
            y = W[:, m]; best = {}
            for fn, f in FN.items():
                cand = []
                for a_ in range(1, 17):
                    for b_ in range(a_, 17):
                        if a_ == b_ and fn == "XOR": continue
                        pred = f(y[16 - a_:T - a_], y[16 - b_:T - b_])
                        t0 = exact_from(pred, y, 16)
                        cand.append((t0, a_ + b_, a_, b_))
                cand.sort()
                best[fn] = {"earliest_t0": cand[0][0], "delays_at_earliest": [c[2:] for c in cand if c[0] == cand[0][0]][:4], "holds_by_tick_4096": len([c for c in cand if c[0] <= 4096])}
            own[name] = best
        rec["own_place_recursions"] = own
        # the neighbour recursion: edge place from its leak neighbour (one tick back) and itself (two ticks back), through the machine rule with the xor term fixed at its constant
        xt = W[:, s0 - sgn] if w > 1 else None   # the place whose stream is the machine rule's xor term for the edge place: m+1 for main
        if wiring == "main": xplace = s0 + 1
        else: xplace = s0 - 1
        xs = W[:, xplace]
        Pxs, Lxs = lock(xs)
        rec["xor_term_place_of_edge"] = {"place_offset_from_edge": int(xplace - s0), "period": Pxs, "locks_from": Lxs, "const_value": int(xs[-1]) if Pxs == 1 else None, "in_stretch": bool(a <= xplace < a + w)}
        if Pxs == 1:
            c = int(xs[-1]); nb = W[:, s0 + sgn]
            gg = (lambda A, B: c ^ (1 - (A & B)))
            t = np.arange(16, T)
            pred = gg(nb[t - 1], W[t - 2, s0])
            rec["edge_place_is_(c xor NAND)(left neighbour one tick back, itself two ticks back)"] = {"c": c, "exact_from_tick": exact_from(pred, W[:, s0], 16) if False else int(np.nonzero(pred != W[16:, s0])[0][-1] + 17) if (pred != W[16:, s0]).any() else 16}
        out[f"w={w},{wiring}"] = rec
        print(f"w={w} {wiring}", json.dumps({"machine_rule": rec["machine_rule_exact_all_ticks_t>=3_places_a-40..a+w+40"], "xor": rec["xor_term_place_of_edge"], "edge_nb": rec.get("edge_place_is_(c xor NAND)(left neighbour one tick back, itself two ticks back)"), "own_edge_NAND": own["edge_place"]["NAND"]["earliest_t0"], "own_leak1_NAND": own["leak1"]["NAND"]["earliest_t0"], "own_leak1_NAND_delays": own["leak1"]["NAND"]["delays_at_earliest"], "leak1": rec["leak"][0]["period"], "leak1_lock": rec["leak"][0]["locks_from"]}), flush=True)
json.dump(out, open("<local-path>", "w"), indent=1)
