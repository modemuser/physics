"""Run 1259, E3(c) redone for 300 to 340 doublings (our later recollection, a guess); 500 kept as a second case.
Two readings of T: (i) T = number of layers (one wrap of 2/9 rad a layer); (ii) T = a count near 2^n or (3/2)^n
(for example the gates of the last layer). Arithmetic only; no physical numbers."""
import json, mpmath as mp
mp.mp.dps = 400
eps = 1 / (9 * mp.pi)                      # 2/9 rad in turns
dist = lambda T: abs(mp.frac(T * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2)   # misclosure in turns
out = {}
# (i) T = layers
rows = [{"T": T, "misclosure_turns": float(dist(T)), "grain_2^-T": float(mp.mpf(2) ** -T),
         "grain_(3/2)^-T": float(mp.mpf(1.5) ** -T)} for T in list(range(300, 341)) + [500]]
best_in = min(range(300, 341), key=dist)
best_upto = min(range(1, 341), key=dist)
out["layers"] = {"rows": rows, "best_T_in_300_340": {"T": best_in, "misclosure_turns": float(dist(best_in))},
                 "best_T_le_340": {"T": best_upto, "misclosure_turns": float(dist(best_upto))},
                 "T_500": float(dist(500))}
# continued fraction of 9 pi far enough to pass 2^345
x = 9 * mp.pi; a = []; y = x
for _ in range(400):
    q = int(mp.floor(y)); a.append(q); y = 1 / (y - q)
p0, q0, p1, q1 = 1, 0, a[0], 1; conv = [(p1, q1)]
for t in a[1:]:
    p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0; conv.append((p1, q1))
    if p1 > 2 ** 520: break
# (ii) T near a power: for each n in 300..340 and 500, closest convergent T and the closing it gives
def near(base, n):
    target = mp.mpf(base) ** n
    T, W = min(conv, key=lambda c: abs(mp.log(c[0]) - mp.log(target)))
    return {"n": n, "power_log10": float(mp.log10(target)), "nearest_convergent_T_log10": float(mp.log10(T)),
            "T_over_power": float(T / target), "misclosure_turns_at_that_T": float(dist(T)),
            "misclosure_times_T": float(dist(T) * T)}
out["powers"] = {"2": [near(2, n) for n in list(range(300, 341)) + [500]],
                 "3/2": [near(1.5, n) for n in list(range(300, 341)) + [500]]}
# any convergent within 1% of 2^n or (3/2)^n for n in 300..340 (and 500)?
hits = []
for base in (2, 1.5):
    for n in list(range(300, 341)) + [500]:
        tgt = mp.mpf(base) ** n
        for T, W in conv:
            if abs(T / tgt - 1) < 0.01: hits.append({"base": str(base), "n": n, "T_over_power": float(T / tgt)})
out["convergents_within_1pct_of_a_power"] = hits
# how many convergents lie in the 2^300..2^340 range (spacing): chance of a 1% hit
inrange = [c for c in conv if 2 ** 300 <= c[0] <= 2 ** 340]
out["convergents_between_2^300_and_2^340"] = len(inrange)
out["partial_quotients_used"] = len(conv)
# best closing reachable with any T <= 2^n: about 1/T_max; compare with the last layer's grain 2^-n (one gate)
cmp = []
for n in [300, 310, 320, 330, 340, 500]:
    Tmax = [c for c in conv if c[0] <= 2 ** n][-1][0]
    cmp.append({"n": n, "best_T_le_2^n_log2": float(mp.log(Tmax, 2)), "misclosure_turns_log2": float(mp.log(dist(Tmax), 2)),
                "one_gate_of_2^n_log2": -n})
out["closing_with_T_up_to_2^n"] = cmp
json.dump(out, open("e3c_300.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "powers"}, indent=0)[:3500])
print("powers 2 sample", out["powers"]["2"][:3], out["powers"]["2"][-1])
