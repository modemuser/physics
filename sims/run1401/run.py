"""Run 1401: a doubling layer of plain NORs in signed counts. Every pattern counted; whole numbers only."""
import itertools
import json


def nor(a, b):
    return 1 if (a == 0 and b == 0) else 0


def sgn(b):
    return 1 - 2 * b


def second(w, j, N):
    i = j >> 1
    if w == "a1":
        return (i + 1) % N
    if w == "a2":
        return (i - 1) % N if j % 2 == 0 else (i + 1) % N
    if w == "a4":
        return (3 * i + 1) % N
    raise ValueError(w)


def cross(w, s, N):
    if w in ("a1", "a2"):
        return sum(s[i] * s[(i + 1) % N] for i in range(N))
    return sum(s[i] * s[(3 * i + 1) % N] for i in range(N))


out = {}
for w, sizes in (("a1", range(2, 13)), ("a2", range(2, 13)), ("a4", (2, 4, 8, 16))):
    ok = True
    cases = 0
    read_twice = True
    balanced = 0
    balanced_min = None
    balanced_kept = 0
    for N in sizes:
        # every old wire read twice as first and twice as second
        firsts = [j >> 1 for j in range(2 * N)]
        seconds = [second(w, j, N) for j in range(2 * N)]
        read_twice &= all(firsts.count(i) == 2 and seconds.count(i) == 2 for i in range(N))
        for bits in itertools.product((0, 1), repeat=N):
            s = [sgn(b) for b in bits]
            T = sum(s)
            new = [nor(bits[j >> 1], bits[second(w, j, N)]) for j in range(2 * N)]
            T2 = sum(sgn(b) for b in new)
            C = cross(w, s, N)
            ok &= T2 == N - 2 * T - C
            cases += 1
            if T == 0:
                balanced += 1
                balanced_min = T2 if balanced_min is None else min(balanced_min, T2)
                balanced_kept += T2 == 0
    out[w] = {"sizes": list(sizes), "patterns": cases, "every_wire_read_twice_each_way": bool(read_twice),
              "T_new_is_N_minus_2T_minus_C_for_all": bool(ok), "balanced_patterns": balanced,
              "smallest_new_count_from_a_balanced_layer": balanced_min, "balanced_layers_handed_on_balanced": balanced_kept}
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
