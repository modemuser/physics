"""run2144 zoo. (a) finite seeds on a plate large enough that nothing wraps: all placements of up to 3 roots in a 3x3
patch (roots reduced by Gram matrix: the dynamics depends on the seed's Gram matrix only), and 10^5 random seeds of up to
6 roots in a 4x4 patch. Each is classified: dies / bounded (still life, oscillator, glider candidates) / grows.
(b) wallpapers: random plates on small tori (3, 4, 5, 6), alphabet E8 or one A2: dead, still, oscillator (period), travelling
(state after q ticks = a shifted copy), or no return within the window.
(c) extra soups: L = 60 (not a power of two) and L = 64 to 2000 ticks, roots in use against time; one-root soups."""
import itertools, sys, time
import numpy as np
from life import *

PR = Progress(); T0 = time.time()
A = 0


def extents(S):
    """per item: (xmin, xmax, ymin, ymax, population); -1s if empty. Plate must not wrap."""
    o = occ(S); B, L, _ = o.shape
    rx = o.any(2); ry = o.any(1); pop = o.reshape(B, -1).sum(1)
    ar = np.arange(L)
    xmin = np.where(rx, ar, L).min(1); xmax = np.where(rx, ar, -1).max(1)
    ymin = np.where(ry, ar, L).min(1); ymax = np.where(ry, ar, -1).max(1)
    return xmin, xmax, ymin, ymax, pop


def classify_finite(seeds_xyr, P, T, label):
    """seeds_xyr: list of lists of (x, y, root index). Returns counts per neighbourhood."""
    B = len(seeds_xyr); out = {}
    for nb in NBH:
        cnt = dict(seeds=B, dies=0, bounded=0, grows_one_pixel_a_tick_on_every_side=0, other=0)
        pops = []; ex = dict(min_pop_at_T=None, max_pop_at_T=None)
        for c0 in range(0, B, 20000):
            chunk = seeds_xyr[c0:c0 + 20000]; n = len(chunk)
            S = np.zeros((n, P, P, 8), np.int16); off = (P - 4) // 2
            for i, sd in enumerate(chunk):
                for x, y, r in sd:
                    S[i, off + x, off + y] = R16[r]
            e0 = extents(S); exact = np.ones(n, bool); died = np.zeros(n, bool)
            for t in range(1, T + 1):
                S = step(S, nb); e = extents(S)
                died |= e[4] == 0
                exact &= (e[0] == e0[0] - t) & (e[1] == e0[1] + t) & (e[2] == e0[2] - t) & (e[3] == e0[3] + t)
            cnt["dies"] += int(died.sum()); cnt["grows_one_pixel_a_tick_on_every_side"] += int(exact.sum())
            cnt["other"] += int((~died & ~exact).sum())
            pops.append(e[4])
            for key, fn in (("min_pop_at_T", np.argmin), ("max_pop_at_T", np.argmax)):
                i = int(fn(e[4])); v = int(e[4][i])
                if ex[key] is None or (v < ex[key]["population"] if key.startswith("min") else v > ex[key]["population"]):
                    ex[key] = dict(population=v, seed=[[x, y, [int(q) for q in R16[r]]] for x, y, r in chunk[i]])
        pops = np.concatenate(pops)
        cnt.update(ticks=T, population_at_T=dict(min=int(pops.min()), median=float(np.median(pops)), max=int(pops.max())), examples=ex)
        out[nb] = cnt
        print(label, nb, {k: v for k, v in cnt.items() if k != "examples"}, "%.0fs" % (time.time() - T0), flush=True)
    return out


def finite_zoo():
    res = {}
    # ---- exhaustive: up to 3 roots in a 3x3 patch, roots up to Gram
    cells = [(x, y) for x in range(3) for y in range(3)]
    seeds = [[(x, y, A)] for x, y in cells]
    pair_reps = [int(np.nonzero(GRAM[A] == p)[0][0]) for p in (-2, -1, 0, 1, 2)]
    for b in pair_reps:
        for c1, c2 in itertools.combinations(cells, 2):      # the two orders differ only by which root sits where
            seeds.append([(c1[0], c1[1], A), (c2[0], c2[1], b)])
            if b != A:
                seeds.append([(c1[0], c1[1], b), (c2[0], c2[1], A)])
    grams = {}
    for i in range(240):
        for j in range(240):
            g = (int(GRAM[A, i]), int(GRAM[A, j]), int(GRAM[i, j]))
            grams.setdefault(g, (A, i, j))
    n3 = 0
    for g, (a, i, j) in sorted(grams.items()):
        for c1, c2, c3 in itertools.permutations(cells, 3):
            seeds.append([(c1[0], c1[1], a), (c2[0], c2[1], i), (c3[0], c3[1], j)]); n3 += 1
    print("exhaustive seeds:", len(seeds), "Gram classes of ordered triples:", len(grams), flush=True)
    res["exhaustive_3x3_up_to_3_roots"] = dict(n_seeds=len(seeds), gram_classes_of_triples=len(grams),
                                               by_neighbourhood=classify_finite(seeds, 18, 6, "exhaustive"))
    # ---- random: up to 6 roots in a 4x4 patch
    rng = np.random.default_rng(44); seeds = []
    cells4 = [(x, y) for x in range(4) for y in range(4)]
    for _ in range(100_000):
        k = int(rng.integers(1, 7)); pos = rng.choice(16, size=k, replace=False)
        seeds.append([(cells4[p][0], cells4[p][1], int(rng.integers(0, 240))) for p in pos])
    res["random_1e5_4x4_up_to_6_roots"] = dict(n_seeds=len(seeds), by_neighbourhood=classify_finite(seeds, 18, 6, "random"))
    # ---- random from one A2 (six roots): relations among the roots are common here
    b = int(np.nonzero(GRAM[A] == -1)[0][0])
    a2 = [A, b] + [int(np.nonzero((R16 == v).all(1))[0][0]) for v in (-R16[A], -R16[b], R16[A] + R16[b], -R16[A] - R16[b])]
    seeds = []
    for _ in range(100_000):
        k = int(rng.integers(1, 7)); pos = rng.choice(16, size=k, replace=False)
        seeds.append([(cells4[p][0], cells4[p][1], a2[int(rng.integers(0, 6))]) for p in pos])
    res["random_1e5_4x4_up_to_6_roots_of_one_A2"] = dict(n_seeds=len(seeds), by_neighbourhood=classify_finite(seeds, 18, 6, "random A2"))
    return res


def wallpapers():
    res = []; rng = np.random.default_rng(77)
    b = int(np.nonzero(GRAM[A] == -1)[0][0])
    A2 = np.array([R16[A], R16[b], -R16[A], -R16[b], R16[A] + R16[b], -R16[A] - R16[b]])
    B = 4000; T1 = 60; T2 = 64
    for L in (3, 4, 5, 6):
        shifts = [(i, j) for i in range(L) for j in range(L)]
        for alpha_name, alpha in (("E8", R16), ("A2", A2)):
            tab = np.vstack([np.zeros((1, 8), np.int16), alpha]); m = len(alpha)
            dens = rng.choice([0.2, 0.5, 0.8, 1.0], size=B)
            idx = np.where(rng.random((B, L, L)) < dens[:, None, None], rng.integers(1, m + 1, size=(B, L, L)), 0)
            S0 = tab[idx]
            for nb in NBH:
                S = S0
                for t in range(T1):
                    S = step(S, nb)
                snap = S.copy(); I0 = index(snap); dead = ~I0.reshape(B, -1).any(1)
                sh = np.stack([np.roll(I0, s, axis=(1, 2)) for s in shifts])       # (L^2, B, L, L)
                q_found = np.zeros(B, int); s_found = -np.ones(B, int)
                for q in range(1, T2 + 1):
                    S = step(S, nb); I = index(S)
                    eq = (sh == I[None]).reshape(len(shifts), B, -1).all(2)        # (L^2, B)
                    new = (q_found == 0) & eq.any(0)
                    q_found[new] = q
                    s_found[new] = np.where(eq[0, new], 0, eq[:, new].argmax(0))    # prefer no shift
                alive = ~dead
                still = alive & (q_found == 1) & (s_found == 0)
                osc = alive & (q_found > 1) & (s_found == 0)
                trav = alive & (q_found > 0) & (s_found > 0)
                none = alive & (q_found == 0)
                def smallest(mask):
                    if not mask.any():
                        return None
                    pops = np.where(mask, (I0 != 0).reshape(B, -1).sum(1), 10 ** 6); i = int(pops.argmin())
                    return dict(population=int(pops[i]), period_or_ticks=int(q_found[i]),
                                shift=list(shifts[int(s_found[i])]) if s_found[i] >= 0 else None,
                                plate=[[x, y, r] for x, y, r in show(snap[i])])
                periods = {}
                for q in np.unique(q_found[osc]):
                    periods[int(q)] = int((q_found[osc] == q).sum())
                tper = {}
                for i in np.nonzero(trav)[0]:
                    k = "%d ticks, shift %s" % (q_found[i], shifts[int(s_found[i])]); tper[k] = tper.get(k, 0) + 1
                r = dict(L=L, alphabet=alpha_name, nb=nb, seeds=B, dead=int(dead.sum()), still=int(still.sum()),
                         oscillator=int(osc.sum()), oscillator_periods=periods, travelling=int(trav.sum()),
                         travelling_kinds=dict(sorted(tper.items(), key=lambda kv: -kv[1])[:6]),
                         no_return_within_64=int(none.sum()),
                         smallest_still=smallest(still), smallest_oscillator=smallest(osc), smallest_travelling=smallest(trav))
                res.append(r)
                print("wallpaper L=%d %s %-3s dead %d still %d osc %d %s travelling %d %s none %d  %.0fs" % (
                    L, alpha_name, nb, r["dead"], r["still"], r["oscillator"], periods, r["travelling"],
                    r["travelling_kinds"], r["no_return_within_64"], time.time() - T0), flush=True)
    # the A2 stripes (by hand): c_i = a, b, -(a+b) by column, period 3
    stripes = {}
    a, bb = R16[A], R16[b]; cols = [a, bb, -a - bb]
    for L in (6, 9):
        S = plate(L)
        for x in range(L):
            S[x, :, :] = cols[x % 3]
        D = plate(L)
        for x in range(L):
            for y in range(L):
                D[x, y] = cols[(x + y) % 3]
        for nb in NBH:
            F = step(S, nb); F2 = step(F, nb); G = step(D, nb); G2 = step(G, nb)
            def kind(S, F, F2):
                return ("still" if (F == S).all() else "dies" if not occ(F).any() else
                        "period 2, every root to its opposite" if (F == -S).all() and (F2 == S).all() else "other")
            stripes["L=%d %s" % (L, nb)] = dict(columns=kind(S, F, F2), diagonals=kind(D, G, G2))
    print("A2 stripes:", stripes)
    return dict(tori=res, a2_stripes=stripes, a2_roots=[[int(v) for v in r] for r in cols])


def extra_soups():
    out = []
    marks = [0, 1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000]
    for nb in NBH:
        for L in (60, 64):
            for dens in (0.1, 1.0):
                S = soup(L, dens, np.random.default_rng(9 + L)); rows = []; seen = {}; end = None
                for t in range(0, 2001):
                    if t in marks:
                        I = index(S); u, c = np.unique(I[I > 0], return_counts=True)
                        # pairs r, -r count as one line
                        lines = len({frozenset((tuple(R16[k - 1]), tuple(-R16[k - 1]))) for k in u})
                        rows.append(dict(t=t, share=float((I > 0).mean()), roots_in_use=int(len(u)), lines_in_use=lines,
                                         top_root_share_of_occupied=float(c.max() / c.sum()) if len(c) else 0.0))
                    k = S.tobytes()
                    if end is None and k in seen:
                        end = dict(first=seen[k], period=t - seen[k])
                    seen[k] = t
                    S = step(S, nb)
                    if not occ(S).any() and end is None:
                        end = dict(first=t + 1, period=1, dies=True)
                out.append(dict(nb=nb, L=L, density=dens, rows=rows, cycle=end))
                print("extra", nb, L, dens, "cycle", end, [(r["t"], round(r["share"], 3), r["roots_in_use"], r["lines_in_use"],
                      round(r["top_root_share_of_occupied"], 2)) for r in rows], "%.0fs" % (time.time() - T0), flush=True)
    # one-root soups: the two-state rule "exactly one occupied neighbour" (and +-r)
    one = []
    for nb in NBH:
        for alpha in ("r", "+-r"):
            rng = np.random.default_rng(5); L = 60
            m = rng.random((L, L)) < 0.1; S = plate(L)
            sg = np.where(rng.random((L, L)) < 0.5, 1, -1) if alpha == "+-r" else np.ones((L, L), int)
            S[m] = (sg[m][:, None] * R16[A][None, :]).astype(np.int16)
            sh = []
            for t in range(600):
                S = step(S, nb); sh.append(float(occ(S).mean()))
            one.append(dict(nb=nb, alphabet=alpha, L=L, tail_mean=float(np.mean(sh[-300:])), tail_std=float(np.std(sh[-300:]))))
            print("one-root soup", nb, alpha, "share %.4f +- %.4f" % (one[-1]["tail_mean"], one[-1]["tail_std"]), flush=True)
    return dict(long=out, one_root=one)


if __name__ == "__main__":
    for name in (sys.argv[1:] or ["extra", "wallpapers", "finite"]):
        t = time.time()
        r = dict(finite=finite_zoo, wallpapers=wallpapers, extra=extra_soups)[name]()
        save_result("zoo_" + name if name != "extra" else "soups_extra", r)
        PR.put("runtime_zoo_" + name, round(time.time() - t, 1))
        if name == "finite":
            PR.put("zoo_finite", {k: {nb: {x: y for x, y in v["by_neighbourhood"][nb].items() if x != "examples"} for nb in NBH} for k, v in r.items()})
        if name == "wallpapers":
            PR.put("zoo_wallpapers", [{k: v for k, v in x.items() if not k.startswith("smallest")} for x in r["tori"]])
        print("== %s done in %.1fs" % (name, time.time() - t), flush=True)
