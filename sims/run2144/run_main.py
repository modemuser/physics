"""run2144 main: W drops out, lone root, pairs, soups, reversibility and what is kept, superposition, update order."""
import base64, json, sys, time
import numpy as np
from life import *

PR = Progress()
T0 = time.time()
rng0 = np.random.default_rng(2144)
A = 0                                              # the root a = ROOTS[0]
BY_PROD = {p: int(np.nonzero(GRAM[A] == p)[0][0]) for p in (-2, -1, 0, 1, 2)}


def put(S, x, y, i):
    S[x % S.shape[0], y % S.shape[1]] = R16[i]


# ---------------------------------------------------------------- W drops out
def w_check():
    out = {}
    for nb in NBH:
        S = soup(32, 0.1, np.random.default_rng(7)); SW = S.copy(); Wt = np.eye(8, dtype=np.int16); ok = True
        for t in range(60):
            S = step(S, nb); SW = step(SW, nb) @ W.T; Wt = W @ Wt
            ok &= bool((SW == S @ Wt.T).all())
        out[nb] = dict(ticks=60, state_W_equals_W_power_t_state=ok, occupied_at_60=int(occ(S).sum()))
    # W keeps every product, so keeps roots and non-roots
    assert ((R16 @ W.T).astype(np.int64) @ CARTAN @ (R16 @ W.T).astype(np.int64).T == GRAM).all()
    return out


# ---------------------------------------------------------------- lone root
def bstep(B, nb, rule):
    n = np.zeros(B.shape, dtype=np.int16)
    for dx, dy in NBH[nb]:
        n += B if (dx, dy) == (0, 0) else np.roll(B, (dx, dy), axis=(0, 1))
    return ((n % 2 == 1) if rule == "parity" else (n == 1)).astype(np.int16)


def lone():
    out = {}; L = 160; T = 64; c = L // 2
    for nb in NBH:
        S = plate(L); put(S, c, c, A)
        Bp = occ(S).astype(np.int16); B1 = Bp.copy()
        pop = [1]; ppar = [1]; first_diff = None; same_b1 = True; half = [0]; roots_used = set([A + 1]); repl = {}
        seed = occ(S)
        for t in range(1, T + 1):
            S = step(S, nb); Bp = bstep(Bp, nb, "parity"); B1 = bstep(B1, nb, "b1")
            o = occ(S); pop.append(int(o.sum())); ppar.append(int(Bp.sum()))
            same_b1 &= bool((o == (B1 == 1)).all())
            if first_diff is None and not (o == (Bp == 1)).all():
                first_diff = t
            xs, ys = np.nonzero(o); half.append(int(max(abs(xs - c).max(), abs(ys - c).max())))
            roots_used |= set(np.unique(index(S)).tolist()) - {0}
            if t in (1, 2, 4, 8, 16, 32, 64):
                # clean replication: one copy of the seed at t times each neighbour offset, nothing else
                want = np.zeros((L, L), bool)
                for dx, dy in NBH[nb]:
                    want[(c + t * dx) % L, (c + t * dy) % L] ^= True
                repl[t] = dict(population=pop[-1], parity_population=ppar[-1], copies_only=bool((o == want).all()),
                               where=[[int(x - c), int(y - c)] for x, y in zip(xs, ys)][:9])
        out[nb] = dict(population=pop, parity_population=ppar, half_width=half, speed_pixels_per_tick=half[-1] / T,
                       half_width_equals_t=all(half[t] == t for t in range(T + 1)),
                       equals_exactly_one_neighbour_rule=same_b1, first_tick_differs_from_parity=first_diff,
                       roots_in_use=len(roots_used), at_powers_of_two=repl,
                       sum_population_to_T=int(sum(pop)), max_population=max(pop))
        print("lone", nb, "pop", pop[:17], "first diff from parity", first_diff, "B1:", same_b1,
              "copies at 2^n:", {t: (v["population"], v["copies_only"]) for t, v in repl.items()}, flush=True)
    return out


# ---------------------------------------------------------------- pairs and superposition
def pair(nb, d, prod, L, T, diag=False):
    """Two roots a (at the origin) and b (at distance d), <a, b> = prod. X = the two evolved alone and added (the
    linear superposition); XT = X with every non-root emptied; Y = the two evolved together."""
    b = BY_PROD[prod]; c = L // 2 - d // 2
    Sa = plate(L); put(Sa, c, c, A)
    Sb = plate(L); put(Sb, c + d, c + (d if diag else 0), b)
    Y = Sa + Sb
    apb = R16[A] + R16[b]
    first = None; first_t = None; rows = {}; used = set()
    acc = dict(sum_pop=0, sum_pop_alone=0, sum_fused=0, sum_killed=0, sum_born=0, sum_differ_from_truncated_sum=0, max_pop=0, first_fused=None)
    for t in range(1, T + 1):
        Sa = step(Sa, nb); Sb = step(Sb, nb); Y = step(Y, nb)
        X = Sa + Sb; XT = X * (norm(X) == 2)[..., None].astype(np.int16)
        diff = np.any(Y != X, axis=-1); difft = np.any(Y != XT, axis=-1)
        if first is None and diff.any():
            first = t
        if first_t is None and difft.any():
            first_t = t
        used |= set(np.unique(index(Y)).tolist()) - {0}
        oy = occ(Y); ox = occ(XT)
        fused = int((np.all(Y == apb, axis=-1) | np.all(Y == -apb, axis=-1)).sum()) if prod == -1 else 0
        row = dict(pop=int(oy.sum()), pop_a_alone_plus_b_alone=int(occ(Sa).sum() + occ(Sb).sum()),
                   differ_from_sum=int(diff.sum()), differ_from_truncated_sum=int(difft.sum()),
                   killed=int((ox & ~oy).sum()), born=int((~ox & oy).sum()), fused_a_plus_b=fused)
        acc["sum_pop"] += row["pop"]; acc["sum_pop_alone"] += row["pop_a_alone_plus_b_alone"]; acc["sum_fused"] += fused
        acc["sum_killed"] += row["killed"]; acc["sum_born"] += row["born"]; acc["max_pop"] = max(acc["max_pop"], row["pop"])
        acc["sum_differ_from_truncated_sum"] += row["differ_from_truncated_sum"]
        if fused and acc["first_fused"] is None:
            acc["first_fused"] = t
        if t in (1, 2, 3, 4, 8, 16, 31, 32, 47, T):
            rows[t] = row
    return dict(nb=nb, distance=d, diagonal=diag, product=prod, first_tick_differs_from_sum=first,
                first_tick_differs_from_truncated_sum=first_t, roots_in_use=len(used), rows=rows, **acc)


def _pp(tag, r, T):
    last = r["rows"][T - 1]
    print("%s %-3s d=%d%s prod=%+d: differs from sum at t=%s, from truncated sum at t=%s; roots=%d; pop(t=%d)=%d (alone+alone %d); summed over ticks: pop %d (alone %d) killed %d born %d fused %d (first at t=%s)" % (
        tag, r["nb"], r["distance"], "diag" if r["diagonal"] else "", r["product"], r["first_tick_differs_from_sum"],
        r["first_tick_differs_from_truncated_sum"], r["roots_in_use"], T - 1, last["pop"], last["pop_a_alone_plus_b_alone"],
        r["sum_pop"], r["sum_pop_alone"], r["sum_killed"], r["sum_born"], r["sum_fused"], r["first_fused"]))


def pairs():
    out = []
    for nb in NBH:
        for d in (1, 2, 3):
            for prod in (-2, -1, 0, 1, 2):
                r = pair(nb, d, prod, 96, 32); out.append(r)
        for prod in (-2, -1, 0, 1, 2):
            out.append(pair(nb, 1, prod, 96, 32, diag=True))
    for r in out:
        _pp('pair', r, 32)
    return out


def crossing():
    out = []
    for nb in NBH:
        for d in (16, 17):
            for prod in (-2, -1, 0, 1):
                r = pair(nb, d, prod, 192, 48); out.append(r)
                _pp('cross', r, 48)
    return out


# ---------------------------------------------------------------- soups
KEEP = [0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100, 200, 300, 400, 500]


def soup_run(nb, L, dens, seed, T=500, frames=None):
    rng = np.random.default_rng(1000 * seed + L)
    S = soup(L, dens, rng); n = L * L
    seen = {S.tobytes(): 0}; share = [float(occ(S).mean())]; births = []; deaths = []; changes = []; nroots = []
    stay1 = []; stay2 = []; prev = None; outcome = "active at 500"; period = None; t_end = None
    for t in range(1, T + 1):
        S2 = step(S, nb); o = occ(S); o2 = occ(S2)
        births.append(int((~o & o2).sum())); deaths.append(int((o & ~o2).sum()))
        same = np.all(S == S2, axis=-1) & o
        changes.append(int((o & o2).sum() - same.sum())); stay1.append(int(same.sum()))
        if prev is not None:
            stay2.append(int((np.all(prev == S2, axis=-1) & o2).sum()))
        prev = S; S = S2; share.append(float(o2.mean()))
        if frames is not None and t <= frames[1]:
            frames[0].append(index(S))
        if t % 10 == 0 or t <= 10:
            nroots.append(int(len(np.unique(index(S))) - (0 if o2.all() else 1)))
        if period is None:
            k = S.tobytes()
            if not o2.any():
                outcome = "dies"; period = 1; t_end = t
                share += [0.0] * (T - t); break
            if k in seen:
                period = t - seen[k]; t_end = seen[k]; outcome = "still" if period == 1 else "cycle"
                if frames is None:
                    break
            seen[k] = t
    sh = np.array(share); tail = sh[-200:] if outcome == "active at 500" else sh[-max(period or 1, 1):]
    def m(a):
        a = np.array(a[-200:], float) / n
        return float(a.mean()) if len(a) else 0.0
    occ_tail = max(float(tail.mean()), 1e-12)
    return dict(nb=nb, L=L, density=dens, seed=seed, outcome=outcome, period=period, transient=t_end,
                share={str(t): float(sh[t]) for t in KEEP if t < len(sh)}, tail_mean=float(tail.mean()), tail_std=float(tail.std()),
                tail_min=float(tail.min()), tail_max=float(tail.max()),
                births_per_pixel=m(births), deaths_per_pixel=m(deaths), changed_per_pixel=m(changes),
                same_root_next_tick_share_of_occupied=m(stay1) / occ_tail, same_root_two_ticks_later_share_of_occupied=m(stay2) / occ_tail,
                roots_in_use_last=nroots[-1] if nroots else None, series=[round(float(x), 4) for x in sh[:201]])


def soups():
    out = []; summ = {}
    for nb in NBH:
        for L in (32, 64):
            for dens in (0.01, 0.02, 0.05, 0.10, 0.20, 0.50, 1.00):
                rs = [soup_run(nb, L, dens, s) for s in (1, 2, 3)]
                out += rs
                key = "%s L=%d d=%g" % (nb, L, dens)
                summ[key] = dict(outcomes=[r["outcome"] for r in rs], periods=[r["period"] for r in rs],
                                 tail=[round(r["tail_mean"], 4) for r in rs], t1=[round(r["share"]["1"], 4) for r in rs],
                                 series=rs[0]["series"])
                print("soup", key, summ[key]["outcomes"], summ[key]["periods"], "tail", summ[key]["tail"], "t=1", summ[key]["t1"],
                      "b/d", round(rs[0]["births_per_pixel"], 4), round(rs[0]["deaths_per_pixel"], 4),
                      "stay1", round(rs[0]["same_root_next_tick_share_of_occupied"], 3), "stay2", round(rs[0]["same_root_two_ticks_later_share_of_occupied"], 3),
                      "roots", rs[0]["roots_in_use_last"], "%.0fs" % (time.time() - T0), flush=True)
                PR.put("soups", summ)
    return out


# ---------------------------------------------------------------- reversibility, what is kept
def batch_from_alphabet(alpha, B, L, rng, p_empty=None):
    """alpha: (m, 8) roots; states uniform over empty + alphabet unless p_empty is given."""
    m = len(alpha); tab = np.vstack([np.zeros((1, 8), np.int16), alpha])
    if p_empty is None:
        idx = rng.integers(0, m + 1, size=(B, L, L))
    else:
        idx = np.where(rng.random((B, L, L)) < p_empty, 0, rng.integers(1, m + 1, size=(B, L, L)))
    return tab[idx]


def distinct(S):
    I = index(S).reshape(S.shape[0], -1)
    return len(np.unique(I, axis=0))


def reversibility():
    out = []; rng = np.random.default_rng(5)
    a = R16[A]; b = R16[BY_PROD[-1]]
    A1 = np.array([a, -a]); A2 = np.array([a, -a, b, -b, a + b, -a - b])
    # exhaustive: A1 (states 0, a, -a) on the 3 x 3 torus: 3^9 = 19683 plates
    g = np.array(np.meshgrid(*[np.arange(3)] * 9, indexing="ij")).reshape(9, -1).T.reshape(-1, 3, 3)
    ex = np.vstack([np.zeros((1, 8), np.int16), A1])[g]
    sets = [("A1 (0, a, -a), 3x3 torus, exhaustive 3^9", ex),
            ("A2 (0 and six roots), 3x3 torus, sample 10^6", batch_from_alphabet(A2, 1_000_000, 3, rng)),
            ("A1, 4x4 torus, sample 10^6", batch_from_alphabet(A1, 1_000_000, 4, rng)),
            ("E8 (0 and 240 roots, 30% occupied), 4x4 torus, sample 2x10^5", batch_from_alphabet(R16, 200_000, 4, rng, 0.7)),
            ("E8 (0 and 240 roots, 30% occupied), 8x8 torus, sample 10^5", batch_from_alphabet(R16, 100_000, 8, rng, 0.7))]
    for name, S in sets:
        nin = distinct(S)
        for nb in NBH:
            F = step(S, nb); nout = distinct(F); empty = float((~occ(F).reshape(len(F), -1).any(1)).mean())
            out.append(dict(set=name, nb=nb, distinct_inputs=nin, distinct_images=nout, collisions=nin - nout,
                            share_mapped_to_empty_plate=empty))
            print("injective?", name, nb, "inputs", nin, "images", nout, "to empty %.4f" % empty, flush=True)
    return out


def kept():
    out = {}
    Cm = CARTAN.astype(np.int64); theta = np.array([2, 3, 4, 6, 5, 4, 3, 2]) @ Cm
    rho = np.ones(8, dtype=np.int64)                # <., rho> with rho = sum of fundamental weights: sum of coordinates = height
    for nb in NBH:
        n = len(NBH[nb]); S = soup(32, 0.2, np.random.default_rng(11)); c = dict(ticks=0, total_times_n=0, total_same=0,
            mod2_same=0, mod2_times_n=0, mod3_times_n=0, theta_same=0, height_same=0, height_parity_same=0, count_same=0, count_parity_same=0)
        for t in range(300):
            S2 = step(S, nb); a = S.reshape(-1, 8).astype(np.int64).sum(0); b = S2.reshape(-1, 8).astype(np.int64).sum(0)
            c["ticks"] += 1
            c["total_times_n"] += int((b == n * a).all()); c["total_same"] += int((b == a).all())
            c["mod2_same"] += int(((b - a) % 2 == 0).all()); c["mod2_times_n"] += int(((b - n * a) % 2 == 0).all())
            c["mod3_times_n"] += int(((b - n * a) % 3 == 0).all())
            c["theta_same"] += int(theta @ a == theta @ b); c["height_same"] += int(rho @ a == rho @ b)
            c["height_parity_same"] += int((rho @ a - rho @ b) % 2 == 0)
            c["count_same"] += int(occ(S).sum() == occ(S2).sum()); c["count_parity_same"] += int((occ(S).sum() - occ(S2).sum()) % 2 == 0)
            S = S2
        out[nb] = c
        print("kept?", nb, c, flush=True)
    # symmetries that ARE kept
    sym = {}
    S = soup(16, 0.3, np.random.default_rng(3))
    s1 = np.eye(8, dtype=np.int16) - np.outer(np.eye(8, dtype=np.int16)[0], C16[0])      # reflection in a_1
    for nb in NBH:
        F = step(S, nb)
        d = dict(weyl_reflection_commutes=bool((step(S @ s1.T, nb) == F @ s1.T).all()),
                 minus_one_commutes=bool((step(-S, nb) == -F).all()),
                 shift_commutes=bool((step(np.roll(S, (3, 5), (0, 1)), nb) == np.roll(F, (3, 5), (0, 1))).all()),
                 transpose_commutes=bool((step(S.transpose(1, 0, 2), nb) == F.transpose(1, 0, 2)).all()))
        # checkerboard: does the new state on colour 0 depend on the old state on colour 0?
        xx, yy = np.meshgrid(np.arange(16), np.arange(16), indexing="ij"); col0 = (xx + yy) % 2 == 0
        S2 = S.copy(); S2[col0] = soup(16, 0.3, np.random.default_rng(4))[col0]
        d["new_colour0_blind_to_old_colour0"] = bool((step(S2, nb)[col0] == F[col0]).all())
        sym[nb] = d
        print("symmetry", nb, d, flush=True)
    # Gram only: two seeds with the same Gram matrix and different roots give the same pictures
    trip = None
    for i in range(240):
        for j in range(240):
            if GRAM[A, i] == -1 and GRAM[A, j] == 0 and GRAM[i, j] == 1:
                trip = (A, i, j); break
        if trip: break
    other = None
    for a2 in range(100, 240):
        for i in range(240):
            for j in range(240):
                if GRAM[a2, i] == -1 and GRAM[a2, j] == 0 and GRAM[i, j] == 1 and len({a2, i, j} & set(trip)) == 0:
                    other = (a2, i, j); break
            if other: break
        if other: break
    g = {}
    for nb in NBH:
        S1 = plate(48); S2 = plate(48)
        for (x, y), r1, r2 in zip([(24, 24), (25, 24), (24, 26)], trip, other):
            put(S1, x, y, r1); put(S2, x, y, r2)
        ok = True
        for t in range(20):
            S1 = step(S1, nb); S2 = step(S2, nb); ok &= bool((occ(S1) == occ(S2)).all())
        g[nb] = ok
    print("same Gram, different roots: same occupied pictures for 20 ticks:", g)
    return dict(sums=out, symmetries=sym, gram_only=g, gram_triples=[list(map(int, trip)), list(map(int, other))])


# ---------------------------------------------------------------- update order
def order():
    out = {}
    L = 33; c = 16
    for nb in ("N4", "N8"):
        S0 = plate(L); put(S0, c, c, A)
        sync = step(S0, nb)
        # synchronous, computed pixel by pixel in a random order from the OLD plate: must equal the vectorised tick
        rng = np.random.default_rng(1); new = plate(L)
        for k in rng.permutation(L * L):
            x, y = divmod(int(k), L); s = np.zeros(8, np.int16)
            for dx, dy in NBH[nb]:
                s += S0[(x - dx) % L, (y - dy) % L]
            new[x, y] = s if norm(s) == 2 else 0
        same = bool((new == sync).all())
        def inplace(orderk):
            S = S0.copy()
            for k in orderk:
                x, y = divmod(int(k), L); s = np.zeros(8, np.int16)
                for dx, dy in NBH[nb]:
                    s += S[(x - dx) % L, (y - dy) % L]
                S[x, y] = s if norm(s) == 2 else 0
            return S
        ras = inplace(range(L * L)); rev = inplace(range(L * L - 1, -1, -1))
        rnd = [inplace(np.random.default_rng(s).permutation(L * L)) for s in (1, 2, 3)]
        out[nb] = dict(synchronous_any_order_equals_vectorised=same, synchronous_population=int(occ(sync).sum()),
                       in_place_raster_population=int(occ(ras).sum()), in_place_reverse_raster_population=int(occ(rev).sum()),
                       in_place_random_order_populations=[int(occ(r).sum()) for r in rnd],
                       raster_equals_reverse=bool((ras == rev).all()),
                       raster_pixels=[[x - c, y - c] for x, y, _ in show(ras)][:60],
                       reverse_raster_pixels=[[x - c, y - c] for x, y, _ in show(rev)][:60],
                       synchronous_pixels=[[x - c, y - c] for x, y, _ in show(sync)])
        print("order", nb, {k: v for k, v in out[nb].items() if "pixels" not in k}, flush=True)
    return out


def frames():
    fr = {}
    for nb in ("N4", "N8"):
        L = 96; S = plate(L); put(S, 48, 48, A); fs = [index(S)]
        for t in range(47):
            S = step(S, nb); fs.append(index(S))
        fr["lone " + nb] = dict(L=L, n=len(fs), data=base64.b64encode(np.array(fs).tobytes()).decode())
    for nb, d in (("N4", 0.10), ("N8", 0.10), ("N4+", 0.02)):
        f = ([], 150); S = soup(64, d, np.random.default_rng(1000 + 64)); f[0].append(index(S))
        soup_run(nb, 64, d, 1, T=150, frames=f)
        fr["soup %s %d%%" % (nb, round(100 * d))] = dict(L=64, n=len(f[0]), data=base64.b64encode(np.array(f[0]).tobytes()).decode())
    open(os.path.join(HERE, "frames.js"), "w").write("window.FRAMES = " + json.dumps(fr) + ";")


if __name__ == "__main__":
    which = sys.argv[1:] or ["w", "lone", "pairs", "crossing", "kept", "order", "reversibility", "soups", "frames"]
    for name in which:
        t = time.time()
        fn = dict(w=w_check, lone=lone, pairs=pairs, crossing=crossing, kept=kept, order=order,
                  reversibility=reversibility, soups=soups, frames=frames)[name]
        r = fn()
        if r is not None:
            save_result(name, r)
        if name in ("w", "lone", "order"):
            PR.put(name, r if name != "lone" else {k: dict(population=v["population"], parity=v["parity_population"],
                   first_diff=v["first_tick_differs_from_parity"], b1=v["equals_exactly_one_neighbour_rule"]) for k, v in r.items()})
        print("== %s done in %.1fs" % (name, time.time() - t), flush=True)
        PR.put("runtime_" + name, round(time.time() - t, 1))
