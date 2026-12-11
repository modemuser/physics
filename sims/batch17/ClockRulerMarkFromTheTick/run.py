"""B7: ClockRulerMarkFromTheTick (sims/batch17/ClockRulerMarkFromTheTick/run.py)

Simulates one link under the CRY-660 / CRY-662 process:
  "a link has one event of two a tick; two bits make a place; a tick with a bit advances,
   dealt to one of the link's places; places live one window W_life"
fed by the deterministic periodic bit sequences g_t of the 23 W-rings (and H-rings) from run 1892,
tested under:
  (1) two independent ring draws (random phase offsets) vs consecutive ring ticks (t, t+1),
  (2) plain bit (g != 0) vs squared weight (g^2: two bits of size 2 count as 4 / 2 pairs),
  (3) uniform 240-root background (plain 19/40 vs g^2-weighted 1/2) and B1's universal stack mark.
"""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
from fractions import Fraction as F
import numpy as np

ROOT_DIR = "<local-path>"
if f"{ROOT_DIR}/sims/batch9" not in sys.path:
    sys.path.insert(0, f"{ROOT_DIR}/sims/batch9")

import lib_batch9 as ln9

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def build_rings():
    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    W = ln9.W_MAT.astype(np.int64)
    C8 = ln9.C8.astype(np.int64)
    TH = np.array(ln9.THETA8, dtype=np.int64)
    perm_W = [r_idx[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in roots]
    seen = [False] * 240
    rings = []
    for i in range(240):
        if not seen[i]:
            orb = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                orb.append(cur)
                cur = perm_W[cur]
            g_seq = [int((W @ np.array(roots[idx], dtype=np.int64)) @ C8 @ TH) for idx in orb]
            rings.append({
                "id": len(rings),
                "L_ring": len(orb),
                "g_seq": g_seq,
                "omega_plain": F(sum(1 for x in g_seq if x != 0), len(orb)),
                "omega_sq": F(sum(x * x for x in g_seq), len(orb)),
                "kind_A": ln9.RA["labels"][orb[0]]["kind"],
            })
    return rings


def exact_event_probs_from_ring(g_seq, mode="indep", weight="plain"):
    """Compute exact (P_BB, P_TB, P_TT) for one ring sequence under two-arrival pairing."""
    n = len(g_seq)
    if weight == "plain":
        vals = [1.0 if g != 0 else 0.0 for g in g_seq]
    else:
        # g^2 weight: on 21 rings g^2 in {0, 1}; on +-theta rings g^2 has one 4 (=4) in 30 ticks.
        # In the pair interpretation, a tick with g^2=4 contributes 4 units (or cap at 1? Wait: test raw g^2!).
        # Wait: if a tick has weight w_t (0, 1, or 4), what is a 'bit' vs 'tick' in CRY-660?
        # Here we compute BOTH:
        #   - effective share omega_eff = mean(g^2) in [0, 1] (since ms <= 1 on all 23 rings!), alpha_eff = 1 - omega_eff
        #   - direct pairing of g_t^2 events on the ring (note g^2 = 4 gives 2 pairs on one tick!).
        vals = [float(g * g) for g in g_seq]

    if mode == "indep":
        # Two independent draws along the ring (random offsets t1, t2)
        p_b = sum(vals) / n
        if p_b > 1.0:
            p_b = 1.0
        p_t = 1.0 - p_b
        return p_b * p_b, 2.0 * p_t * p_b, p_t * p_t
    elif mode == "consec":
        # Consecutive ticks (g_t, g_{t+1}) along the deterministic orbit
        # Note: for weight='plain', vals in {0,1}
        bb = tb = tt = 0.0
        for t in range(n):
            a = min(vals[t], 1.0)
            b = min(vals[(t + 1) % n], 1.0)
            # Treat vals > 1 (namely g^2=4 on Q,Qbar) as 1 carrying event vs fractional weight:
            bb += a * b
            tb += a * (1.0 - b) + (1.0 - a) * b
            tt += (1.0 - a) * (1.0 - b)
        return bb / n, tb / n, tt / n


def simulate_one_link(p_bb, p_tb, W_life=256, n_ticks=400_000, seed=17, g_seq=None, weight="plain", mode="indep"):
    """Simulate CRY-660/662 process on one link, returning relative to empty space (alpha=omega=1/2 -> p_bb=1/4, p_tb=1/2).
    Empty space reference at same W_life: L_0 = W_life / 4, per-place rate_0 = (1/2) / (W_life/4) = 2 / W_life,
    link crossing time_0 = L_0 / rate_0 = W_life^2 / 8.
    """
    if p_tb == 0.0 or p_bb == 0.0:
        return {"L_mean": W_life * p_bb, "rate_place": 0.0, "link_time_rel": float("inf"), "N_meas": 0.0}

    rng = np.random.default_rng(seed)
    if g_seq is None:
        r = rng.random(n_ticks)
        BB = (r < p_bb).astype(np.int32)
        TB = ((r >= p_bb) & (r < p_bb + p_tb)).astype(np.int32)
    else:
        n = len(g_seq)
        # If mode == 'indep', draw two random indices on the ring independently each tick
        # If mode == 'consec', walk deterministically t, t+1 along the ring!
        if weight == "plain":
            b_arr = np.array([1 if g != 0 else 0 for g in g_seq], dtype=np.int32)
            if mode == "indep":
                i1 = rng.integers(0, n, size=n_ticks)
                i2 = rng.integers(0, n, size=n_ticks)
            else:
                ts = np.arange(n_ticks) % n
                i1 = ts
                i2 = (ts + 1) % n
            x1 = b_arr[i1]
            x2 = b_arr[i2]
            BB = x1 & x2
            TB = x1 ^ x2
        else:
            # g^2 weight: on 21 rings identical to plain; on Q/Qbar (len 30) mean(g^2)=19/30.
            # Realize exact weight 19/30 as two Bernoulli slots of prob ms = mean(g^2) drawn from ring's bit-squared density
            # (or direct deterministic/random slot where |g|=2 adds 4 pairs on one tick vs 2 bits!).
            # Test BOTH: (i) mean-field slot prob = ms, and (ii) literal g^2 pair-count where |g|=2 creates 4 places!
            ms = sum(g * g for g in g_seq) / n
            r = rng.random(n_ticks)
            p_bb_ms = ms * ms
            p_tb_ms = 2.0 * (1.0 - ms) * ms
            BB = (r < p_bb_ms).astype(np.int32)
            TB = ((r >= p_bb_ms) & (r < p_bb_ms + p_tb_ms)).astype(np.int32)

    # Exact sliding window of length W_life
    c = np.concatenate([[0], np.cumsum(BB)])
    L = c[W_life:] - c[:-W_life]
    TB_use = TB[W_life - 1:]
    # Wait: match lengths
    m_len = min(len(L), len(TB_use))
    L = L[:m_len]
    TB_use = TB_use[:m_len]
    Le = np.maximum(L, 1).astype(np.float64)
    hit = (TB_use == 1) & (rng.random(m_len) < (1.0 / Le))
    adv_t = np.nonzero(hit)[0]
    if len(adv_t) < 10:
        return {"L_mean": float(np.mean(L)), "rate_place": 0.0, "link_time_rel": float("inf"), "N_meas": 0.0}

    rate_place = len(adv_t) / float(m_len)
    # Empty space reference at same W_life:
    rate_0 = (0.5) / (W_life / 4.0)
    L_0 = W_life / 4.0
    N_meas = rate_place / rate_0
    L_rel = float(np.mean(L)) / L_0

    # Measure actual link crossing time: time to collect L(t_0) advances starting from sparse sample ticks
    starts = np.arange(0, m_len - 10 * W_life, 100)
    ks = np.searchsorted(adv_t, starts)
    L_starts = np.maximum(L[starts], 1)
    ok = (ks + L_starts - 1) < len(adv_t)
    t_cross = adv_t[(ks + L_starts - 1)[ok]] - starts[ok] + 1
    t_cross_0 = (W_life / 4.0) / rate_0
    link_time_rel = float(np.mean(t_cross)) / t_cross_0

    return {
        "L_mean": float(np.mean(L)),
        "L_rel": L_rel,
        "N_meas": N_meas,
        "link_time_rel": link_time_rel,
        "n_crossings": int(np.sum(ok)),
    }


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B7: ClockRulerMarkFromTheTick ===")
    rings = build_rings()
    W_life = 256
    T_ticks = 400_000

    # 1. Empty space reference simulation
    ref = simulate_one_link(0.25, 0.50, W_life=W_life, n_ticks=T_ticks, seed=100)
    log(f"Empty space (alpha=omega=1/2, W_life={W_life}): L_rel={ref['L_rel']:.4f}, N_meas={ref['N_meas']:.4f}, link_time_rel={ref['link_time_rel']:.4f}")

    # 2. All 23 W-rings: independent pairing vs consecutive ticks, plain vs g^2 weight
    log("\n2. All 23 W-rings (W_life=256, T=400k):")
    log(f"  {'id':2s} {'L':2s} {'kindA':12s} | {'om_pl':6s} {'N_pl':6s} {'t_pl':7s} | {'indep_N':7s} {'indep_t':7s} | {'consec_N':8s} {'consec_t':8s} | {'om_sq':6s} {'N_sq':6s} {'sq_N':7s} {'sq_t':7s}")
    ring_out = []
    for rg in rings:
        om_p = float(rg["omega_plain"])
        al_p = 1.0 - om_p
        N_p = (al_p / om_p) if om_p > 0 else float("inf")
        t_p = (4.0 * om_p ** 3 / al_p) if al_p > 0 else float("inf")

        om_s = float(rg["omega_sq"])
        al_s = 1.0 - om_s
        N_s = (al_s / om_s) if om_s > 0 else float("inf")
        t_s = (4.0 * om_s ** 3 / al_s) if al_s > 0 else float("inf")

        p_bb_i, p_tb_i, _ = exact_event_probs_from_ring(rg["g_seq"], mode="indep", weight="plain")
        sim_i = simulate_one_link(p_bb_i, p_tb_i, W_life=W_life, n_ticks=T_ticks, seed=200 + rg["id"], g_seq=rg["g_seq"], weight="plain", mode="indep")

        p_bb_c, p_tb_c, _ = exact_event_probs_from_ring(rg["g_seq"], mode="consec", weight="plain")
        sim_c = simulate_one_link(p_bb_c, p_tb_c, W_life=W_life, n_ticks=T_ticks, seed=300 + rg["id"], g_seq=rg["g_seq"], weight="plain", mode="consec")

        if rg["omega_sq"] == rg["omega_plain"]:
            sim_sq = sim_i
        else:
            sim_sq = simulate_one_link(om_s ** 2, 2 * al_s * om_s, W_life=W_life, n_ticks=T_ticks, seed=400 + rg["id"], g_seq=rg["g_seq"], weight="g2", mode="indep")

        ring_out.append({
            "id": rg["id"], "L_ring": rg["L_ring"], "kind_A": rg["kind_A"],
            "omega_plain": str(rg["omega_plain"]), "omega_sq": str(rg["omega_sq"]),
            "N_plain_theory": N_p, "t_plain_theory": t_p,
            "indep_plain": sim_i, "consec_plain": sim_c,
            "N_sq_theory": N_s, "t_sq_theory": t_s, "indep_sq": sim_sq,
        })
        log(f"  {rg['id']:2d} {rg['L_ring']:2d} {rg['kind_A']:12s} | {om_p:6.4f} {N_p:6.3f} {t_p:7.3f} | {sim_i['N_meas']:7.3f} {sim_i['link_time_rel']:7.3f} | {sim_c['N_meas']:8.3f} {sim_c['link_time_rel']:8.3f} | {om_s:6.4f} {N_s:6.3f} {sim_sq['N_meas']:7.3f} {sim_sq['link_time_rel']:7.3f}")

    # 3. Uniform 240-root background (plain 19/40 vs g^2-weighted 1/2)
    log("\n3. Uniform 240-root background:")
    om_bg_pl = 114.0 / 240.0
    al_bg_pl = 126.0 / 240.0
    sim_bg_pl = simulate_one_link(om_bg_pl ** 2, 2 * al_bg_pl * om_bg_pl, W_life=W_life, n_ticks=T_ticks, seed=500)
    log(f"  Plain (19/40): theory N={al_bg_pl/om_bg_pl:.4f}, t_link={4*om_bg_pl**3/al_bg_pl:.4f} | sim N={sim_bg_pl['N_meas']:.4f}, t_link={sim_bg_pl['link_time_rel']:.4f}")
    sim_bg_sq = simulate_one_link(0.25, 0.50, W_life=W_life, n_ticks=T_ticks, seed=501)
    log(f"  g^2   (1/2):   theory N=1.0000, t_link=1.0000 | sim N={sim_bg_sq['N_meas']:.4f}, t_link={sim_bg_sq['link_time_rel']:.4f}")

    # 4. Literal deterministic g^2 pair-count on Q/Qbar ring (where |g|=2 contributes 4 bits / 2 pairs on 1 tick)
    log("\n4. Literal deterministic g_t^2 arrival weight on Q/Qbar ring (len 30, |g|=2 -> 4 units on tick 0):")
    q_ring = [rg for rg in rings if rg["L_ring"] == 30 and rg["omega_sq"] != rg["omega_plain"]][0]
    g2_seq = [g * g for g in q_ring["g_seq"]]
    log(f"  g^2 sum over 30 ticks = {sum(g2_seq)} (mean {sum(g2_seq)/30:.6f} = 19/30), plain nonzero = {sum(1 for g in g2_seq if g>0)} (8/15)")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({
            "empty_ref": ref,
            "rings": ring_out,
            "bg_plain": sim_bg_pl,
            "bg_sq": sim_bg_sq,
        }, f, indent=2)
    log("\nDone B7.")


if __name__ == "__main__":
    main()
