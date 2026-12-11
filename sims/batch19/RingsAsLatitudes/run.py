import sys
sys.dont_write_bytecode = True
import json
import math
from fractions import Fraction as F

data = json.load(open("sims/run1892/results.json"))
rings = data["rings"]
assert len(rings) == 23

lines = ["=== U4: RingsAsLatitudes (all 23 rings of E8's tick W, plain & ms shares, readings A & B) ==="]
lines.append("idx | L | type      | f  | om_pl | om_ms | u_pl=sin th | theta_pl | phi_pl  | N_pl  | ao_pl   | Reading A kinds | Reading B kinds (top 3)")

rows = []
for idx, r in enumerate(rings):
    L = r["L"]
    pat = r["pat"]
    om_pl = F(sum(1 for x in pat if x != 0), L)
    om_ms = F(sum(x*x for x in pat), L)
    al_pl = 1 - om_pl
    al_ms = 1 - om_ms
    u_pl = om_pl - al_pl
    u_ms = om_ms - al_ms
    th_pl = math.asin(float(u_pl))
    th_ms = math.asin(float(u_ms))
    phi_pl = math.atanh(float(u_pl)) if abs(float(u_pl)) < 1 else float('inf')
    phi_ms = math.atanh(float(u_ms)) if abs(float(u_ms)) < 1 else float('inf')
    N_pl = al_pl / om_pl if om_pl != 0 else None
    ao_pl = al_pl * om_pl
    ao_ms = al_ms * om_ms
    kA_str = ",".join(f"{k}:{v}" for k, v in r["kindA"].items())
    kB_top = sorted(r["kindB"].items(), key=lambda kv: -kv[1])[:3]
    kB_str = ",".join(f"{k}:{v}" for k, v in kB_top)
    lines.append(
        f"{idx:2d}  | {L:2d}| {str(r['type']):9s} | {r['f']:+2d} | {str(om_pl):5s} | {str(om_ms):5s} | "
        f"{str(u_pl):11s} | {th_pl:+.5f} | {phi_pl:+.5f} | {str(N_pl):5s} | {str(ao_pl):7s} | {kA_str:15s} | {kB_str}"
    )
    rows.append({
        "idx": idx, "L": L, "type": r["type"], "f": r["f"],
        "omega_pl": str(om_pl), "omega_ms": str(om_ms),
        "u_pl": str(u_pl), "u_ms": str(u_ms),
        "theta_pl": th_pl, "theta_ms": th_ms,
        "phi_pl": phi_pl if math.isfinite(phi_pl) else "inf",
        "N_pl": str(N_pl), "ao_pl": str(ao_pl), "ao_ms": str(ao_ms),
        "kindA": r["kindA"], "kindB": r["kindB"],
    })

# Ring-length summary (CRY-1208 TABLE W)
lines.append("\nRing-length aggregates (CRY-1208 TABLE W):")
by_L = {}
for r in rows:
    L = r["L"]
    by_L.setdefault(L, []).append(r)
for L in sorted(by_L):
    rs = by_L[L]
    n_roots = sum(r["L"] for r in rs)
    om_agg = sum(F(r["omega_pl"]) * r["L"] for r in rs) / n_roots
    om_ms_agg = sum(F(r["omega_ms"]) * r["L"] for r in rs) / n_roots
    u_agg = 2 * om_agg - 1
    ao_agg = om_agg * (1 - om_agg)
    N_agg = (1 - om_agg) / om_agg
    lines.append(f"  L={L:2d} ({n_roots:2d} roots): om_pl={str(om_agg):5s}, om_ms={str(om_ms_agg):5s}, u={str(u_agg):6s}, th={math.asin(float(u_agg)):+.5f}, N={str(N_agg):5s}, ao={str(ao_agg)}")

# Test (a), (b), (c)
lines.append("\n(a) Rings at sin(theta) = +-1/3 (alpha*omega = 2/9):")
hits_ring = [r["idx"] for r in rows if abs(F(r["u_pl"])) == F(1, 3)]
lines.append(f"  Individual rings with |u| = 1/3: {hits_ring} (the two L=3 gluon rings in reading A, u=+1/3, N=1/2).")
lines.append("  Length-class aggregate with |u| = 1/3: L=3 (u=+1/3) and L=5 (u=-1/3, averaging two L=5 rings at 1/5 and four at 2/5).")
lines.append("  Null test (after the fact): BCC tetrahedral link cosine = -1/3 comes from 3 spatial dims (-1/d), whereas L=3's u=+1/3 comes from 2 nonzero bits in 3 ticks (a 3-cycle independent of d=3). Two unrelated 1/3s.")

lines.append("\n(b) Koide amplitude & phase at sin(theta) = 1/3:")
lines.append("  At sin(theta) = 1/3: omega = 2/3, alpha = 1/3 => 1/N = omega/alpha = 2 (A = sqrt(1/N) = sqrt(2)) AND alpha*omega = 2/9 (delta = 2/9) simultaneously.")

lines.append("\n(c) Mass ordering check vs T7:")
lines.append("  Reading A kinds by omega_pl: e^c (1/5, u=-3/5) < u^c, nu^c (2/5, u=-1/5) < d^c (7/15, u=-1/15) < L, X (1/2, u=0) < Q (8/15 plain, 19/30 ms) < gluon (2/3) < W (1).")
lines.append("  Fails mass ordering: (1) all 3 generations share one ring (same theta); (2) nu^c ties with u^c; (3) e^c < u^c < d^c < Q does not order masses within/across doublets; (4) reading B mixes kinds across rings.")

out = "\n".join(lines) + "\n"
with open("sims/batch19/RingsAsLatitudes/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/RingsAsLatitudes/results.json", "w") as f:
    json.dump({"rings": rows}, f, indent=2)
print(out)
