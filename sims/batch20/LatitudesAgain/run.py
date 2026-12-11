import sys
sys.dont_write_bytecode = True

import json
import math
from fractions import Fraction as F
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def main():
    data = json.load(open("sims/run1892/results.json"))
    rings = data["rings"]
    assert len(rings) == 23

    lines = [
        "K4 LatitudesAgain (23 W-rings of E8: lambda_r, amplitudes (sqrt alpha_r, sqrt omega_r), 2-to-1 theta_r)",
        "=" * 102,
        "idx | L  | om_pl | om_ms | lam_pl  | sq_a_pl | sq_w_pl | th_pl    | lam_ms  | sq_a_ms | sq_w_ms | Reading A",
    ]
    rows = []
    for idx, r in enumerate(rings):
        L = r["L"]
        pat = r["pat"]
        om_pl = F(sum(1 for x in pat if x != 0), L)
        om_ms = F(sum(x * x for x in pat), L)
        al_pl = 1 - om_pl
        al_ms = 1 - om_ms
        # Hinge membrane angle: cos^2 lambda = alpha, sin^2 lambda = omega => lambda = asin(sqrt(omega)) in (0, pi/2]
        lam_pl = math.asin(math.sqrt(float(om_pl)))
        lam_ms = math.asin(math.sqrt(float(om_ms)))
        th_pl = 2.0 * lam_pl - 0.5 * math.pi
        th_ms = 2.0 * lam_ms - 0.5 * math.pi
        sq_a_pl, sq_w_pl = math.sqrt(float(al_pl)), math.sqrt(float(om_pl))
        sq_a_ms, sq_w_ms = math.sqrt(float(al_ms)), math.sqrt(float(om_ms))
        kA = ",".join(f"{k}:{v}" for k, v in r["kindA"].items())
        rows.append({
            "idx": idx, "L": L, "type": r["type"], "f": r["f"],
            "om_pl": str(om_pl), "om_ms": str(om_ms),
            "lam_pl": lam_pl, "th_pl": th_pl,
            "sq_alpha_pl": sq_a_pl, "sq_omega_pl": sq_w_pl,
            "lam_ms": lam_ms, "th_ms": th_ms,
            "sq_alpha_ms": sq_a_ms, "sq_omega_ms": sq_w_ms,
            "kindA": r["kindA"], "kindB": r["kindB"],
        })
        lines.append(
            f"{idx:2d}  | {L:2d} | {str(om_pl):5s} | {str(om_ms):5s} | {lam_pl:.5f} | {sq_a_pl:.5f} | {sq_w_pl:.5f} | "
            f"{th_pl:+.5f} | {lam_ms:.5f} | {sq_a_ms:.5f} | {sq_w_ms:.5f} | {kA}"
        )

    lines.extend([
        "",
        "Global E8 uniform background across all 240 roots (S5 check):",
        f"  Plain omega = 19/40 = 0.475 -> lambda = {math.asin(math.sqrt(19/40)):.6f} rad, theta = {2*math.asin(math.sqrt(19/40)) - math.pi/2:+.6f} rad, (sq_a, sq_w) = ({math.sqrt(21/40):.5f}, {math.sqrt(19/40):.5f})",
        f"  g^2 ms omega = 1/2  = 0.500 -> lambda = {math.pi/4:.6f} rad (pi/4 exact), theta = +0.000000 rad, (sq_a, sq_w) = (0.70711, 0.70711)",
        "",
        "Structure & null checks:",
        f"  1) L=3 (gluon, om=2/3): cos(lambda) = 1/sqrt(3) => lambda = arccos(1/sqrt(3)) = {math.acos(1/math.sqrt(3)):.6f} rad (54.736 deg), theta = {2*math.acos(1/math.sqrt(3)) - math.pi/2:+.6f} rad.",
        "     Null test vs BCC simplex cosine -1/3: in d != 3 spatial dims simplex cosine is -1/d != -1/3, while E8's 3-cycle keeps lambda = arccos(1/sqrt 3): unrelated.",
        "  2) L=5 (e^c, om=1/5): sin(lambda) = 1/sqrt(5) => lambda = 0.46365 rad, (sq_a, sq_w) = (2/sqrt 5, 1/sqrt 5) = (0.89443, 0.44721).",
        "  3) L=30 (Q, om_pl=8/15 vs om_ms=19/30): g^2 shifts Q from lambda = 0.8188 rad (near pi/4) up to 0.9209 rad (above L=5/15 and below L=3 gluon).",
        "  4) Mass ordering & generation splitting vs T7: FAILS. All 3 generations share identical lambda_r; reading A places e^c < u^c = nu^c < d^c < L < Q < gluon < W.",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
