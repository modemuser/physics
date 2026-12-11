"""run2226: tables from results.json (no new computation).  Writes summary.txt."""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = json.load(open(os.path.join(HERE, "results.json")))
out = []


def p(s=""):
    out.append(s)


for sysr in RES["B_systems"]:
    p(f"== {sysr['name']}  members {sysr['members']}  pair hidden {sysr['hidden_bits_pair']} bits, "
      f"settings' chronons {sysr['hidden_bits_settings']} bits; first contact tick {sysr['first_tick_with_contact_in_any_member']}; "
      f"I = 0 before it: {sysr['all_I_zero_before_first_contact']}")
    p(" t | touched | I(O_AB;hid) I(O_AB;root) I(O_AB;full) I(O_AB;now) cells_hid cells_now | random settings, lambda = hidden ripples: "
      "I(ab;l) M_ov S_best [null I, M_ov, S] | present-bit-sign: I M_ov S [null S] | source_xor: I M_ov S [null S]")
    for r in sysr["rows"]:
        if "settings" not in r:
            continue
        st = r["settings"]
        rnd = [v for k, v in st.items() if k.startswith("random") and v["hid"]]

        def med(key, l):
            return float(np.median([v[l][key] for v in rnd])) if rnd else float("nan")
        line = (f"{r['t']:5d} | {r['influence_share']:.3f} | {r['I_OAB_hid']:.3f} {r['I_OAB_root']:.3f} {r['I_OAB_full']:.3f} {r['I_OAB_now']:.3f} {r['cells_hid']} {r['cells_now']} | "
                f"{med('I_ab_lambda', 'hid'):.4f} {med('M_overlap', 'hid'):.3f} {med('S_best', 'hid'):.3f} "
                f"[{med('I_ab_lambda', 'hid_shuffle_null'):.4f} {med('M_overlap', 'hid_shuffle_null'):.3f} {med('S_best', 'hid_shuffle_null'):.3f}]")
        line += (f" || now: {med('I_ab_lambda', 'now'):.4f} {med('M_overlap', 'now'):.3f} {med('S_best', 'now'):.3f} "
                 f"[{med('I_ab_lambda', 'now_shuffle_null'):.4f} {med('M_overlap', 'now_shuffle_null'):.3f} {med('S_best', 'now_shuffle_null'):.3f}]")
        for nm in ("present_bit_sign", "source_xor"):
            v = st.get(nm)
            if v and v["hid"]:
                line += (f" | {nm}: hid {v['hid']['I_ab_lambda']:.4f} {v['hid']['M_overlap']:.3f} {v['hid']['S_best']:.3f} [{v['hid_shuffle_null']['S_best']:.3f}]"
                         f" now {v['now']['I_ab_lambda']:.4f} {v['now']['M_overlap']:.3f} {v['now']['S_best']:.3f} [{v['now_shuffle_null']['S_best']:.3f}]")
            elif v:
                line += " | (a setting value absent)"
        p(line)
    p()
    # every-tick I curve, compact
    p("  I(O_AB; hidden ripples) by tick (first 40 ticks): " +
      " ".join(f"{r['t']}:{r['I_OAB_hid']:.2f}" for r in sysr["rows"] if r["t"] <= 40))
    p("  ... at whole days: " + " ".join(f"{r['t']}:{r['I_OAB_hid']:.2f}" for r in sysr["rows"] if r["t"] % 30 == 0))
    p()
open(os.path.join(HERE, "summary.txt"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
