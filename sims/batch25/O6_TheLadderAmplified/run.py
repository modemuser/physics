"""O6: The ladder amplified (P7 copy-ordering counts vs PDG masses from sims/run1884/pdg/).
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json, math, glob
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
PDG_DIR = "<local-path>"
P7_PATH = "<local-path>"

def load_pdg_mev():
    files = {
        "e": "S003M.json", "mu": "S004M.json", "tau": "S035M.json",
        "d": "Q001M.json", "u": "Q002M.json", "s": "Q003M.json",
        "c": "Q004M.json", "b": "Q005M.json", "t": "Q007TP.json",
    }
    out = {}
    for k, fn in files.items():
        d = json.load(open(os.path.join(PDG_DIR, fn)))
        v = d["pdg_values"][0]
        val = float(v["value"])
        if v["unit"] == "GeV": val *= 1000.0
        out[k] = {"MeV": val, "unit_orig": v["unit"], "value_text": v["value_text"]}
    return out

pdg = load_pdg_mev()
p7 = json.load(open(P7_PATH))["species"]

# Charged lepton ladder species in P7 (use LH e, RH e^c; compare all copy-ordering counts):
# Note P7 keys are e.g. 'e|-1,-1', 'e^c|2,1', 'd|-1,1', 'u|2,1', etc. Let's inspect all species keys and check which counts strictly order copies 1,2,3 (or 1..4)!
print("P7 species keys:", sorted(p7.keys()))

# Group counts by species name prefix (e, e^c, u, u^c, d, d^c):
# For quarks, average or test per-colour vs colour-independent counts!
# First identify all integer/float fields in P7:
sample_rec = next(iter(p7.values()))["1"]
count_keys = [k for k in sample_rec if isinstance(sample_rec[k], (int, float))]
print("Candidate P7 keys:", count_keys)

# Extract pure charged lepton (e, e^c) 3-copy vectors (copies 1, 2, 3) for every ordering count:
# Remember copies 1, 2, 3 correspond to generations 1, 2, 3 (in either ascending or descending order!).
lepton_masses = [pdg["e"]["MeV"], pdg["mu"]["MeV"], pdg["tau"]["MeV"]]
up_masses     = [pdg["u"]["MeV"], pdg["c"]["MeV"], pdg["t"]["MeV"]]
down_masses   = [pdg["d"]["MeV"], pdg["s"]["MeV"], pdg["b"]["MeV"]]

# Compare:
# (a) Strict 3-copy subset (1, 2, 3) monotone counts under m = A * f(c * x) for Hinge maps f in {exp, cosh, cosh2, sinh, tanh}
# (b) All four 3-copy subsets from {1, 2, 3, 4} (including run 1913's {1, 2, 4} and {1, 3, 4} which omit copy 3 or 2!)
# Report RMS in ln(m) (matching run 1913's rms=0.048 metric) AND max_rel_err in m!
def fit_func(x3, m3, fname):
    import numpy as np
    lobs = np.log(np.array(m3, dtype=float))
    xarr = np.array(x3, dtype=float)
    def eval_lpred(c):
        if fname == "exp":
            lp = c * xarr
        elif fname == "cosh":
            lp = np.log(np.cosh(c * xarr))
        elif fname == "cosh2":
            lp = 2.0 * np.log(np.cosh(c * xarr))
        elif fname == "sinh":
            v = np.abs(np.sinh(c * xarr))
            if (v <= 1e-12).any(): return None
            lp = np.log(v)
        elif fname == "tanh":
            v = np.abs(np.tanh(c * xarr))
            if (v <= 1e-12).any(): return None
            lp = np.log(v)
        else:
            return None
        # optimal shift ln(A) = mean(lobs - lp)
        a = float(np.mean(lobs - lp))
        diff = (a + lp) - lobs
        rms_ln = float(np.sqrt(np.mean(diff**2)))
        rel = np.exp(diff) - 1.0
        # exact minimax rel error scaling:
        ratios = m3 / np.exp(lp)
        A_opt = 2.0 * ratios.min() * ratios.max() / (ratios.min() + ratios.max())
        max_rel = float(np.max(np.abs(A_opt * np.exp(lp) / m3 - 1.0)))
        return rms_ln, max_rel, a

    if fname == "exp":
        mx, my = float(xarr.mean()), float(lobs.mean())
        den = float(np.sum((xarr - mx)**2))
        if den == 0: return None
        c_opt = float(np.sum((xarr - mx) * (lobs - my)) / den)
        r = eval_lpred(c_opt)
        return {"c": c_opt, "rms_ln": r[0], "max_rel_err": r[1]}
    # Grid + refine for non-linear 1-param maps c in [-6, 6] nonzero:
    best = None
    for c in np.linspace(-6.0, 6.0, 2401):
        if abs(c) < 0.02: continue
        r = eval_lpred(float(c))
        if r is not None and (best is None or r[0] < best["rms_ln"]):
            best = {"c": float(c), "rms_ln": r[0], "max_rel_err": r[1]}
    return best

subsets = [(1,2,3), (1,2,4), (1,3,4), (2,3,4)]
e_species = [k for k in p7 if k.startswith("e|") or k.startswith("e^c|")]
all_lepton_fits = []
mono123_exp_fits = []
for sub in subsets:
    for sp in e_species:
        for ck in count_keys:
            vals = [p7[sp][str(c)][ck] for c in sub]
            if len(set(vals)) < 3: continue
            if not (vals[0] < vals[1] < vals[2] or vals[0] > vals[1] > vals[2]): continue
            fnames = ["exp", "cosh", "cosh2", "sinh", "tanh"] if sub == (1,2,3) or ck in ("F", "height", "R1", "R5", "R6") else ["exp"]
            for fn in fnames:
                rf = fit_func(vals, lepton_masses, fn)
                if rf is not None:
                    rec = (rf["rms_ln"], rf["max_rel_err"], sub, sp, ck, fn, vals, rf["c"])
                    all_lepton_fits.append(rec)
                    if sub == (1,2,3) and fn == "exp":
                        mono123_exp_fits.append(rec)

all_lepton_fits.sort(key=lambda t: t[0])
mono123_exp_fits.sort(key=lambda t: t[0])
print("\n[A] Strict copies (1,2,3), m ~ exp(c * count):")
for rms_ln, max_rel, sub, sp, ck, fn, vals, cval in mono123_exp_fits[:6]:
    print(f"  {sp:8s} {ck:16s} vals={vals} c={cval:+.4f} rms_ln={rms_ln:.4f} max_rel={max_rel*100:.2f}%")

print("\n[B] All 3-copy subsets & Hinge maps for leptons (run 1913 baseline rms_ln = 0.048):")
for rms_ln, max_rel, sub, sp, ck, fn, vals, cval in all_lepton_fits[:12]:
    print(f"  sub={sub} {sp:8s} {ck:12s} {fn:6s} vals={vals} c={cval:+.4f} rms_ln={rms_ln:.4f} max_rel={max_rel*100:.2f}%")

# Check cross-kind slope ratios on F / height / (1,2,4) & (1,3,4) and (1,2,3):
cross_kind = {}
for sub in [(1,2,3), (1,2,4), (1,3,4)]:
    sub_res = {}
    for kname, pref, ms in [("e_LH", "e|", lepton_masses), ("e^c_RH", "e^c|", lepton_masses),
                            ("u_LH", "u|", up_masses), ("u^c_RH", "u^c|", up_masses),
                            ("d_LH", "d|", down_masses), ("d^c_RH", "d^c|", down_masses)]:
        sps = [k for k in sorted(p7) if k.startswith(pref)]
        vals = [sum(p7[sp][str(c)]["F"] for sp in sps)/len(sps) for c in sub]
        rf = fit_func(vals, ms, "exp")
        sub_res[kname] = {"F_vals": vals, "c": rf["c"], "rms_ln": rf["rms_ln"], "max_rel_err": rf["max_rel_err"]}
    # Ratios of c_kind / c_e:
    ce = abs(sub_res["e_LH"]["c"])
    sub_res["ratios_to_e"] = {k: abs(v["c"])/ce for k, v in sub_res.items()}
    cross_kind[str(sub)] = sub_res
    print(f"\nCross-kind exp(c*F) on subset {sub}:")
    for k in ["e_LH", "u_LH", "d_LH"]:
        v = sub_res[k]
        print(f"  {k:6s}: F={v['F_vals']} c={v['c']:+.4f} ratio_to_e={abs(v['c'])/ce:.4f} rms_ln={v['rms_ln']:.4f} max_rel={v['max_rel_err']*100:.2f}%")

out = {
    "pdg_masses_MeV": pdg,
    "run1913_baseline_rms_ln": 0.048,
    "strict_123_exp_best": [
        {"species": sp, "count": ck, "vals": vals, "c": cval, "rms_ln": rms_ln, "max_rel_err": max_rel}
        for rms_ln, max_rel, sub, sp, ck, fn, vals, cval in mono123_exp_fits[:10]
    ],
    "all_subsets_hinge_top15": [
        {"subset": list(sub), "species": sp, "count": ck, "func": fn, "vals": vals, "c": cval, "rms_ln": rms_ln, "max_rel_err": max_rel}
        for rms_ln, max_rel, sub, sp, ck, fn, vals, cval in all_lepton_fits[:15]
    ],
    "cross_kind_exp_F": cross_kind,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out, f, indent=2)
print("O6 DONE")
