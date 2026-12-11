"""Run 1059: a walker's coins read from the Critters box. See lab_notes.md."""
import sys, pathlib, json
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "run928"))
import ca916

def bits(word_row):
    """(W,) uint64 -> (64 W,) of 0/1."""
    return np.unpackbits(word_row.view(np.uint8), bitorder="little").astype(np.int8)

def run(L, T, W, seed, random_path=False):
    rng = np.random.default_rng(seed)
    path = np.random.default_rng(7).integers(0, L, size=(T, 2))
    S = ca916.random_state(L, W, rng)
    R = 64 * W
    coins = {k: np.empty((T, R), dtype=np.int8) for k in ["F", "FP", "M", "MP"]}
    for t in range(T):
        f = 2 * bits(S[0, 0]) - 1
        i, j = (path[t] if random_path else ((7 * t) % L, (11 * t) % L))
        m = 2 * bits(S[i, j]) - 1
        sg = -1 if t % 2 else 1
        coins["F"][t], coins["FP"][t], coins["M"][t], coins["MP"][t] = f, sg * f, m, sg * m
        S = ca916.step(S, ca916.critters, t % 2)
    out = {}
    for k, c in coins.items():
        c = c.astype(np.float64)
        res = {"mean": float(c.mean()), "mean_err": float(1 / np.sqrt(c.size))}
        res["cov"] = {j: float((c[:-j] * c[j:]).mean()) for j in [1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 31, 32, 63, 64, 255, 256]}
        res["cov_err"] = float(1 / np.sqrt((T - 256) * R))
        cs = np.cumsum(c, axis=0)
        res["var_ratio"] = {}
        for Tw in [16, 64, 256, 1024, 4096]:
            if Tw <= T:
                # non-overlapping windows
                nwin = T // Tw
                ends = cs[Tw - 1::Tw][:nwin]
                sums = np.diff(np.vstack([np.zeros((1, R)), ends]), axis=0)
                v = (sums ** 2).mean() / Tw
                err = np.sqrt(2.0 / (nwin * R))
                res["var_ratio"][Tw] = (float(v), float(err))
        out[k] = res
    return out

if __name__ == "__main__":
    ca916.self_check()
    # usage: coins1059.py [long]   (long: L = 32, 64 with T = 16384 and a schedule of cells drawn once at random)
    long = len(sys.argv) > 1 and sys.argv[1] == "long"
    sizes, T, W = ([32, 64], 16384, 128) if long else ([8, 16, 32], 2048, 256)
    allres = {}
    for L in sizes:
        r = run(L, T, W, seed=1059 + L, random_path=long)
        allres[L] = r
        n = L * L
        print(f"\nL = {L}, n = {n}, 1/n = {1/n:.5f}", flush=True)
        for k, res in r.items():
            print(f" {k:2s} mean {res['mean']:+.5f} (+-{res['mean_err']:.5f})")
            print("    cov lag " + " ".join(f"{j}:{v:+.4f}" for j, v in res["cov"].items()) + f"  (+-{res['cov_err']:.4f})")
            print("    Var(S_T)/T " + " ".join(f"T={Tw}: {v:.4f}+-{e:.4f}" for Tw, (v, e) in res["var_ratio"].items()), flush=True)
        print(f"    predicted M: {1-1/n:.4f}")
    name = "results1059_long.json" if long else "results1059.json"
    json.dump(allres, open(pathlib.Path(__file__).parent / name, "w"), indent=1)
