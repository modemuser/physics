"""run2208: REPLACE the nuclear chart's hand-put shells (closures, LAYER = 1/4, layers + inner of src/python/physics/nucleus.py, CRY-1869)
by the walk's Strutinsky shell correction (run 2206's shells.npz, CRY-2019); refit PAIR, UNIT, c; binding by region and
half-lives as paper/figures/make_nuclear_chart.py does it; pairing variants (C); a candidate chart written HERE only.

    .venv/bin/python sims/run2208/run.py > sims/run2208/out.txt

A GUIDE throughout: every number is a fit to measured binding. holodeck/, paper/figures/ and sims/run2206 are read only.
"""
import sys, os, io, math, json, contextlib
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "paper", "figures")); sys.path.insert(0, os.path.join(ROOT, "holodeck"))
with contextlib.redirect_stdout(io.StringIO()):
    import make_nuclear_chart as MC          # the 'before' lifetimes are computed on import; nothing is written on import
from physics import nucleus as nu

M = MC.M; KEYS = list(M)
FIT = [k for k in KEYS if k[0] + k[1] >= 16 and k[0] >= 8 and k[1] >= 8]       # the chart's 2457
TAB = np.load(os.path.join(ROOT, "sims", "run2206", "shells.npz"))["tab"]
ZMAX, NMAX = TAB.shape[0] - 1, TAB.shape[1] - 1


def dE(Z, N):
    """run 2206's dE_shell = (sharp - smooth) neutrons + protons, walk units; 0 outside the table or where no crossing."""
    if Z > ZMAX or N > NMAX or Z < 2 or N < 2: return 0.0
    v = TAB[Z, N, 0] + TAB[Z, N, 1]
    return float(v) if np.isfinite(v) else 0.0


# ------------------------------------------------------------------ columns: B = fixed + sum coef * column
def fixed(Z, N):
    u = (Z + N) / 4
    return u * nu.HE4 - nu.BIT * nu.kind_bits(Z, N)


def col_pair(Z, N):            # joining(u) / PAIR (equal to pairs(u) - 1, test_nucleus's column, for A >= 8)
    u = (Z + N) / 4
    return nu._between(lambda n: max(nu._pairs_whole(n) - 1, 0), u) if u > 1 else 0.0


def _cnt(f):
    return lambda Z, N: -(f(Z, N) - (Z + N) / 4 * f(2, 2))


col_chart = _cnt(lambda z, n: nu.push(z, n) + nu.LAYER * (nu.layers(z, n) + nu.inner(z, n)) + nu.odd(z, n))
col_noshell = _cnt(lambda z, n: nu.push(z, n) + nu.odd(z, n))
col_noodd = _cnt(lambda z, n: nu.push(z, n))
col_shell = lambda Z, N: -dE(Z, N)


def col_ap(Z, N):              # textbook pairing: +1/sqrt(A) even-even, 0 odd A, -1/sqrt(A) odd-odd
    A = Z + N
    return (1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0) / math.sqrt(A)


def col_oddcost(Z, N):         # the same odd-even step without the smooth part: an odd nucleon costs a_p / sqrt(A)
    return -((Z % 2) + (N % 2)) / math.sqrt(Z + N)


VARIANTS = {   # name: (columns, fitted names, what it is)
    "chart (refit check)": ([col_pair, col_chart], ["PAIR", "UNIT"], "nucleus.py as it is"),
    "A0: hand shells removed": ([col_pair, col_noshell], ["PAIR", "UNIT"], "layers and inner removed, nothing put back"),
    "A: walk shells replace hand shells": ([col_pair, col_noshell, col_shell], ["PAIR", "UNIT", "c"], "A0 - c dE_shell"),
    "C1: A + free a_p/sqrt(A)": ([col_pair, col_noshell, col_shell, col_ap], ["PAIR", "UNIT", "c", "a_p"], "odd() kept"),
    "C2: A, odd() -> free a_p/sqrt(A)": ([col_pair, col_noodd, col_shell, col_ap], ["PAIR", "UNIT", "c", "a_p"], "odd() removed"),
    "C2b: A, odd() -> free a_p n_odd/sqrt(A)": ([col_pair, col_noodd, col_shell, col_oddcost], ["PAIR", "UNIT", "c", "a_p"],
                                                "odd() removed; added after C2 was seen (post hoc)"),
    "C3: chart + free a_p/sqrt(A)": ([col_pair, col_chart, col_ap], ["PAIR", "UNIT", "a_p"], "is odd() covering pairing in the chart?"),
}


def fit(cols):
    X = np.array([[c(*k) for c in cols] for k in FIT]); y = np.array([M[k] - fixed(*k) for k in FIT])
    return np.linalg.lstsq(X, y, rcond=None)[0]


def make(cols, coef):
    def plc(z, n): return fixed(z, n) + sum(a * c(z, n) for a, c in zip(coef, cols))
    held = {}
    def B(Z, N):                                   # nucleus.py's no-loss rule, unchanged
        todo = [(Z, N)]
        while todo:
            z, n = todo[-1]
            if (z, n) in held: todo.pop(); continue
            below = [k for k in ((z - 1, n), (z, n - 1)) if k[0] >= 2 and k[1] >= 2]
            miss = [k for k in below if k not in held]
            if miss: todo.extend(miss); continue
            held[(z, n)] = max([plc(z, n)] + [held[k] for k in below]); todo.pop()
        return held[(Z, N)]
    return B, plc


BANDS = [('A < 16', lambda Z, N: Z + N < 16), ('16 <= A < 100', lambda Z, N: 16 <= Z + N < 100),
         ('100 <= A < 150', lambda Z, N: 100 <= Z + N < 150), ('150 <= A <= 208', lambda Z, N: 150 <= Z + N <= 208),
         ('A > 208', lambda Z, N: Z + N > 208), ('N = Z', lambda Z, N: N == Z), ('N or Z = 28', lambda Z, N: 28 in (Z, N)),
         ('N or Z = 50', lambda Z, N: 50 in (Z, N)), ('N or Z = 82', lambda Z, N: 82 in (Z, N)), ('N = 126', lambda Z, N: N == 126)]
NAMED = (('O-16', (8, 8)), ('Ca-40', (20, 20)), ('Ca-48', (20, 28)), ('Ni-56', (28, 28)), ('Zr-90', (40, 50)), ('Sn-100', (50, 50)),
         ('Sn-132', (50, 82)), ('Sm-154', (62, 92)), ('Pb-208', (82, 126)), ('U-238', (92, 146)))


def report(name, B):
    d = np.array([M[k] - B(*k) for k in KEYS])
    dfit = np.array([M[k] - B(*k) for k in FIT])
    out = dict(mean=float(np.mean(np.abs(d))), rms=float(np.sqrt(np.mean(d ** 2))), mean_fit=float(np.mean(np.abs(dfit))),
               w1=float(np.mean(np.abs(d) < 1)), w2=float(np.mean(np.abs(d) < 2)), regions={}, named={})
    print(f"   all {len(KEYS)}: mean |miss| {out['mean']:.3f} MeV, rms {out['rms']:.3f};  on the 2457 fitted: {out['mean_fit']:.3f};"
          f"  within 1 MeV {100 * out['w1']:.1f}%, within 2 {100 * out['w2']:.1f}%")
    print("   by region: count, mean |miss|, mean signed (measured less calculated)")
    for nm, sel in BANDS:
        v = np.array([d[i] for i, k in enumerate(KEYS) if sel(*k)])
        out["regions"][nm] = (len(v), float(np.mean(np.abs(v))), float(np.mean(v)))
        print(f"      {nm:16s} {len(v):5d}  {np.mean(np.abs(v)):5.2f}  {np.mean(v):+5.2f}")
    print("   named: " + ", ".join(f"{nm} {M[k] - B(*k):+.2f}" for nm, k in NAMED if k in M))
    for nm, k in NAMED:
        if k in M: out["named"][nm] = float(M[k] - B(*k))
    return out, d


def main():
    res = {}
    print("run2208: the walk's shells REPLACE the chart's hand shells (a GUIDE: fits to measured binding)")
    print(f"measured nuclei {len(KEYS)}; fitted on {len(FIT)} (A >= 16, Z, N >= 8), linear least squares as test_nucleus.refit()")
    print(f"dE_shell from sims/run2206/shells.npz: min {min(dE(*k) for k in KEYS):+.4f}, max {max(dE(*k) for k in KEYS):+.4f} walk units "
          f"on the measured; dE(He-4) = {dE(2, 2):+.4f} (not taken off per unit: He-4 is not exact in A, C1, C2)")

    print("\n== BEFORE: the chart (src/python/physics/nucleus.py, CRY-1869), its own PAIR, UNIT")
    res["chart"] = report("chart", nu.binding)[0]
    res["chart"]["coef"] = {"PAIR": nu.PAIR, "UNIT": nu.UNIT}

    builds = {}
    for name, (cols, names, what) in VARIANTS.items():
        coef = fit(cols)
        B, plc = make(cols, coef)
        builds[name] = (B, plc)
        print(f"\n== {name} ({what}); fitted: " + ", ".join(f"{n} = {v:.4f}" for n, v in zip(names, coef)))
        r, _ = report(name, B)
        r["coef"] = dict(zip(names, map(float, coef))); res[name] = r

    print("\n== HALF-LIVES (make_nuclear_chart.lifetimes() and half_life_numbers(), imported unchanged; three clock numbers refit)")
    MC.half_life_numbers("BEFORE: the chart, src/python/physics/nucleus.py", MC.LIFE, MC.MODE, MC.CLOCK, MC.QB)
    lives = {}
    for name in ("A0: hand shells removed", "A: walk shells replace hand shells", "C1: A + free a_p/sqrt(A)",
                 "C2: A, odd() -> free a_p/sqrt(A)", "C2b: A, odd() -> free a_p n_odd/sqrt(A)"):
        B, plc = builds[name]
        life, mode, clock, q = MC.lifetimes(B, plc)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            MC.half_life_numbers(f"AFTER, {name}", life, mode, clock, q)
        print(buf.getvalue(), end="")
        res[name]["half_lives"] = buf.getvalue()
        lives[name] = (life, mode)

    # candidate chart for A: the chart's own build() with its module globals swapped (nothing in paper/ written)
    name = "A: walk shells replace hand shells"
    B, _ = builds[name]; life, mode = lives[name]
    MC.CALC = {k: B(*k) for k in M}; MC.DIFF = {k: M[k] - MC.CALC[k] for k in M}; MC.LIFE = life; MC.MODE = mode
    svg = os.path.join(HERE, "nuclear_chart_walk_shells.svg")
    open(svg, "w").write(MC.build())
    print(f"\nwrote {os.path.relpath(svg, ROOT)} (the chart's five panels; (b), (c), (e) from variant A)")
    json.dump(res, open(os.path.join(HERE, "results.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
