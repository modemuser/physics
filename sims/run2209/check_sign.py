"""run2209 extra check: how much the relative sign S_kappa S_kappa' of the lower component matters with the full well
(the pseudospin control in out_check.txt cannot see it: with Sigma = 0 it is a change of basis signs)."""
import sys, os, importlib.util, numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
s = importlib.util.spec_from_file_location("r9", os.path.join(HERE, "run.py")); r = importlib.util.module_from_spec(s); s.loader.exec_module(r)
for Z, N in ((92, 146), (68, 98)):
    for flip in (False, True):
        tot = 0; lv = []
        for kind in "np":
            nu = r.Nucleus(Z, N, kind, flipS=flip)
            (sh, sm, lam, fl), lev = nu.shell(0.3, 0.04); tot += sh - sm
            if kind == "n": lv = sorted(x[0] for x in lev)[N // 2 - 3: N // 2 + 3]
        print(f"Z={Z} N={N} b2=0.3 b4=0.04 {'S sign removed' if flip else 'S sign kept   '}: dE {tot:+.6f}; neutron levels near the Fermi level "
              + " ".join(f"{e:+.5f}" for e in lv))
