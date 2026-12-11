"""Run 1082: the 15 turns of the body's four complex numbers as left and right multiplications of the octonion (see lab_notes.md)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("w2_ = w3 = 0.0")[0]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(src)
HERE = os.path.dirname(os.path.abspath(__file__))
E = np.eye(8); NAMES = ["1", "i", "j", "k", "l", "il", "jl", "kl"]
L = [Lm(E[a]) for a in range(8)]; Rr = [Rm(E[a]) for a in range(8)]
Jc = L[6] @ L[7]                                    # "times i" of the four complex numbers; the sign that gives sigma_x sigma_y = i sigma_z
if np.abs(Jc @ Jc + np.eye(8)).max() > 1e-12: raise SystemExit("Jc is not a complex structure")
# generators as "minus i times a Pauli product": A = -i G  ->  G = Jc A
ty = Jc @ rotE; tx = Jc @ GE; tz = -Jc @ tx @ ty
sig = [tz @ (Jc @ L[a]) for a in (1, 2, 3)]         # L_i = -i tau_z sigma_x etc.
for G in [ty, tx, tz] + sig:
    assert np.abs(G @ G - np.eye(8)).max() < 1e-12 and np.abs(G @ Jc - Jc @ G).max() < 1e-12
assert np.abs(sig[0] @ sig[1] - Jc @ sig[2]).max() < 1e-12 and np.abs(tx @ ty - Jc @ tz).max() < 1e-12
TAU = dict(o=np.eye(8), x=tx, y=ty, z=tz); SG = dict(o=np.eye(8), x=sig[0], y=sig[1], z=sig[2])
basis = [L[a] for a in range(1, 8)] + [Rr[a] for a in range(1, 8)]; B = np.array([b.ravel() for b in basis]).T
OUT = {}
print("turn (minus i times ...)   left part                 right part                rest (in the 14)")
def show(c, off):
    return " ".join("%+.2f %s" % (c[off + a], NAMES[a + 1]) for a in range(7) if abs(c[off + a]) > 1e-9) or "-"
for t in "oxyz":
    for s in "oxyz":
        if t + s == "oo": continue
        A = -Jc @ TAU[t] @ SG[s]                   # the real 8 x 8 generator of exp(-i a tau sigma)
        c, *_ = np.linalg.lstsq(B, A.ravel(), rcond=None); rest = np.linalg.norm(A.ravel() - B @ c) / np.linalg.norm(A)
        OUT[t + s] = dict(left=c[:7].tolist(), right=c[7:].tolist(), rest=float(rest))
        print("  tau_%s sigma_%s:   %-25s %-25s %.2f" % (t, s, show(c, 0), show(c, 7), rest))
A = -Jc; c, *_ = np.linalg.lstsq(B, A.ravel(), rcond=None); print("  the phase (times -i):   %-25s %-25s %.2f" % (show(c, 0), show(c, 7), np.linalg.norm(A.ravel() - B @ c) / np.linalg.norm(A)))
json.dump(OUT, open(os.path.join(HERE, "res_two.json"), "w"), indent=1)
# every turn of the four complex numbers as one left unit or a product of two
print("\nas left multiplications, once or twice:")
single = {NAMES[a]: L[a] for a in range(1, 8)}; pair = {NAMES[a] + " . " + NAMES[b]: L[a] @ L[b] for a in range(1, 8) for b in range(a + 1, 8)}
cand = {**single, **pair}; TAB = {}
for t in "oxyz":
    for s in "oxyz":
        A = -Jc @ TAU[t] @ SG[s] if t + s != "oo" else -Jc
        hit = [("%s%s" % ("+" if np.abs(A - M).max() < 1e-12 else "-", n)) for n, M in cand.items() if min(np.abs(A - M).max(), np.abs(A + M).max()) < 1e-12]
        TAB[t + s] = hit; print("  %-16s = %s" % ("the phase" if t + s == "oo" else "tau_%s sigma_%s" % (t, s), ", ".join(hit) or "none"))
used = sum(len(v) for v in TAB.values()); print("  %d of the 16 are one unit or a product of two; pairs not among them: %s" % (used, ", ".join(n for n in pair if not any(n in h[1:] == True or h[1:] == n for v in TAB.values() for h in v))))
# is the product of two left multiplications the left multiplication by the product?
d = L[5] @ L[1]; o = om(E[5], E[1]); print("  L_il L_i against L_(il i): (il) i = %s; difference %.2f" % ("".join("%+g %s " % (o[a], NAMES[a]) for a in range(8) if o[a]), np.abs(d - Lm(o)).max()))
json.dump(dict(parts=OUT, products=TAB), open(os.path.join(HERE, "res_two.json"), "w"), indent=1)
