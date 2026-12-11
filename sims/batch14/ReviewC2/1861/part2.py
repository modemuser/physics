"""Run 1861, Part 2: the lifted tick w^ and lifted hub-less turn h^ on the 248 states (signed permutations of the 240 root vectors + Cartan part
determined by the permutation), the lifted mirrors w^^15, h^^15 (order 4), do they braid, what group.  Exact (integers)."""
import sys, json, io, contextlib, collections, time, itertools
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
import lib_batch9 as ln9
t0 = time.time()
OUT = []; RES = {}
def say(*a):
    s = f"[{time.time()-t0:6.1f}s] " + " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
R = ns37["R"].astype(np.int64); CM = ns37["CM"].astype(np.int64)
NS = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
Wh = np.rint(ns37["Wh"]).astype(np.int64)
assert (R == np.array(ln9.ROOTS, dtype=np.int64)).all()
wordG = [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]
import re
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
assert wordG == [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
say("setup done; HUB_LESS_8 =", ln9.HUB_LESS_8)
# ---------- signed permutations
class SP:
    __slots__ = ("p", "s")
    def __init__(self, p, s): self.p = p; self.s = s
    def key(self): return self.p.tobytes() + self.s.tobytes()
def from_mat(M):
    M = np.asarray(M)
    assert (np.abs(M[:240, 240:]).sum() == 0) and (np.abs(M[240:, :240]).sum() == 0)
    A = M[:240, :240]
    assert (np.abs(A).sum(axis=0) == 1).all()
    p = np.argmax(np.abs(A), axis=0).astype(np.int16); s = A[p, np.arange(240)].astype(np.int8)
    return SP(p, s)
IDN = SP(np.arange(240, dtype=np.int16), np.ones(240, dtype=np.int8))
def mul(A, B):   # A after B
    pb = B.p
    return SP(A.p[pb], (B.s * A.s[pb]).astype(np.int8))
def inv(A):
    p = np.empty(240, dtype=np.int16); p[A.p] = np.arange(240)
    s = np.empty(240, dtype=np.int8); s[A.p] = A.s      # A: e_i -> s_i e_{p_i}; inverse: e_{p_i} -> s_i e_i
    return SP(p, s)
def pw(A, k):
    if k < 0: A = inv(A); k = -k
    r = IDN; b = A
    while k:
        if k & 1: r = mul(r, b)
        b = mul(b, b); k >>= 1
    return r
def eqs(A, B): return bool((A.p == B.p).all() and (A.s == B.s).all())
def order(A, cap=10000):
    X = A; k = 1
    while not eqs(X, IDN):
        X = mul(X, A); k += 1
        if k > cap: return None
    return k
def torus(mu):   # t_mu: E_r -> (-1)^{<r,mu>} E_r with mu = exponents on the simple roots
    return SP(np.arange(240, dtype=np.int16), np.array([-1 if int(R[i] @ np.asarray(mu)) % 2 else 1 for i in range(240)], dtype=np.int8))
# sanity: composition agrees with matrix multiplication on samples
def to_mat(A):
    M = np.zeros((248, 248), dtype=np.int64)
    for i in range(240): M[A.p[i], i] = A.s[i]
    return M
wh = from_mat(Wh)
ghat_M = np.eye(248, dtype=np.int64)
for i in wordG: ghat_M = ghat_M @ NS[i]
ghat = from_mat(ghat_M)
hdir_M = np.eye(248, dtype=np.int64)
for k in ln9.HUB_LESS_8: hdir_M = NS[k - 1] @ hdir_M
hdir = from_mat(hdir_M)
assert (to_mat(mul(ghat, wh))[:240, :240] == (ghat_M @ Wh)[:240, :240]).all(), "composition check"
say("composition check ok")
hconj = mul(ghat, mul(wh, inv(ghat)))
say("order w^ =", order(wh), "; order h^ (direct) =", order(hdir), "; order g^ h-conj =", order(hconj))
# difference of the two lifts of H: torus element
Dt = mul(hconj, inv(hdir))
assert (Dt.p == IDN.p).all()
say("h^conj h^direct^-1 is a sign element (diagonal): True; number of -1 signs:", int((Dt.s == -1).sum()))
# find mu with Dt = t_mu
mus = []
for m in itertools.product((0, 1), repeat=8):
    if (torus(m).s == Dt.s).all(): mus.append(m)
say("so  g^ w^ g^^-1 = t_mu h^_direct  with mu =", mus)
RES["lift_difference_mu"] = mus
# are they equal at the 15th power? and other powers
for name, hh in (("conj", hconj), ("direct", hdir)):
    pass
for k in (30, 20, 15, 12, 10, 6, 5, 3, 1):
    RES.setdefault("h_conj_vs_direct_power", {})[k] = eqs(pw(hconj, k), pw(hdir, k))
say("pow k of h^conj equals pow k of h^direct for k:", RES["h_conj_vs_direct_power"])
RES["orders"] = dict(w=order(wh), h_direct=order(hdir), h_conj=order(hconj), w15=order(pw(wh, 15)), h15_direct=order(pw(hdir, 15)), h15_conj=order(pw(hconj, 15)))
say(json.dumps(RES["orders"]))
# ---------- group tools
def enum(gens, cap):
    seen = {IDN.key(): IDN}; q = collections.deque([IDN]); capped = False
    while q:
        c = q.popleft()
        for g in gens:
            n = mul(g, c); k = n.key()
            if k not in seen:
                seen[k] = n; q.append(n)
                if len(seen) >= cap: return seen, True
    return seen, False
def braid(a, b): return eqs(mul(a, mul(b, a)), mul(b, mul(a, b)))
def sp_perm(A):    # permutation of 480 points: (i,+) -> i, (i,-) -> 240+i
    img = np.empty(480, dtype=np.int64)
    pos = np.where(A.s == 1, A.p, A.p + 240); neg = np.where(A.s == 1, A.p + 240, A.p)
    img[:240] = pos; img[240:] = neg
    return Permutation([int(x) for x in img])
def identify(gens, els=None):
    G = PermutationGroup([sp_perm(g) for g in gens])
    out = {"order": int(G.order())}
    if out["order"] <= 20000:
        Z = G.center(); D = G.derived_subgroup()
        out["centre_order"] = int(Z.order()); out["centre_cyclic"] = bool(Z.is_cyclic)
        out["derived_order"] = int(D.order()); out["derived_perfect"] = bool(D.derived_subgroup().order() == D.order())
        out["derived2_order"] = int(D.derived_subgroup().order())
        if out["order"] <= 3000:
            out["element_orders"] = dict(sorted(collections.Counter(int(e.order()) for e in G.elements).items()))
            if out["derived_order"] <= 3000:
                out["derived_element_orders"] = dict(sorted(collections.Counter(int(e.order()) for e in D.elements).items()))
        out["abelianisation_order"] = out["order"] // out["derived_order"]
    return out
# ---------- 2(a) the lifted mirrors
a0 = pw(wh, 15)
bc = pw(hconj, 15); bd = pw(hdir, 15)
say("\n== 2(a) lifted mirrors a = w^^15, b = h^^15 (conj-lift and direct-lift)")
for nm, b in (("b_conj", bc), ("b_direct", bd)):
    r = {"order_a": order(a0), "order_b": order(b), "aba=bab": braid(a0, b), "a b^-1 braid": braid(a0, inv(b)), "a^-1 b braid": braid(inv(a0), b), "a^-1 b^-1 braid": braid(inv(a0), inv(b)),
         "a^2 = b^2 (the day's sign)?": eqs(mul(a0, a0), mul(b, b)), "[a^2,b] = 1": eqs(mul(mul(a0, a0), b), mul(b, mul(a0, a0)))}
    els, capped = enum([a0, b], 5000); r["group_order_by_BFS"] = len(els); r["capped"] = capped
    r.update(identify([a0, b])); RES["mirrors_" + nm] = r; say(nm, json.dumps(r))
# presentation check: coset enumeration of <a,b | a^4, b^4, aba=bab> and root-level images
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
F_, fa, fb = free_group("a b")
G8 = int(FpGroup(F_, [fa**4, fb**4, fa*fb*fa*(fb*fa*fb)**-1]).order())
say("coset enumeration <a,b | a^4, b^4, aba = bab> has order", G8); RES["G8_presented_order"] = G8
# root level: s_gamma, s_alpha2
# ---------- 2(a) torus twists of the mirrors
say("\n== 2(a) all sign twists of the mirrors: a = t a0, b = t' b0 (t, t' in the 256 sign elements), order-4 ones")
T = {m: torus(m) for m in itertools.product((0, 1), repeat=8)}
def twisted_survey(b0, label, cap=400):
    A_ok = [(m, mul(T[m], a0)) for m in T if order(mul(T[m], a0)) == 4]
    B_ok = [(m, mul(T[m], b0)) for m in T if order(mul(T[m], b0)) == 4]
    say(label, ": twists of a with order 4:", len(A_ok), "of 256; of b:", len(B_ok))
    tally = collections.Counter(); examples = {}
    t1 = time.time()
    for ma, a in A_ok:
        for mb, b in B_ok:
            br = braid(a, b)
            els, capped = enum([a, b], cap)
            key = (len(els) if not capped else f">={cap}", br)
            tally[key] += 1
            if key not in examples: examples[key] = (ma, mb)
    say(label, "tally (group order, braids):", {str(k): v for k, v in sorted(tally.items(), key=lambda kv: str(kv[0]))}, f"({time.time()-t1:.0f}s)")
    return A_ok, B_ok, tally, examples
for nm, b0 in (("direct", bd), ("conj", bc)):
    A_ok, B_ok, tally, examples = twisted_survey(b0, nm)
    RES["twist_" + nm] = {"n_a": len(A_ok), "n_b": len(B_ok), "tally": {str(k): v for k, v in tally.items()}, "examples": {str(k): v for k, v in examples.items()}}
    # identify the groups for the braiding classes
    ids = {}
    for key, (ma, mb) in examples.items():
        a = mul(T[ma], a0); b = mul(T[mb], b0)
        if key[1]:
            ids[str(key)] = identify([a, b]); ids[str(key)]["twist"] = (ma, mb)
    RES["twist_" + nm]["braiding_classes_identified"] = ids
    for k, v in ids.items(): say("  ", nm, k, json.dumps(v))
# ---------- 2(b) other powers
say("\n== 2(b) <w^^k, h^^k>")
RES["powers"] = {}
for k in (30, 20, 15, 12, 10, 6, 5, 3, 40, 36, 24, 25, 45):
    a = pw(wh, k)
    for nm, hh in (("direct", hdir), ("conj", hconj)):
        b = pw(hh, k)
        cap = 300000 if k >= 5 else 100000
        t1 = time.time()
        els, capped = enum([a, b], cap)
        r = {"order_a": order(a), "order_b": order(b), "aba=bab": braid(a, b), "a^-1,b^-1 braid": braid(inv(a), inv(b)), "a b^-1 braid": braid(a, inv(b)), "a^-1 b braid": braid(inv(a), b), "group_order": len(els), "capped": capped}
        if not capped and len(els) <= 20000: r.update(identify([a, b]))
        RES["powers"][f"k{k}_{nm}"] = r; say(f"k={k} ({nm}) [{time.time()-t1:.0f}s]:", json.dumps(r))

# ---------- proper lifts of the odd clocks: elements of ORDER p lying over W^(30/p) : w^^40 (3), w^^36 (5); twists
say("\n== lifted clocks of order exactly 3 and 5: a = t w^^40 (over W^10), a = t w^^36 (over W^6); twist survey (braid first, BFS only when braiding)")
RES["clock_twists"] = {}
for k, pr in ((40, 3), (36, 5)):
    for nm, hh in (("direct", hdir), ("conj", hconj)):
        a1 = pw(wh, k); b1 = pw(hh, k)
        A_ok = [(m, mul(T[m], a1)) for m in T if order(mul(T[m], a1)) == pr]
        B_ok = [(m, mul(T[m], b1)) for m in T if order(mul(T[m], b1)) == pr]
        tally = collections.Counter(); ex = {}
        t1 = time.time()
        for ma, a in A_ok:
            for mb, b in B_ok:
                br = braid(a, b)
                if br:
                    els, capped = enum([a, b], 3000); key = (len(els) if not capped else ">=3000", True)
                else: key = ("not tested", False)
                tally[key] += 1
                if key not in ex: ex[key] = (ma, mb)
        say(f"k={k} p={pr} {nm}: order-{pr} twists of a: {len(A_ok)}, of b: {len(B_ok)}; tally", {str(kk): v for kk, v in tally.items()}, f"[{time.time()-t1:.0f}s]")
        RES["clock_twists"][f"k{k}_{nm}"] = {"n_a": len(A_ok), "n_b": len(B_ok), "tally": {str(kk): v for kk, v in tally.items()}, "examples": {str(kk): v for kk, v in ex.items()}}
        for kk, (ma, mb) in ex.items():
            if kk[1]:
                a = mul(T[ma], a1); b = mul(T[mb], b1); r = identify([a, b]); r["twist"] = (ma, mb); RES["clock_twists"][f"k{k}_{nm}"]["identified_" + str(kk)] = r; say("   ", json.dumps(r))
# the non-braiding order-48 group of twisted mirrors, one example
done = False
for ma, a in [(m, mul(T[m], a0)) for m in T if order(mul(T[m], a0)) == 4]:
    for mb, b in [(m, mul(T[m], bd)) for m in T if order(mul(T[m], bd)) == 4]:
        if not braid(a, b):
            r = identify([a, b]); r["twist"] = (ma, mb); RES["mirror_twist_nonbraid_example"] = r; say("non-braiding twisted mirrors:", json.dumps(r)); done = True; break
    if done: break
json.dump(RES, open(ROOT + "/sims/batch14/ReviewC2/1861/results_part2.json", "w"), indent=1, default=str)
open(ROOT + "/sims/batch14/ReviewC2/1861/out_part2.txt", "w").write("\n".join(OUT))
