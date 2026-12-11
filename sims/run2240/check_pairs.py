"""Run 2240 (B) checks: (1) the minimal-orbit sl2 (centraliser E7) pairs with exactly E7's 44 nonzero sl2 classes;
(2) every so(4) inside so(16) inside E8 (CRY-1988's census, both spinor chiralities) is among the realised characters."""
import sys, os, json, itertools, collections
sys.argv = [sys.argv[0], "1"]
import io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "e8_pairs.py")).read())
# (1) minimal orbit: labels on alpha_8 only
cmin = [c for c in chars if list(c) == [0, 0, 0, 0, 0, 0, 0, 1]][0]
Lset = list(range(7)); CL = Cm[np.ix_(Lset, Lset)].astype(float); CLinv = np.linalg.inv(CL)
got = set()
for cl in itertools.product((0, 1, 2), repeat=7):
    if not any(cl): continue
    x2 = np.zeros(8); x2[Lset] = CLinv @ np.array(cl, float); d2f = Cm @ x2; d2 = np.rint(d2f).astype(int)
    if not np.allclose(d2f, d2, atol=1e-9): continue
    if construct(cmin, d2): got.add(cl)
print("sl2 classes in the minimal sl2's centraliser (E7 expects 44):", len(got))
# (2) so(4) in so(16): real 16-dim reps of sl2+sl2, both factors nontrivial
irr = [(a, b) for a in range(0, 16) for b in range(0, 16) if (a + 1) * (b + 1) <= 16]
def reps(rem, start, cur):
    if rem == 0: yield list(cur); return
    for k in range(start, len(irr)):
        a, b = irr[k]; d = (a + 1) * (b + 1)
        step = 2 if (a + b) % 2 else 1       # quaternionic irreps in pairs
        if step * d <= rem:
            yield from reps(rem - step * d, k, cur + [irr[k]] * step)
            # allow more copies via recursion at the same k
real = [r for r in reps(16, 0, [])]
miss = 0; tot = 0; realised = set(found.keys())
for r in real:
    if all(a == 0 for a, b in r) or all(b == 0 for a, b in r): continue
    w = []
    for a, b in r:
        for s in range(a + 1):
            for t in range(b + 1): w.append((a - 2 * s, b - 2 * t))
    # 8 positive representatives: drop one of each (w, -w) pair; zeros in pairs
    cnt = collections.Counter(w); pos = []
    for k in sorted(cnt):
        if k > (0, 0): pos += [k] * cnt[k]
    pos += [(0, 0)] * (cnt[(0, 0)] // 2)
    assert len(pos) == 8, (r, pos)
    h1 = np.array([p[0] for p in pos]); h2 = np.array([p[1] for p in pos])
    for chir in (0, 1):
        v1, v2 = [0] * 8, [0] * 8
        for i, j in itertools.combinations(range(8), 2):
            for si in (1, -1):
                for sj in (1, -1):
                    v1.append(si * h1[i] + sj * h1[j]); v2.append(si * h2[i] + sj * h2[j])
        for s in itertools.product((1, -1), repeat=8):
            if s.count(-1) % 2 == chir:
                v1.append(sum(x * y for x, y in zip(s, h1)) // 2 if sum(x * y for x, y in zip(s, h1)) % 2 == 0 else None)
                v2.append(sum(x * y for x, y in zip(s, h2)) // 2 if sum(x * y for x, y in zip(s, h2)) % 2 == 0 else None)
        if None in v1 or None in v2: continue   # spinor weights not integral: not an embedding into E8 as sl2's
        pe = peel2(v1, v2)
        tot += 1
        key = tuple(sorted(pe.items())); keysw = tuple(sorted(((b, a), m) for (a, b), m in pe.items()))
        if min(key, keysw) not in realised: miss += 1; print("MISSING", r, chir)
print(f"so(16) census: {tot} embeddings (with chirality), {miss} characters not among the realised ones")
