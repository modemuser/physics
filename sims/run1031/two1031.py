"""Run 1031: the walk on the 27 links of two steps; every turning rule that keeps the thirteen kinds of pattern
apart (see lab_notes.md). usage: two1031.py"""
import itertools, json, os, sys
from collections import Counter, defaultdict
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
D = np.array(list(itertools.product((-2, 0, 2), repeat=3)), float)            # the 27 displacements
# patterns along one axis: all equal, by direction, moved-or-stayed (orthonormal over -2, 0, 2)
p = [lambda d: np.ones_like(d) / np.sqrt(3), lambda d: d / np.sqrt(8), lambda d: (d * d - 8 / 3) / np.sqrt(32 / 3)]
mono = {abc: p[abc[0]](D[:, 0]) * p[abc[1]](D[:, 1]) * p[abc[2]](D[:, 2]) for abc in itertools.product(range(3), repeat=3)}


def span(vs):
    q, _ = np.linalg.qr(np.array(vs).T); return q[:, :len(vs)]


def perm(abc, k):
    return [tuple(x) for x in set(itertools.permutations(abc))]


kinds = {}
kinds["one number: nothing"] = span([mono[(0, 0, 0)]])
kinds["a direction: one axis by direction"] = span([mono[(1, 0, 0)], mono[(0, 1, 0)], mono[(0, 0, 1)]])
m200 = [mono[(2, 0, 0)], mono[(0, 2, 0)], mono[(0, 0, 2)]]
kinds["one number: moved-or-stayed on one axis"] = span([sum(m200)])
kinds["diagonal parts: which axis moved"] = span([m200[0] - m200[1], m200[0] + m200[1] - 2 * m200[2]])
kinds["two directions: xy, yz, zx"] = span([mono[(1, 1, 0)], mono[(1, 0, 1)], mono[(0, 1, 1)]])
# direction on axis j, moved-or-stayed on another axis i
v = {j: [mono[tuple(1 if a == j else (2 if a == i else 0) for a in range(3))] for i in range(3) if i != j] for j in range(3)}
kinds["a direction: with one other axis moved-or-stayed"] = span([v[j][0] + v[j][1] for j in range(3)])
kinds["three more: direction with the difference of the other two"] = span([v[j][0] - v[j][1] for j in range(3)])
m220 = [mono[(0, 2, 2)], mono[(2, 0, 2)], mono[(2, 2, 0)]]
kinds["one number: moved-or-stayed on two axes"] = span([sum(m220)])
kinds["diagonal parts: which pair of axes moved"] = span([m220[0] - m220[1], m220[0] + m220[1] - 2 * m220[2]])
kinds["all three directions"] = span([mono[(1, 1, 1)]])
kinds["a direction: with both other axes moved-or-stayed"] = span([mono[(1, 2, 2)], mono[(2, 1, 2)], mono[(2, 2, 1)]])
kinds["two directions: with the third axis moved-or-stayed"] = span([mono[(1, 1, 2)], mono[(1, 2, 1)], mono[(2, 1, 1)]])
kinds["one number: moved-or-stayed on three axes"] = span([mono[(2, 2, 2)]])
names = list(kinds); B = np.concatenate([kinds[k] for k in names], axis=1)
assert B.shape == (27, 27) and np.allclose(B.T @ B, np.eye(27), atol=1e-12)
sizes = [kinds[k].shape[1] for k in names]; off = np.cumsum([0] + sizes)
sort_of = [k.split(":")[0] for k in names]
# going back the way it came: d -> -d
R = np.zeros((27, 27))
for i, d in enumerate(D):
    R[i, int(np.argmin(np.abs(D + d).sum(axis=1)))] = 1
Rk = B.T @ R @ B                                                             # +1 or -1 on each kind
par = [round(float(Rk[off[i], off[i]])) for i in range(13)]
dirs = {"axis": (1, 0, 0), "face": (1, 1, 0), "body": (1, 1, 1), "odd": (0.36, 0.48, 0.8)}; h = 0.01
Tq = {n: B.T @ np.diag(np.exp(1j * D @ (h * np.array(d, float) / np.linalg.norm(d)))) @ B for n, d in dirs.items()}

tally = Counter(); alike = defaultdict(list)
for signs in itertools.product((1, -1), repeat=12):
    lam = (1,) + signs                                                       # overall sign fixed by the first kind
    M = np.diag(np.concatenate([np.full(s, l * pr) for s, l, pr in zip(sizes, lam, par)]))     # turn, then reverse
    sp = {}
    for n in dirs:
        w, vec = np.linalg.eig(Tq[n] @ M); ph = np.angle(w)
        sp[n] = (np.minimum(np.abs(ph), np.pi - np.abs(ph)) / h / 2, vec)     # sites per original step
    cnt = int((sp["odd"][0] > 1e-3).sum())
    same = all(np.allclose(np.sort(sp["axis"][0]), np.sort(sp[n][0]), atol=3e-3) for n in dirs)
    tally[(cnt, same)] += 1
    if same and cnt > 0:
        s, vec = sp["odd"]; content = Counter()
        for i in np.nonzero(s > 1e-3)[0]:
            wts = np.abs(vec[:, i]) ** 2
            for k in range(13):
                content[sort_of[k]] += float(wts[off[k]:off[k + 1]].sum())
        alike[cnt].append(dict(rule=lam, speeds=sorted(np.round(s[s > 1e-3], 3).tolist()), content={k: round(v, 2) for k, v in content.items() if v > 0.01}))

print("kinds and how going back acts on them:")
for k, s, pr in zip(names, sizes, par):
    print(f"   {k} ({s}): {'even' if pr > 0 else 'odd'}")
print("\nrules by (modes that travel, alike in all directions):")
for (cnt, same), n in sorted(tally.items()):
    print(f"   {cnt:2d} travel, {'alike' if same else 'not alike'}: {n} rules")
print("\nrules that are alike in all directions, by the number that travel, with what the travelling modes are made of:")
OUT = dict(tally={f"{c}_{s}": n for (c, s), n in tally.items()}, alike={})
for cnt in sorted(alike):
    groups = Counter((tuple(a["speeds"]), tuple(sorted(a["content"].items()))) for a in alike[cnt])
    OUT["alike"][cnt] = [dict(speeds=list(sp), content=dict(ct), rules=n) for (sp, ct), n in groups.items()]
    for (sp, ct), n in sorted(groups.items(), key=lambda x: -x[1])[:6]:
        print(f"   {cnt:2d} travel: speeds {list(sp)}; made of {dict(ct)}; {n} rules")
json.dump(OUT, open(os.path.join(HERE, "res_two.json"), "w"), indent=1)
