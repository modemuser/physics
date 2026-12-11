import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
Cm8 = sp.Matrix(C8)
e = lambda i: sp.Matrix([1 if k==i-1 else 0 for k in range(8)])
TH = sp.Matrix(list(e8.THETA))
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
bar = [sum((sp.Matrix(list(r)) for r in MATTER if ci(r)==c), sp.zeros(8,1))/16 for c in range(4)]
alpha = {z: e(z) for z in range(1,9)}; alpha[9] = -TH
def part(vals):
    d = {}
    for i,v in enumerate(vals): d.setdefault(v, []).append(i+1)
    return sorted(d.values())
obs = {9:[[1,2],[3,4]], 13:[[1,2,3],[4]], 18:[[1,2],[3],[4]], 25:[[1,2,3],[4]], 38:[[1,2],[3],[4]]}
ZERO = {9:5, 13:6, 18:7, 25:8, 38:9}
tab = {}
for z in range(5,10):
    # coefficient on node z: z<=8 mean over copy and spread (constant?) ; z=9: <r,theta> (= coefficient of node 8)
    if z <= 8:
        cz = [[r[z-1] for r in MATTER if ci(r)==c] for c in range(4)]
    else:
        cz = [[sum(r[i]*(Cm8*TH)[i] for i in range(8)) for r in MATTER if ci(r)==c] for c in range(4)]
    const = all(len(set(x))==1 for x in cz)
    mean = [sp.Rational(sum(x), 16) for x in cz]
    # pairing with simple root alpha_z (for z=9: alpha_9's E8 part -theta)
    pz = [[(sp.Matrix(list(r)).T*Cm8*alpha[z])[0,0] for r in MATTER if ci(r)==c] for c in range(4)]
    pconst = all(len(set(x))==1 for x in pz)
    pmean = [sp.Rational(sum(x), 16) for x in pz]
    tab[z] = {"coef_const_on_copy": const, "coef_mean": [str(x) for x in mean], "pair_const_on_copy": pconst, "pair_mean": [str(x) for x in pmean],
              "part_by_coef": part(mean), "part_by_pair": part(pmean), "part_by_abs_pair": part([abs(x) for x in pmean]), "part_by_sq_pair": part([x*x for x in pmean])}
    print(z, tab[z])
print()
for N,z in ZERO.items():
    t = tab[z]
    print(N, "zero node", z, "observed", obs[N], "coef", t["part_by_coef"], "match", t["part_by_coef"]==obs[N], "| pair", t["part_by_pair"], "|pair|", t["part_by_abs_pair"], "match", t["part_by_abs_pair"]==obs[N])
json.dump({"readings": tab, "observed": obs}, open("<local-path>","w"), indent=1, default=str)
