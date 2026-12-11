import sys, json, math
sys.path.insert(0, "<local-path>")
from lib import *
from collections import Counter, defaultdict
from scipy.special import jv
exec(open("<local-path>").read().split("# PF vector of Cartan")[0].replace("print(","(lambda *a, **k: None)("))
pfv = np.array(json.load(open("<local-path>"))["pf"])
R1 = 2*pfv
# ---- (a) orbit walks for xi in plane 1
def cosmu(a_orbit, xi_vec):
    return np.mean([np.cos(xi_vec @ Xe[r]) for r in a_orbit])
node_of_orbit = {node_orbit[a]: a for a in range(8)}   # orbit idx -> node idx (0-based)
u1 = planes[1][0]
print("orbit walks, xi = lam * u (u unit in the m=1 plane): mu_a / mu_8 compared with R_a/R_8 (Toda mass ratio)")
res_walk = {}
for lam in (0.01, 0.1, 0.5, 1.0, 2.0):
    row = []
    for a in range(8):
        o = orbits[node_orbit[a]]
        cm = cosmu(o, lam*u1)
        mu = math.acos(min(1, cm))
        row.append(mu)
    rat = np.array(row)/row[7]
    res_walk[lam] = rat.tolist()
    print(" lam", lam, "ratios mu_a/mu_node8:", np.round(rat,6))
print(" Toda R_a/R_8:", np.round(R1/R1[7],6))
# exact check: cos mu_a = J0(R_a lam) up to J_30 terms
lam = 1.3
for a in range(8):
    o = orbits[node_orbit[a]]
    print("  node", a+1, "cos mu", cosmu(o, lam*u1), "J0(R lam)", jv(0, R1[a]*lam), "diff", cosmu(o, lam*u1)-jv(0, R1[a]*lam))
# other directions: xi in plane m, orbit-walk masses against radii in that plane
for m in (7,11,13):
    um = planes[m][0]
    Rm = np.array([np.linalg.norm(planes[m] @ Xe[simple[a]]) for a in range(8)])
    lam = 0.05
    mus = np.array([math.acos(cosmu(orbits[node_orbit[a]], lam*um)) for a in range(8)])
    print("plane", m, "mu ratios", np.round(mus/mus[7],5), " radii ratios", np.round(Rm/Rm[7],5))
# small-xi expansion: mu_a ~ R_a lam/sqrt2 (1 + R_a^2 lam^2/48 ...): coefficient check
lam = 0.2
for a in (7,3):
    o = orbits[node_orbit[a]]
    mu = math.acos(cosmu(o, lam*u1))
    print(" node", a+1, "mu/(R lam/sqrt2) =", mu/(R1[a]*lam/math.sqrt(2)), " predicted 1 + R^2 lam^2/48 =", 1+(R1[a]*lam)**2/48)
# ---- full-root walk Theta
th = lambda xi: np.mean([np.cos(xi @ Xe[r]) for r in ROOTS])
lam = 0.3
print("Theta(lam u1) =", th(lam*u1), " (1/8) sum J0(R_a lam) =", np.mean([jv(0,R1[a]*lam) for a in range(8)]), " 1 - lam^2/8 =", 1-lam**2/8)
# ---- (c) T^15 = -1, antipodal
print("c^15 = -1:", c**15 == -sp.eye(8), " each orbit closed under negation:", all(tuple(-x for x in o[0]) in set(o) for o in orbits), "  position of -r in orbit of r:", set(orbits[0].index(tuple(-x for x in orbits[0][0])) for _ in [0]))
# ---- (b) matter roots by orbit
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
mass_rank = {}  # orbit -> Toda mass (R/R_min) by node
order = sorted(range(8), key=lambda a: R1[a])   # nodes by increasing mass
rank_of_node = {a: i+1 for i, a in enumerate(order)}
tab = defaultdict(Counter)
for r in MATTER:
    o = orb_of[r]; node = node_of_orbit[o]
    tab[(rank_of_node[node])][("C%d" % (ci(r)+1))] += 1
memtab = defaultdict(Counter)
for r in MATTER:
    node = node_of_orbit[orb_of[r]]
    memtab[rank_of_node[node]][MEMBER(r)] += 1
print("Toda mass ranks (1 = lightest): node ->", {a+1: (rank_of_node[a], round(R1[a]/R1[7],4)) for a in range(8)})
print("matter roots per orbit (rank): copies"); 
for k in range(1,9): print("  rank", k, "node", order[k-1]+1, "mass", round(R1[order[k-1]]/R1[7],4), dict(tab[k]), "members", dict(memtab[k]))
# all 240 per orbit: matter, mirror, rest
others = Counter()
for r in RO:
    node = node_of_orbit[orb_of[r]]
    cls = "matter" if r in set(MATTER) else ("mirror" if tuple(-x for x in r) in set(MATTER) else "force/other")
    others[(rank_of_node[node], cls)] += 1
print("per orbit counts (rank, class):", sorted(others.items()))
# do copies sort by orbit? chi-square-like: distinct orbits per copy
for k in range(4):
    cnt = Counter(rank_of_node[node_of_orbit[orb_of[r]]] for r in MATTER if ci(r)==k)
    print(" copy", k+1, "orbit ranks", dict(sorted(cnt.items())), " mean mass", sum(R1[order[rk-1]]/R1[7]*n for rk,n in cnt.items())/16)
for mem in sm.MEMBERS:
    cnt = Counter(rank_of_node[node_of_orbit[orb_of[r]]] for r in MATTER if MEMBER(r)==mem)
    print(" member", mem, dict(sorted(cnt.items())))
json.dump({"walk_ratios": {str(k): v for k,v in res_walk.items()},
           "table_copy_by_rank": {str(k): dict(v) for k,v in tab.items()}, "table_member_by_rank": {str(k): dict(v) for k,v in memtab.items()},
           "all_counts": {str(k): v for k,v in others.items()}}, open("<local-path>","w"), indent=1)
