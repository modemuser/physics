"""run 1707 part A: which Coxeter orbit holds the highest root theta? A_n, D_n, E6, E7, E8, bipartite Coxeter element.
Exact integer arithmetic for roots/orbits; floating point only for the Perron-Frobenius vector."""
import sys, json, itertools
sys.path.insert(0, "<local-path>")
import numpy as np
from fractions import Fraction as Fr

def cartan(edges, n):
    C = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for a, b in edges: C[a][b] = C[b][a] = -1
    return C

def diagram(name):
    t, n = name[0], int(name[1:])
    if t == 'A': return n, [(i, i+1) for i in range(n-1)]
    if t == 'D': return n, [(i, i+1) for i in range(n-2)] + [(n-3, n-1)]
    if t == 'E':   # Bourbaki: 1-3-4-5-6-7-8, 2 on 4  (0-based: 0-2,2-3,3-4,...,1-3)
        return n, [(0,2),(2,3),(3,1)] + [(i,i+1) for i in range(3, n-1)]
def reflect(C, i, v):
    n = len(v); c = sum(C[i][k]*v[k] for k in range(n)); w = list(v); w[i] -= c; return tuple(w)
def roots_of(C):
    n = len(C); simple = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    seen = set(simple); todo = list(simple)
    while todo:
        v = todo.pop()
        for i in range(n):
            w = reflect(C, i, v)
            if w not in seen: seen.add(w); todo.append(w)
    return sorted(seen | {tuple(-x for x in v) for v in seen})
def bipartition(n, edges):
    col = {0: 0}; adj = {i: [] for i in range(n)}
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in col: col[w] = 1-col[u]; st.append(w)
    return [i for i in range(n) if col[i] == 0], [i for i in range(n) if col[i] == 1]
def run(name, swap=False):
    n, edges = diagram(name); C = cartan(edges, n); R = roots_of(C)
    F, G = bipartition(n, edges)
    if swap: F, G = G, F
    def c(v):
        for i in F: v = reflect(C, i, v)
        for i in G: v = reflect(C, i, v)
        return v
    seen = {}; orbits = []
    for r in R:
        if r in seen: continue
        o = []; v = r
        while True:
            o.append(v); seen[v] = len(orbits); v = c(v)
            if v == r: break
        orbits.append(o)
    h = len(orbits[0]); assert all(len(o) == h for o in orbits)
    simple = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    one_simple = all(sum(1 for s in simple if seen[s] == k) == 1 for k in range(len(orbits)))
    theta = max((r for r in R if all(x >= 0 for x in r)), key=sum)
    # simple roots per orbit
    node_of_orb = {seen[s]: j for j, s in enumerate(simple) if True}
    th_node = [j for j, s in enumerate(simple) if seen[s] == seen[theta]]
    # position: k with c^k theta = simple root
    k = 0; v = theta
    while v not in simple and k < h: v = c(v); k += 1
    pos = (k, simple.index(v)) if v in simple else (-1, -1)
    w, V = np.linalg.eigh(np.array(C, dtype=float)); pf = np.abs(V[:, 0]); pf /= pf.max()
    marks = list(theta)
    maxpf = [j for j in range(n) if abs(pf[j]-1) < 1e-9]
    maxmark = [j for j in range(n) if marks[j] == max(marks)]
    return dict(name=name, swap=swap, h=h, norb=len(orbits), nroots=len(R), orbits_distinct_one_simple_each=one_simple,
                theta=theta, theta_orbit_nodes=[j+1 for j in th_node], steps_theta_to_simple=pos[0], reached_node=pos[1]+1,
                argmax_PF=[j+1 for j in maxpf], argmax_mark=[j+1 for j in maxmark], PF=[round(float(x), 5) for x in pf])
if __name__ == "__main__":
    out = []
    names = ["A2","A3","A4","A5","A6","A7","A8","D4","D5","D6","D7","D8","E6","E7","E8"]
    for nm in names:
        for sw in (False, True):
            r = run(nm, sw); out.append(r)
            ok_pf = set(r['theta_orbit_nodes']) <= set(r['argmax_PF'])
            ok_mk = set(r['theta_orbit_nodes']) <= set(r['argmax_mark'])
            print(nm, "swap" if sw else "    ", "h", r['h'], "one simple/orbit:", r['orbits_distinct_one_simple_each'],
                  "theta orbit node(s)", r['theta_orbit_nodes'], "k", r['steps_theta_to_simple'], "| argmax PF", r['argmax_PF'], ok_pf, "| argmax mark", r['argmax_mark'], ok_mk)
    json.dump(out, open("<local-path>", "w"), indent=1)
