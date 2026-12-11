"""Run 1042, follow-up: the law of a step as the real part of a product (see lab_notes.md)."""
import os, json
import numpy as np
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "octo1042.py")).read().split("# O1")[0]
exec(src)
rng = np.random.default_rng(43); OUT = {}
unit = lambda v: v / np.linalg.norm(v)
ph = lambda M: np.sort(np.abs(np.angle(np.linalg.eigvals(M))))
Lq = lambda q: np.array([qm(q, np.eye(4)[i]) for i in range(4)]).T
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
# a) two random unit octonions: are the phases of L_a L_b all arccos(Re(ab))?
g = 0.0; s = 0.0; s2 = 0.0; two = 0.0; twob = 0.0
for _ in range(300):
    a, b = unit(rng.standard_normal(8)), unit(rng.standard_normal(8)); g = max(g, np.abs(ph(Lm(a) @ Lm(b)) - np.arccos(om(a, b)[0])).max())
    p = rng.uniform(-np.pi, np.pi, 3); mu = rng.uniform(0.05, 1.5); th = rng.uniform(0.05, 1.5); w = emb(weyl(p))
    Q = lambda t: np.cos(t) * np.cos(mu) * one + np.cos(t) * np.sin(mu) * ell + np.sin(t) * il
    s = max(s, np.abs(ph(Lm(Q(th)) @ Lm(w)) - np.arccos(om(Q(th), w)[0])).max())
    # any unit Q in the span of 1, l, il, jl, kl (no i, j, k part) with a quaternion w
    Qg = unit(np.concatenate([[rng.standard_normal()], np.zeros(3), rng.standard_normal(4)])); s2 = max(s2, np.abs(ph(Lm(Qg) @ Lm(w)) - np.arccos(om(Qg, w)[0])).max())
    T = Lm(Q(-th)) @ Lm(w) @ Lm(Q(th)) @ Lm(w); E0 = np.arccos(np.cos(mu) * w[0]); E = np.arcsin(np.cos(th) * np.sin(E0))
    two = max(two, np.abs(np.cos(ph(T)) - np.cos(2 * E)).max())
    prod = om(Q(-th), om(w, om(Q(th), w))); twob = max(twob, abs(prod[0] - np.cos(2 * E)))
OUT = dict(general=float(g), body=float(s), any_Q=float(s2), two_steps_law=float(two), two_steps_real_part=float(twob))
print("two random unit octonions a, b: phases of 'multiply by b, then by a' against arccos(Re(ab)): largest miss %.1e" % g)
print("the body's step (Q in 1, l, il; w a quaternion): all eight phases = +-arccos(Re(Q w)): %.1e" % s)
print("any unit Q without i, j, k part (1, l, il, jl, kl) with a quaternion w: %.1e" % s2)
print("two steps (+theta, -theta): phases against the proven law (cos 2E, sin E = cos(theta) sin E0): %.1e" % two)
print("   and the real part of the product Q-(w(Q+ w)) against cos 2E: %.1e" % twob)
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_more.json"), "w"), indent=1)
