"""Run 1042: the body of paper II as one octonion (see lab_notes.md)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}


def qm(a, b):
    w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
    return np.array([w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2, w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2, w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2, w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2])


qc = lambda a: a * np.array([1, -1, -1, -1])


def om(x, y):
    """(a, b)(c, d) = (a c - d conj(b), conj(a) d + c b)"""
    a, b, c, d = x[:4], x[4:], y[:4], y[4:]
    return np.concatenate([qm(a, c) - qm(d, qc(b)), qm(qc(a), d) + qm(c, b)])


Lm = lambda o: np.array([om(o, np.eye(8)[i]) for i in range(8)]).T
Rm = lambda o: np.array([om(np.eye(8)[i], o) for i in range(8)]).T
one = np.eye(8)[0]; ell = np.eye(8)[4]; il = np.eye(8)[5]
rng = np.random.default_rng(42)
# O1
w1 = w2 = 0.0; assoc = 0.0
for _ in range(200):
    x, y, z = rng.standard_normal((3, 8))
    w1 = max(w1, abs(np.linalg.norm(om(x, y)) - np.linalg.norm(x) * np.linalg.norm(y))); w2 = max(w2, np.abs(om(x, om(x, y)) - om(om(x, x), y)).max(), np.abs(om(om(y, x), x) - om(y, om(x, x))).max())
    assoc = max(assoc, np.abs(om(om(x, y), z) - om(x, om(y, z))).max())
OUT["O1"] = dict(norm=float(w1), alternative=float(w2), associator=float(assoc))
print("O1: |xy| = |x||y|: %.1e; x(xy) = (xx)y and (yx)x = y(xx): %.1e; (xy)z - x(yz), largest: %.2f" % (w1, w2, assoc))
# the body's maps as 8 x 8 matrices on (P, M)
Lq = lambda q: np.array([qm(q, np.eye(4)[i]) for i in range(4)]).T
Rq = lambda q: np.array([qm(np.eye(4)[i], q) for i in range(4)]).T
Z4 = np.zeros((4, 4)); I4 = np.eye(4); Iq = np.array([0, 1., 0, 0])
mvE = lambda w: np.block([[Lq(w), Z4], [Z4, Lq(qc(w))]])
rotE = np.block([[Z4, -I4], [I4, Z4]]); GE = np.block([[Z4, Rq(Iq)], [Rq(Iq), Z4]])
flE = lambda a: np.cos(a) * np.eye(8) + np.sin(a) * rotE; dwE = lambda t: np.cos(t) * np.eye(8) + np.sin(t) * GE
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
w2_ = w3 = 0.0; d4 = []; d4two = []; law1 = 0.0; spec = []
for _ in range(200):
    p = rng.uniform(-np.pi, np.pi, 3); mu = rng.uniform(0.05, 1.5); th = rng.uniform(0.05, 1.5); w = weyl(p)
    w2_ = max(w2_, np.abs(mvE(w) - Lm(emb(w))).max(), np.abs(flE(mu) - Lm(np.cos(mu) * one + np.sin(mu) * ell)).max(), np.abs(dwE(th) - Lm(np.cos(th) * one + np.sin(th) * il)).max())
    Q = lambda t: np.cos(t) * np.cos(mu) * one + np.cos(t) * np.sin(mu) * ell + np.sin(t) * il
    w3 = max(w3, np.abs(flE(mu / 2) @ dwE(th) @ flE(mu / 2) - Lm(Q(th))).max())
    S = flE(mu / 2) @ dwE(th) @ flE(mu / 2) @ mvE(w); d4.append(np.abs(S - Lm(om(Q(th), emb(w)))).max())
    S0 = flE(mu) @ mvE(w); ph = np.abs(np.angle(np.linalg.eigvals(S0))); r = w[0]; law1 = max(law1, np.abs(ph - np.arccos(np.cos(mu) * r)).max())
    T = flE(mu / 2) @ dwE(-th) @ flE(mu / 2) @ mvE(w) @ S; d4two.append(np.abs(T - Lm(T @ one)).max())
    spec.append(np.abs(np.abs(np.angle(np.linalg.eigvals(S))) - np.arccos(np.clip((om(Q(th), emb(w)))[0], -1, 1))).max())
OUT["O2"] = float(w2_); OUT["O3"] = float(w3); OUT["O4"] = dict(step_vs_one=float(np.max(d4)), median=float(np.median(d4)), two_vs_one=float(np.max(d4two)), law_plain=float(law1), spec_one_step=float(np.max(spec)))
print("O2: move, mass flip, dwell flip against the left multiplications by (w, 0), cos + sin l, cos + sin (0, i): %.1e" % w2_)
print("O3: half mass, dwell, half mass against one multiplication by Q: %.1e" % w3)
print("O4: the step against the one multiplication by Q w: largest difference %.2f (median %.2f)" % (np.max(d4), np.median(d4)))
print("    without dwell: the step's phases against arccos(cos(mu) Re w): %.1e" % law1)
print("    with dwell, one step: its phases against arccos(Re(Q w)): %.1e" % np.max(spec))
print("    the two steps (+theta, -theta) against one multiplication by what they make of 1: %.2f" % np.max(d4two))
# what kind of map is the step? left times right?
p = np.array([0.3, -0.5, 0.7]); mu, th = 0.4, 0.3; w = weyl(p); Qp = np.cos(th) * np.cos(mu) * one + np.cos(th) * np.sin(mu) * ell + np.sin(th) * il
S = Lm(Qp) @ Lm(emb(w)); ev = np.linalg.eigvals(S); print("    one step, example: phases", np.round(np.sort(np.angle(ev)), 4), " arccos(Re(Qw)) = %.4f" % np.arccos(om(Qp, emb(w))[0]))
S0 = Lm(np.cos(mu) * one + np.sin(mu) * ell) @ Lm(emb(w)); o = om(np.cos(mu) * one + np.sin(mu) * ell, emb(w))
print("    without dwell, example: step - multiplication by (flip)(w): %.2e;  as a turn: step = L_o? R_o? %.2e %.2e" % (np.abs(S0 - Lm(o)).max(), np.abs(S0 - Lm(S0 @ one)).max(), np.abs(S0 - Rm(S0 @ one)).max()))
json.dump(OUT, open(os.path.join(HERE, "res_octo.json"), "w"), indent=1)
