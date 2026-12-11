"""Run 1038: the two angles as masses (see lab_notes.md)."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS, float); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1


def rule_E(p, D, beta):
    """the travelling phase (branch near +m) of the rule's step on the eight links"""
    v = np.exp(-1j * beta * chi / 2) / np.sqrt(8); Pv = np.outer(v, v.conj())
    W = np.diag(np.exp(1j * E8 @ p)) @ R @ (Pv - np.exp(1j * D) * (np.eye(8) - Pv)); ph = np.angle(np.linalg.eigvals(W) * np.exp(-1j * D / 2))
    target = np.arccos(np.clip(np.cos(D / 2) * (np.cos(beta) * np.cos(p).prod() + np.sin(beta) * np.sin(p).prod()), -1, 1))
    j = np.argmin(np.abs(ph - target)); return ph[j], abs(ph[j] - target)


def law(p, m, h):
    p = np.atleast_2d(p); return np.arccos(np.clip(np.cos(m) * np.cos(p).prod(axis=1) + h * np.sin(p).prod(axis=1), -1, 1))


def angles(m, kind):
    return {"bounce": (2 * m, 0.0), "twist": (0.0, m)}[kind]


# R1, R2
print("R1, R2: phase at rest and inertia (1 / second difference of E at rest), against m and tan m")
dirs = {"axis": np.array([1, 0, 0.]), "face": np.array([1, 1, 0.]) / np.sqrt(2), "body": np.array([1, 1, 1.]) / np.sqrt(3)}
w1 = w2 = wl = 0.0
for m in (0.1, 0.5, 1.0):
    for kind in ("bounce", "twist"):
        D, b = angles(m, kind); E0, miss = rule_E(np.zeros(3), D, b); wl = max(wl, miss); w1 = max(w1, abs(E0 - m)); row = []
        for name, d in dirs.items():
            eps = 1e-3; Ep, a1 = rule_E(eps * d, D, b); Em, a2 = rule_E(-eps * d, D, b); wl = max(wl, a1, a2)
            inert = eps ** 2 / (Ep + Em - 2 * E0); row.append(inert); w2 = max(w2, abs(inert / np.tan(m) - 1))
        print("   m = %.1f %-6s: at rest %.12f; inertia along axis, face, body: %.5f %.5f %.5f; tan m = %.5f" % (m, kind, E0, *row, np.tan(m)))
    for name, d in dirs.items():                                    # the body, from its law
        eps = 1e-3; inert = eps ** 2 / (law(eps * d, m, np.cos(m))[0] + law(-eps * d, m, np.cos(m))[0] - 2 * m); w2 = max(w2, abs(inert / np.tan(m) - 1))
OUT["R1"] = float(w1); OUT["R2"] = float(w2); OUT["law_miss"] = float(wl)
print("   largest |E(rest) - m| %.1e; largest |inertia / tan m - 1| %.1e (body included, from its law); rule's phase against the law %.1e" % (w1, w2, wl))

# R3: packets
g = np.linspace(-1.2, 1.2, 49); K = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3); width = 6.0


def packet_speed(p0, m, h):
    q = K + p0; w = np.exp(-((K ** 2).sum(axis=1)) * width ** 2 * 2); w /= w.sum()      # |psi(k)|^2 for a packet `width` sites wide
    eps = 1e-5; v = np.array([(law(q + eps * np.eye(3)[i], m, h) - law(q - eps * np.eye(3)[i], m, h)) / (2 * eps) for i in range(3)])
    return v @ w


print("R3: packets %g sites wide, mean momentum 0.5 along (1,1,1) and along -(1,1,1): speed per axis (mean of the three)" % width)
rows = {}
for m in (0.5, 1.0):
    for name, h in (("bounce", 0.0), ("twist", np.sin(m)), ("body", np.cos(m)), ("mirror", -np.cos(m))):
        p0 = 0.5 * np.ones(3) / np.sqrt(3); vp = packet_speed(p0, m, h).mean(); vm = packet_speed(-p0, m, h).mean()
        est = -h * (0.25 / 3) / np.sin(m)
        rows[f"{name} m={m}"] = (float(vp), float(vm), float((vp + vm) / 2), float(est))
        print("   m = %.1f %-6s h = %+.4f: %+.5f and %+.5f; half the sum (the shift) %+.5f; -h p^2/(3 sin m) = %+.5f" % (m, name, h, vp, vm, (vp + vm) / 2, est))
OUT["R3"] = rows
# R4
p0 = 0.5 * np.ones(3) / np.sqrt(3); vp = packet_speed(p0, np.pi / 2, 1.0); vm = packet_speed(-p0, np.pi / 2, 1.0)
E0, _ = rule_E(np.zeros(3), 0.0, np.pi / 2); Ed, _ = rule_E(p0, 0.0, np.pi / 2)
print("R4: beta = pi/2, D = 0: phase at rest %.6f; at the momentum %.6f; packet speed per axis %+.5f and %+.5f (for D = pi: %.1e)" %
      (E0, Ed, vp.mean(), vm.mean(), abs(packet_speed(p0, np.pi / 2, 0.0)).max()))
OUT["R4"] = (float(vp.mean()), float(vm.mean()))
# R5
print("R5: the adopted step (sin E = cos(theta) sin E0, cos E0 = cos(mu)(ccc + sss)) against the two angles with D/2 = theta, beta = pi/2 - mu, E -> pi/2 - E")
worst_rest = 0.0; rng = np.random.default_rng(5); diffs = []
for th, mu in ((0.2, 0.3), (0.1, 1.0), (0.5, 0.7)):
    ad = lambda p: np.arcsin(np.cos(th) * np.sin(np.arccos(np.clip(np.cos(mu) * (np.cos(p).prod() + np.sin(p).prod()), -1, 1))))
    two = lambda p: np.pi / 2 - np.arccos(np.cos(th) * (np.sin(mu) * np.cos(p).prod() + np.cos(mu) * np.sin(p).prod()))
    worst_rest = max(worst_rest, abs(ad(np.zeros(3)) - two(np.zeros(3))))
    for name, d in dirs.items():
        p = 0.5 * d; diffs.append((th, mu, name, float(ad(p)), float(two(p)))); print("   theta %.1f mu %.1f, |p| = 0.5 along %-4s: adopted %.5f, two angles %.5f" % (th, mu, name, ad(p), two(p)))
print("   at rest: largest difference %.1e" % worst_rest); OUT["R5_rest"] = float(worst_rest); OUT["R5"] = diffs
json.dump(OUT, open(os.path.join(HERE, "res_masses.json"), "w"), indent=1)
