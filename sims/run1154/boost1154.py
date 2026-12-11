"""Run 1154: hop, matter, boost: two kinds of matter (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 32; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); k = np.zeros((n,) * 3); k[c, c, c] = 0.5
tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(6000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
a = avg(tau); res = max(float(np.abs((1 - k) * a - tau)[inset & ~shell].max()), float(np.abs(avg(eta) + k * a - eta)[inset & ~shell].max()))
print("paper one's steady state in the box: residual %.1e; field count eta - tau at 3 and 10 cells: %.4e %.4e" % (res, float((eta - tau)[inset & (rr > 2.5) & (rr < 3.6)].mean()), float((eta - tau)[inset & (rr > 9.5) & (rr < 10.5)].mean())))
t0, e0 = tau.copy(), eta.copy(); inv0 = (e0 - t0) * (e0 + t0); N0 = t0 / e0; h = 0.005; ch, sh = math.cosh(h), math.sinh(h); inner = inset & ~shell
near = inner & (rr > 2.5) & (rr < 5); far = inner & (rr >= 9) & (rr <= 12); OUT = {}
for kind in ("marks the ticks that were there", "paper one's matter"):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; worst_inv = 0.0; worst_clock = 0.0
    for t in range(400):
        at, ae = avg(tau), avg(eta); B = float((tau + eta)[shell].mean())
        heat = k / 2 * (1.0 / B - (ae - at)) if kind.startswith("marks") else k * at
        tn, en = at - heat, ae + heat; tau, eta = ch * tn + sh * en, sh * tn + ch * en; phi += h
        tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        inv = (eta - tau) * (eta + tau); worst_inv = max(worst_inv, float(np.abs(inv - inv0)[inner].max() / np.abs(inv0)[inner].max()))
        v = math.tanh(phi); worst_clock = max(worst_clock, float(np.abs(tau / eta - (N0 + v) / (1 + v * N0))[inner].max()))
    print("%s: budget grew %.3f times (e^phi = %.3f)" % (kind, float((tau + eta)[inner].mean()), math.exp(phi)))
    print("   (eta - tau)(eta + tau) against the start: largest departure over all cells and steps %.1e of its largest; at the end, over the start: near the matter %.4f, at 9 to 12 cells %.4f" % (worst_inv, float((inv[near] / inv0[near]).mean()), float((inv[far] / inv0[far]).mean())))
    print("   clock against (N0 + v)/(1 + v N0): largest departure %.1e" % worst_clock)
    OUT[kind] = dict(inv=worst_inv, clock=worst_clock, near=float((inv[near] / inv0[near]).mean()), far=float((inv[far] / inv0[far]).mean()))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
