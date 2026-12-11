"""Run 1158: the hop as a pair event (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 32; c = n // 2; OUT = {}
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3)))
shell = (np.abs(G - c).max(axis=0) >= c - 2); inner = inset & ~shell; k = np.zeros((n,) * 3); k[c, c, c] = 0.5
tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
for t in range(6000):
    a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a; tau[shell] = 0.5; eta[shell] = 0.5
t0, e0 = tau.copy(), eta.copy(); inv0 = (e0 - t0) * (e0 + t0); N0 = t0 / e0
def hop(f, B):
    """handshake: what leaves and what arrives"""
    return f - f / B * avg(1 / B) + avg(f / B) / B
# H1, H2
h = 0.005; ch, sh = math.cosh(h), math.sinh(h); near = inner & (rr > 2.5) & (rr < 5); far = inner & (rr >= 9) & (rr <= 12)
for kind in ("marks the ticks that were there", "marks every tick that arrives"):
    tau, eta = t0.copy(), e0.copy(); phi = 0.0; wi = 0.0; wc = 0.0
    for t in range(400):
        B = tau + eta; at = avg(tau / B) / B; ae = avg(eta / B) / B                    # what arrives
        heat = k / 2 * ((at + ae) / B ** 2 - (ae - at)) if kind.startswith("marks the") else k * at
        tn = hop(tau, B) - heat; en = hop(eta, B) + heat; tau, eta = ch * tn + sh * en, sh * tn + ch * en; phi += h
        tau[shell] = math.exp(phi) / 2; eta[shell] = math.exp(phi) / 2
        inv = (eta - tau) * (eta + tau); wi = max(wi, float(np.abs(inv - inv0)[inner].max() / np.abs(inv0)[inner].max())); v = math.tanh(phi); wc = max(wc, float(np.abs(tau / eta - (N0 + v) / (1 + v * N0))[inner].max()))
    print("H1/H2. handshake hop, matter that %s: budget grew %.3f times; eta^2 - tau^2 departs by at most %.1e of its largest; at the end over the start: near %.4f, at 9 to 12 cells %.4f; clock off the formula by %.1e" % (kind, float((tau + eta)[inner].mean()), wi, float((inv[near] / inv0[near]).mean()), float((inv[far] / inv0[far]).mean()), wc))
    OUT[kind] = [wi, wc]
# H3 bumpy budget, closed box
m = 20; Gm = np.indices((m,) * 3); ins = ((Gm[0] + Gm[1]) % 2 == 0) & ((Gm[1] + Gm[2]) % 2 == 0); q = 2 * np.pi / m; cq = math.cos(q) ** 3
def avgm(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
for B0 in (1.0, 3.0):
    wave = np.cos(q * Gm[0]) * np.cos(q * Gm[1]) * np.cos(q * Gm[2]); tau = B0 / 2 * (1 + 0.01 * wave); eta = B0 / 2 * (1 + 0.01 * wave); amp = []
    for t in range(41):
        B = tau + eta; amp.append(float(((B - B0) * wave).sum() / (wave ** 2).sum()))
        tau, eta = tau - tau / B * avgm(1 / B) + avgm(tau / B) / B, eta - eta / B * avgm(1 / B) + avgm(eta / B) / B
    fac = (amp[40] / amp[0]) ** (1 / 40); want = 1 - (1 - cq) / B0 ** 2
    print("H3. bumpy budget on B0 = %g: factor a step %.6f; 1 - (1 - c_q)/B0^2 = %.6f; decay rates' ratio %.4f" % (B0, fac, want, (1 - fac) / (1 - want))); OUT["H3_%g" % B0] = (1 - fac) / (1 - want)
# H4 node by node, statics
rng = np.random.default_rng(2); Ct = t0 * (2 * e0) ** 2 * (1 + 0.05 * rng.standard_normal(t0.shape)); Ce = e0 * (2 * e0) ** 2 * (1 + 0.05 * rng.standard_normal(t0.shape))
def counts(Ct, Ce): p = (2 * Ce) ** (-2.0 / 3.0); return p * Ct, p * Ce
field = float(np.abs(e0 - t0)[inner].max()); dep = []
for t in range(4001):
    vt, ve = counts(Ct, Ce)
    if t % 1000 == 0: dep.append(max(float(np.abs(vt - t0)[inner].max()), float(np.abs(ve - e0)[inner].max())) / field)
    a = avg(vt); Ct = Ct - vt + (1 - k) * a; Ce = Ce - ve + avg(ve) + k * a
    Ct[shell] = 0.5; Ce[shell] = 0.5
vt, ve = counts(Ct, Ce); nb = inner & (rr > 1.5) & (rr < 1.9)
print("H4. node by node: departure of the counts from paper one's steady state, over the field, at steps 0, 1000, ..., 4000: %s" % ["%.1e" % d for d in dep])
print("    next to the matter: what sits over the count %.4f; (2 eta)^2 there %.4f" % (float((Ce[nb] / ve[nb]).mean()), float(((2 * e0[nb]) ** 2).mean()))); OUT["H4"] = dep
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
