"""Run 1247. The share a marking wall sends back from a body: R = (1-v)/(1+v)?  See lab_notes.md.
Wall as in run 1246: each tick turn, move, then at place W take off both amounts, add squares to a count.
Variant A: take off both at W after the turn, before the move.  Variant B: take off only (f+b)/sqrt2 at W after the move; the line goes on."""
import json, numpy as np
D, SIG = 400, 40.0
OUT = '<local-path>'

def law(m, k):
    E = np.arccos(np.cos(m) * np.cos(k)); v = np.cos(m) * np.sin(k) / np.sin(E)
    r = -1j * (np.cos(m) - np.exp(1j * (k - E))) / np.sin(m); rp = -1j * (np.cos(m) - np.exp(-1j * (k + E))) / np.sin(m)
    return E, v, abs(r) ** 2, abs(r * rp)
def avg_law(m, k):   # law averaged over the packet's wave numbers (sd of squares 1/(2 SIG))
    ks = k + np.linspace(-5, 5, 201) * (1 / (2 * SIG)); w = np.exp(-(ks - k) ** 2 / (2 * (1 / (2 * SIG)) ** 2))
    R = np.array([(1 - law(m, q)[1]) / (1 + law(m, q)[1]) for q in ks]); return float((w * R).sum() / w.sum())

def packet(m, k, N, X0):
    x = np.arange(N).astype(float); env = np.exp(-(x - X0) ** 2 / (4 * SIG ** 2)) * np.exp(1j * k * x)
    c, s = np.cos(m), np.sin(m); U = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]])
    w, v = np.linalg.eig(U); e = v[:, np.argmin(np.angle(w))]; e = e / np.linalg.norm(e)   # right-going (negative angle)
    f, b = env * e[0], env * e[1]; n = np.sqrt((abs(f) ** 2 + abs(b) ** 2).sum()); return f / n, b / n

def run(m, k, variant):
    E, v, _, _ = law(m, k); T = int((D + 300) / v + 30); X0 = D + 500; W = X0 + D; N = W + 1000
    f, b = packet(m, k, N, X0); c, s = np.cos(m), np.sin(m); count = 0.0
    for t in range(T):
        f2 = c * f - 1j * s * b; b2 = -1j * s * f + c * b
        if variant == 'A': count += abs(f2[W]) ** 2 + abs(b2[W]) ** 2; f2[W] = 0; b2[W] = 0
        f = np.empty_like(f2); b = np.empty_like(b2); f[1:] = f2[:-1]; f[0] = 0; b[:-1] = b2[1:]; b[-1] = 0
        if variant == 'mark': count += abs(f[W]) ** 2 + abs(b[W]) ** 2; f[W] = 0; b[W] = 0
        if variant == 'B':
            g = (f[W] + b[W]) / np.sqrt(2); d = (f[W] - b[W]) / np.sqrt(2); count += abs(g) ** 2
            f[W] = d / np.sqrt(2); b[W] = -d / np.sqrt(2)
    e = abs(f) ** 2 + abs(b) ** 2
    return dict(back=float(e[:W].sum()), passed=float(e[W + 1:].sum()), atW=float(e[W]), count=float(count), total=float(e.sum() + count), T=T)

rows = []; maxdev = 0
for m in (0.02, 0.1, 0.3, 0.8):
    for k in (0.1, 0.5, 0.9, 1.4):
        E, v, beta, prod = law(m, k); R = (1 - v) / (1 + v); Ra = avg_law(m, k)
        r0, rA, rB = run(m, k, 'mark'), run(m, k, 'A'), run(m, k, 'B')
        row = dict(m=m, k=k, v=float(v), predicted=R, predicted_averaged=Ra, abs_r2_minus_R=float(abs(beta - R)), rr_prime=float(prod),
                   measured=r0['back'], measured_A=rA['back'], B_back=rB['back'], B_passed=rB['passed'], B_count=rB['count'], B_total=rB['total'], total_mark=r0['total'], T=r0['T'])
        rows.append(row)
        print(f"m {m:4.2f} k {k:3.1f} v {v:.4f} |r|^2-R {row['abs_r2_minus_R']:.1e} |r r'| {prod:.6f} | R {R:.4f} Ravg {Ra:.4f} measured {r0['back']:.4f} A {rA['back']:.4f} | B back {rB['back']:.4f} passed {rB['passed']:.4f} count {rB['count']:.4f} total {rB['total']:.6f} | total {r0['total']:.6f} T {r0['T']}", flush=True)
json.dump(rows, open(OUT, 'w'), indent=1)
