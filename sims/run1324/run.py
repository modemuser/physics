import numpy as np, json
def build(m, w, cap=0.5):
    xc = np.sqrt(2 * cap / (m * w * w)); X = int(1.25 * xc) + 40
    x = np.arange(-X, X + 1).astype(float); N = len(x)
    th = np.minimum(m * (1 + 0.5 * w * w * x * x), m + cap)
    return x, th, N
def stepmat(th):
    N = len(th); c, s = np.cos(th), np.sin(th)
    # state (A,B) -> coin then A shifted +1, B shifted -1 (periodic)
    I = np.arange(N); U = np.zeros((2 * N, 2 * N), complex)
    for j in range(N):
        # new A[j+1] = c[j] A[j] - i s[j] B[j]; new B[j-1] = -i s[j] A[j] + c[j] B[j]
        U[(j + 1) % N, j] = c[j]; U[(j + 1) % N, N + j] = -1j * s[j]
        U[N + (j - 1) % N, j] = -1j * s[j]; U[N + (j - 1) % N, N + j] = c[j]
    return U
res = []; out = {"cases": []}
for m in (0.1, 0.2, 0.3, 0.5):
    for w in (0.01, 0.02, 0.04):
        x, th, N = build(m, w)
        U = stepmat(th); lam, V = np.linalg.eig(U); ph = np.angle(lam)
        # positive-energy branch: phases of U = e^{-i E}; take E = -phase, levels above 0 and near m
        E = np.sort((-ph)[(-ph > 0) & (-ph < m + 0.45)])
        W = w * np.sqrt(m / np.tan(m)); L = E[:12]
        sp = np.diff(L); n = np.arange(12)
        dev = (L - (m + W * (n + 0.5)))
        row = dict(m=m, w=w, N=N, W_pred=W, E0=float(L[0]), ground_over_m=float((L[0] - m)), half_W=W / 2,
                   spacings=[float(v) for v in sp], spacing_over_W=[float(v / W) for v in sp],
                   dev_from_prediction=[float(v) for v in dev])
        # packet
        c, s = np.cos(th), np.sin(th)
        wid = np.sqrt(1 / (np.tan(m) * W)); x0 = -3 * wid * np.sqrt(2) / np.sqrt(2)
        A = np.exp(-(x - x0) ** 2 / (4 * wid ** 2 / 4 * 4)).astype(complex)  # |psi|^2 width wid*sqrt2...
        B = A.copy(); nr = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nr; B /= nr
        T = int(3.2 * 2 * np.pi / W); xs = []
        for t in range(T):
            e = abs(A) ** 2 + abs(B) ** 2; xs.append((e * x).sum())
            A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; A = np.roll(A2, 1); B = np.roll(B2, -1)
        xs = np.array(xs); up = [t + xs[t] / (xs[t] - xs[t + 1]) for t in range(len(xs) - 1) if xs[t] < 0 <= xs[t + 1]]
        per = float(np.mean(np.diff(up))) if len(up) > 1 else None
        row.update(x0=float(x0), packet_period=per, period_pred=2 * np.pi / W, period_times_w=(per * w if per else None),
                   amplitude_kept=float(xs.min()) if len(xs) else None, amp_max=float(xs.max()))
        out["cases"].append(row)
        print(f"m={m} w={w} N={N}: W={W:.5f} E0-m={L[0]-m:.5f} (W/2={W/2:.5f}) spac/W n0..5 " + " ".join(f"{v:.4f}" for v in sp[:5] / W) + f" ... n10 {sp[10]/W:.4f}; period {per} pred {2*np.pi/W:.1f}", flush=True)
json.dump(out, open('results.json', 'w'), indent=1)
