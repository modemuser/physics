"""Run 1783 B1: fine maps round the two near hits of the linear class; area where all 8 residuals are within 2 (a 'hit')
and where chi^2 < 9; the shape of the valleys. Output cfine_output.txt, cfine.npz."""
import numpy as np, multiprocessing as mp
from lib83 import *
def one(c):
    b, _ = eval_shapes(1 + c*F_U, 1 + c*F_D, polish=6, want=1); b = b[0]
    return b['chi2'], float(np.max(np.abs(b['res'])))
CEN = [(-0.011, 0.2525), (0.0298, 0.2843)]
if __name__ == '__main__':
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); print(s); out.append(s)
    res = {}
    for k, (a0, b0) in enumerate(CEN):
        h = 0.0005; X = a0 + h*np.arange(-60, 61); Y = b0 + h*np.arange(-60, 61)
        cs = [complex(x, y) for y in Y for x in X]
        with mp.Pool(10) as P: R = P.map(one, cs, chunksize=50)
        C2 = np.array([r[0] for r in R]).reshape(len(Y), len(X)); MX = np.array([r[1] for r in R]).reshape(len(Y), len(X))
        res[f'C2_{k}'] = C2; res[f'MX_{k}'] = MX; res[f'X_{k}'] = X; res[f'Y_{k}'] = Y
        hit = MX < 2; i, j = np.unravel_index(np.argmin(C2), C2.shape)
        say(f"near c = {a0:+.4f}{b0:+.4f}i, window +-0.03 step 0.0005: min chi^2 {C2.min():.3f} at {X[j]:+.4f}{Y[i]:+.4f}i;"
            f" area with all |res| < 2: {hit.sum()*h*h:.3e} (cells {hit.sum()}); chi^2 < 9: {(C2<9).sum()*h*h:.3e}; chi^2 < 4: {(C2<4).sum()*h*h:.3e}")
        if hit.any():
            ys, xs = np.where(hit)
            say(f"   hit region: Re c in [{X[xs.min()]:+.4f}, {X[xs.max()]:+.4f}], Im c in [{Y[ys.min()]:.4f}, {Y[ys.max()]:.4f}];"
                f" |c| in [{np.abs(X[xs]+1j*Y[ys]).min():.4f}, {np.abs(X[xs]+1j*Y[ys]).max():.4f}], arg in [{np.angle(X[xs]+1j*Y[ys]).min():.4f}, {np.angle(X[xs]+1j*Y[ys]).max():.4f}]")
        # profile: chi^2 along Im at the best Re, along Re at the best Im
        say("   along Im c (Re at min):", [f"{Y[ii]:.4f}:{C2[ii, j]:.1f}" for ii in range(0, len(Y), 10)])
        say("   along Re c (Im at min):", [f"{X[jj]:+.4f}:{C2[i, jj]:.1f}" for jj in range(0, len(X), 10)])
    np.savez('cfine.npz', **res)
    open('cfine_output.txt', 'w').write("\n".join(out) + "\n")
