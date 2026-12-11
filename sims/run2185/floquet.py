"""run2185, check: the exact step with the well, dense, in a small box, against the no-pair Hamiltonian of run.py.
way V: W_tot = exp(+i g K(r)) W ;  way S: W_tot = exp(-i (-g K(r)) X) W  (mass angle m - g K(r) at each site).
Usage: floquet.py <model> <L> <aB> <m> <way>
"""
import sys, os, json, math, time
sys.dont_write_bytecode = True
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as R

def main(model, L, aB, m, way):
    M = R.model_A() if model == "A" else R.model_B()
    g = math.pi / (math.tan(m) * aB)
    bx = R.Box(M, L, g, m, way); nc, Ms = bx.nc, bx.Ms
    q1 = 2 * np.pi * np.fft.fftfreq(L)
    Q = np.stack(np.meshgrid(q1, q1, q1, indexing="ij"), -1).reshape(-1, 3)
    U = M["U"](Q, m).reshape(L, L, L, nc, nc)
    Kern = np.fft.ifftn(U, axes=(0, 1, 2))                       # W(x - x')
    dx = (bx.xs[:, None] - bx.xs[None, :]) % L; dy = (bx.ys[:, None] - bx.ys[None, :]) % L; dz = (bx.zs[:, None] - bx.zs[None, :]) % L
    W = Kern[dx, dy, dz]                                         # (Ms, Ms, nc, nc)
    W = W.transpose(2, 0, 3, 1).reshape(nc * Ms, nc * Ms)        # index (c, site)
    if way == "V":
        ph = np.exp(-1j * bx.V); W = (np.tile(ph, nc))[:, None] * W
    else:
        X = M["X"]; c = np.cos(bx.V); s = np.sin(bx.V)           # exp(-i V X) = cos V - i sin V X  (X^2 = 1)
        W4 = W.reshape(nc, Ms, nc * Ms)
        W = (c[None, :, None] * W4 - 1j * s[None, :, None] * np.einsum("cd,dsk->csk", X, W4)).reshape(nc * Ms, nc * Ms)
    print("unitary", abs(W.conj().T @ W - np.eye(nc * Ms)).max()); sys.stdout.flush()
    lam, vec = np.linalg.eig(W)
    E = -np.angle(lam) - m
    DP = R.parity_matrix(M, m)
    rows = []
    for i in np.argsort(E):
        if not (-0.6 < E[i] < 0.02): continue
        p = vec[:, i].reshape(nc, Ms); p = p / np.linalg.norm(p)
        a = bx.fft(p); wt = float((np.abs(a) ** 2).sum() / L ** 3)   # weight on the positive-energy spin-1/2 bands
        if wt < 0.5: continue
        Jp, Lp = bx.Jops(p)
        rows.append(dict(E=float(E[i]), wt=wt, J2=float(sum(np.vdot(x, x).real for x in Jp)), L2=float(sum(np.vdot(x, x).real for x in Lp)),
                         par=float(np.vdot(p, bx.parity(p, DP)).real)))
    sg = 1 if rows and rows[0]["par"] > 0 else -1
    print(f"== Floquet model {model} way {way} L={L} aB={aB:g} g={g:.4f} m={m:.4f}: states with E - m < 0.02 and band weight > 0.5")
    for r in rows[:40]:
        print(f"  E-m={r['E']:+.6f} weight={r['wt']:.3f} par={sg * r['par']:+.2f} L2={r['L2']:.2f} J2={r['J2']:.2f}")
    json.dump(dict(model=model, L=L, aB=aB, m=m, way=way, rows=rows), open(os.path.join(R.HERE, f"floq_{model}_{way}_L{L}_a{aB:g}.json"), "w"))

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5])
