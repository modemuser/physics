"""Run 2412: where E16's forward and backward stretch directions sit on the eight null links, by reflection order."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src" / "python"))
import numpy as np
from physics import spacetime as st

n = 16
C = np.array(st.cartan(n), float)
L = np.array(st.null_links(n), float)
LG = L @ C @ L.T


def refl(i: int) -> np.ndarray:
    M = np.eye(n)
    M[i - 1, :] -= C[i - 1, :]
    return M


def on_links(order: list[int]) -> tuple[float, np.ndarray, np.ndarray]:
    c = np.eye(n)
    for i in order:
        c = refl(i) @ c
    ev, V = np.linalg.eig(c)
    out = []
    for k in (np.argmax(abs(ev)), np.argmin(abs(ev))):
        a = np.linalg.solve(LG, L @ C @ V[:, k].real)
        out.append(a / a[np.argmax(abs(a))])
    return float(max(abs(ev))), out[0], out[1]


tick = [4, 2, 3, 5, 1, 6, 7, 8, 9]
up = list(range(10, n + 1))
for label, order in [("tick, s10..s16", tick + up), ("tick, s16..s10", tick + up[::-1]),
                     ("s10..s16, tick", up + tick), ("s16..s10, tick", up[::-1] + tick)]:
    lam, vp, vm = on_links(order)
    share = np.abs(vp[:4]).sum() / np.abs(vp).sum()
    print(f"{label:16} lambda {lam:.6f}  v+ on links {np.round(vp, 3)}  share on our four {share:.3f}")
