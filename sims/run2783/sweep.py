"""Run 2783: the net's count of three lights at rest against K (the pair's move K (1, 1, 1, 1)), the two-light shell,
the Dalitz bands and the rate ratio with one coupling per light. Writes sweep.txt beside it."""
import math
import pathlib
import time

from physics.modem.demodulation import meeting as D
from physics.modem.stack import headings as H

out = pathlib.Path(__file__).with_name("sweep.txt")
lines = ["K  N2  N3  N3/(4 pi^2 K^2)  bands(3)  ratio(1/128)"]
rs = []
for K in range(4, 29):
    t = time.time()
    n3 = H.lights_at_rest(3, K)
    r = n3 / (4 * math.pi ** 2 * K * K)
    rs.append(r)
    b = [round(x, 1) for x in H.dalitz_bands(K, 3)]
    line = f"{K} {H.lights_at_rest(2, K)} {n3} {r:.4f} {b} {D.rate_ratio(1 / 128, K):.1f}  ({time.time() - t:.1f} s)"
    print(line, flush=True)
    lines.append(line)
lines.append(f"mean of N3/(4 pi^2 K^2) over K = 4..28: {sum(rs) / len(rs):.4f}; over K = 10..28: {sum(rs[6:]) / len(rs[6:]):.4f}")
lines.append(f"continuum: 1/(pi alpha) = {128 / math.pi:.2f} (1/alpha = 128)")
out.write_text("\n".join(lines) + "\n")
print(lines[-2])
