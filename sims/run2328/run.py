"""Run 2328: the Born rule from E8's own frames."""
import numpy as np
from physics.quantum import born as B

print("tick keeps sum |x|^p for p in 1, 1.5, 2, 3, 4:", [B.tick_keeps(p) for p in (1.0, 1.5, 2.0, 3.0, 4.0)])
print("root lines:", len(B.root_lines()), " frames:", len(B.frames()), " rank:", np.linalg.matrix_rank(B.frame_matrix()))
print("frame readings: dimension", B.frame_readings_dimension(), " all quadratic:", B.frame_readings_are_quadratic())
psi, lines = B.root_lines()[0], B.root_lines()
for shell in (1, 2, 3):
    if shell > 1:
        lines = np.vstack([lines, B.shell_lines(shell)])
    print(f"certainty gap with shells 1..{shell} ({len(lines)} lines):", round(B.certainty_gap(psi, lines), 6))
