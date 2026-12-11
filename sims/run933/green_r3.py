"""Run 933 side check 2: is G(x) - c/|x| = O(|x|^-3) on BCC (cubic coords, c = 2/pi)?
Prints (G - c/r) * r^3 along several directions; bounded values support F' (Lawler-Limic Thm 4.3.1)."""
import numpy as np
from green_check import G
c = 2/np.pi
for d in [(1,0,0),(1,1,1),(2,1,0),(1,1,0)]:
    row = []
    for s in [4, 8, 16, 32]:
        x = tuple(2*s*t for t in d)            # even coordinates: on the BCC copy of 0
        r = np.sqrt(sum(t*t for t in x)); row.append("r=%6.1f %+.4f" % (r, (G(x) - c/r) * r**3))
    print(d, " | ".join(row))
