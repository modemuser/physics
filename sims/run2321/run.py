"""Run 2321: the four link stacks over one E8, and the light/body reading of the links."""
from itertools import product
from physics import spacetime as S

for m in S.link_stacks(12):
    print([[int(x) for x in row] for row in m][0])
for a in product(range(2), repeat=4):
    print(a, S.link_reading(a))
