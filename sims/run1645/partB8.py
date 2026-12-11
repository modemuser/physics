import os
os.environ["OMP_NUM_THREADS"]="2"
import numpy as np
src=open("<local-path>").read().split("import sys\nanalyse(pi,pi,pi")[0]
exec(src)
for k in [(0,0,0.04),(0.03,0.03,0.03),(0.04,0.02,0.01)]:
    analyse(pi/2,-pi/2,pi,k=k,label="beta=pi/2, Js -> -i, Jd -> -1")
