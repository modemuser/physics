import time, numpy as np
from lib83 import *
print("SR_U", SR_U); print("SR_D", SR_D); print("SR_E", SR_E, "Q_e", (ME+MMU+MTAU)/(np.sqrt(ME)+np.sqrt(MMU)+np.sqrt(MTAU))**2)
for c in (0.0301-0.2848j, 0.0301+0.2848j, -0.0115-0.2526j, 0.25j, 0):
    t=time.time(); best,_ = eval_shapes(1+c*F_U, 1+c*F_D, want=2)
    for b in best: print(c, round(b['chi2'],3), round(b['chi2_exactmass'],3), b['bu'], b['bd'], np.round(b['res'],2))
    print(' time', time.time()-t)
