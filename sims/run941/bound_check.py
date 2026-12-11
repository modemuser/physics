"""Run 941 numeric illustration (not part of the proof): d·ΔM vs M_a·M_b and the Lean bound
binding_bound: |d·ΔM − MaMb| ≤ MaMb·(δ/c + (c+δ)(wa+wb)/(4d)), δ = |G(a−b)·d − c|."""
import sys; sys.path.insert(0, "run933")
import numpy as np
from green_check import G
c = 2/np.pi; G0 = G((0,0,0))
Qw = lambda k: 2*k/(1 + k*(G0-1))
for ka, kb in [(0.5, 0.5), (0.9, 0.2)]:
    wa, wb = Qw(ka), Qw(kb); P = c*wa*c*wb
    for sep in [(2,0,0), (4,0,0), (10,0,0), (20,0,0), (40,0,0), (10,10,10), (30,30,30)]:
        g = G(sep); d = np.sqrt(sum(t*t for t in sep))
        det = (1+ka*(G0-1))*(1+kb*(G0-1)) - ka*kb*g*g
        qa = 2*ka*(1-kb+kb*(G0-g))/det; qb = 2*kb*(1-ka+ka*(G0-g))/det
        dM = c*((wa-qa)+(wb-qb)); delta = abs(g*d - c)
        bound = P*(delta/c + (c+delta)*(wa+wb)/(4*d))
        print("k=(%.1f,%.1f) sep=%-12s d=%6.2f  d·ΔM=%.5f  MaMb=%.5f  |err|=%.5f  bound=%.5f  (δ=%.5f)"
              % (ka, kb, sep, d, d*dM, P, abs(d*dM-P), bound, delta))
