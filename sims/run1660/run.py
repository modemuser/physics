# run 1660 index: the scripts, in the order they were run (each writes its own json/out). Reproduce with:  .venv/bin/python <script>
# lib60.py (1D position-space tick, packets), latscat.py (exact 16-comp stationary scattering at a step), t1 (tick check), t3/t4/t5 (step R,T), t6/t7 (slab, Fabry-Perot),
# t8 (L and R in the slab), t9 (cavity levels vs Dirac), t10 (trapping omega<m0), t11 (bump in a massless sea), t12/t13 (domain wall, zero modes), t14 (bump spectrum),
# t15/t16/t17/yprime (existence of the pair meeting Y), t18 (unitary A in 1D), pair.py (two-chi packets through D x D, jobs in pairjobs.txt), t19/t20 (body bilinear).
import subprocess, sys
for s in ['t1.py','t3.py','t4.py','t5.py','t6.py','t7.py','t8.py','t9.py','t10.py','t11.py','t13.py','t14.py','t15.py','t17.py','t18.py','t19.py']:
    print('==',s); subprocess.run([sys.executable,'<local-path>'+s],cwd='<local-path>')
