# index of run 1658: scripts in order (each writes results*.json here)
# run1.py exactness/gauge/continuity | run2.py uniform E (args: band form [qE]) | an2.py, an2b.py analysis (Berry residual)
# run3.py uniform B (args: band qB T N s) | an3.py analysis | run4a.py neutrality/sector projector | run4b.py Coulomb pattern + first (wrong-current) injection
# run4c.py injection with psi^dag alpha psi | run4d.py injection with the tick's exact current | run5.py static state under link phases
import json,glob
out={f:json.load(open(f)) for f in sorted(glob.glob('<local-path>')) if 'results.json' not in f and 'k0_modes' not in open(f).read(2000)}
json.dump(out,open('<local-path>','w'),default=float)
print(len(out),'result files merged')
