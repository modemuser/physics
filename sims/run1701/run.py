"""run 1701: the E18_Phi12 island. Run order (all in <local-path>):
   for s in pa pb pc pd pe pf pg ph; do .venv/bin/python sims/run1701/$s.py; done; .venv/bin/python sims/run1701/run.py
lib.py = conventions of runs 1511/1517 (nodes 1..8 = tower/e8.py, node 9 closing on node 8, node 10 on 9, chain; T = G F, F = mirrors of nodes 2,3,5,7,9,11,.., G the others).
This file merges the partial result files into results.json."""
import json
d = '<local-path>'
out = {}
for k in 'abcdegh':
    out[k] = json.load(open(d+k+'_results.json'))
f = json.load(open(d+'f_results.json'))
out['f_256_cuts_summary'] = {'n': len(f), 'all_dim4_zero_node_7_det676': all(r['dim'] == 4 and r['zero_nodes'] == [7] and r['det'] == '676' for r in f)}
from collections import Counter
out['f_256_cuts_summary']['family_means_patterns'] = {str(k): v for k, v in Counter((r['means']['1'], r['means']['2'], r['means']['3'], r['means']['4']) for r in f).items()}
json.dump(out, open(d+'results.json', 'w'), indent=1, default=str)
print('written', d+'results.json')
