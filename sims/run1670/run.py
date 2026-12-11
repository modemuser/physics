"""Run 1670 driver. The computations live in a.py (crossing graph), b.py (signed matrices, neutral graph, node-6 selection),
c.py (Hermitian-exponent tick: exact law, charges, antiunitary C), d.py (scattering walks; python d.py 0.2 0.6 1.2 for the full 28-regular one),
e.py/f.py (the reduced 8x8 per irrep and its exact quartic), g.py (Dirac-mate table, connectivity). This file merges their json into results.json.
Usage: python a.py; python b.py; python c.py; python d.py 0.2 0.6 1.2; python e.py; python f.py; python g.py; python run.py"""
import json,glob
P='<local-path>'
R={}
for f in ['a_results','b_results','c_results','d1_results','g_results']: R[f]=json.load(open(P+f+'.json'))
for f in sorted(glob.glob(P+'d2_results_*.json')): R[f.split('/')[-1][:-5]]=json.load(open(f))
R['exact_quartic_per_irrep']={'law':'784 x^4 - 56 g y x^3 + (g^2 - b^2 - 728 - 56 y^2) x^2 + 56 g y x + (b^2-169) y^2 - g^2 + 169 = 0','x':'cos omega','y':'cos phi_j(k)','g':'eigenvalue of the 13-regular gauge graph','b':'eigenvalue of the crossing biadjacency B (15-regular)','irreps (dim,g,b)':[(5,5,-9),(3,9,-5),(30,-3,-1),(25,1,3),(1,13,15)],'checked_against':'full 3584-dim arc walk eigenvalues at phi=0.2 and 1.2 (all 5 irreps), 1e-5'}
json.dump(R,open(P+'results.json','w'),indent=1,default=str)
print('results.json written')
