"""Run 1684 driver: lists the scripts in the order they were run and merges their json outputs into results.json.
Order: t1.py (vacuum), scat84.py + klein_pred.py (single-walker Klein T(eps)), t2a.py <phi0> 0.25 256 100 20 <w_edge> (many-body Klein),
t2b.py (Schwinger sweeps), t3.py + t3b.py (Jackiw-Rebbi), t4a.py (body in a field on the sea), t4b.py + t4c.py (two-body meeting, TDA), t5.py (parity of the vertex pair state).
Run with: OMP_NUM_THREADS=2 .venv/bin/python sims/run1684/<script>."""
import json,glob,os
os.chdir('<local-path>')
R={}
for f in sorted(glob.glob('results_*.json')):
    R[f[:-5]]=json.load(open(f))
json.dump(R,open('results.json','w'),indent=1,default=str)
print(len(R),'result files merged into results.json')
