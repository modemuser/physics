"""Run 1832 driver. Fast parts re-run here (about 1 min); the optimisation scans p9.py, p9b.py, p9e.py (minutes) are run by hand,
their outputs p9*.json / p9e.out are merged if present. Files: common.py (run 1830's construction), ringlib.py (ring-covariant Hodge form)."""
import subprocess, json, os, sys
H = os.path.dirname(os.path.abspath(__file__)); py = sys.executable
for s in ('p2.py', 'p3.py', 'p4.py', 'p5b.py', 'p7.py', 'p8.py', 'p9d.py', 'p10.py'):
    print('==', s); print(subprocess.run([py, s], cwd=H, capture_output=True, text=True).stdout[-3000:])
R = {}
for f in ('p2', 'p3', 'p7', 'p8', 'p10', 'p9', 'p9b', 'p9e'):
    fn = os.path.join(H, f + '.json')
    if os.path.exists(fn): R[f] = json.load(open(fn))
json.dump(R, open(os.path.join(H, 'results.json'), 'w'), indent=1)
