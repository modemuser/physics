"""run 1705 driver: reruns every part and merges the json files into results.json. Usage: .venv/bin/python sims/run1705/run.py"""
import subprocess, json, os, sys
D = "<local-path>"
PY = "<local-path>"
for p in ["t_pockets.py", "part1.py", "part1b.py", "part2a.py", "part2b.py", "part3.py", "part3b.py", "part3c.py"]:
    r = subprocess.run([PY, os.path.join(D, p)], capture_output=True, text=True, env=dict(os.environ, OMP_NUM_THREADS="2"))
    open(os.path.join(D, "log_" + p.replace(".py", ".txt")), "w").write(r.stdout + r.stderr)
    print(p, "rc", r.returncode)
res = {}
for f in ["S_matrices", "part1", "part1b", "part2a", "part2b", "part3a", "part3b"]:
    res[f] = json.load(open(os.path.join(D, f + ".json")))
json.dump(res, open(os.path.join(D, "results.json"), "w"), indent=1)
