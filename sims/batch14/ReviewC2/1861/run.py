#!/usr/bin/env python3
"""Run 1861 driver: runs part1.py (Garside bridges, exact 8x8 and 240-root permutations) and part2.py (lifts to the 248 states, signed permutations),
then merges the outputs into out.txt and results.json."""
import subprocess, json, sys, os
D = os.path.dirname(os.path.abspath(__file__)); PY = sys.executable
for f in ("part1.py", "part2.py"):
    subprocess.run([PY, os.path.join(D, f)], check=True, stdout=subprocess.DEVNULL)
out = open(os.path.join(D, "out_part1.txt")).read() + "\n\n##### PART 2 #####\n" + open(os.path.join(D, "out_part2.txt")).read()
open(os.path.join(D, "out.txt"), "w").write(out)
json.dump({"part1": json.load(open(os.path.join(D, "results_part1.json"))), "part2": json.load(open(os.path.join(D, "results_part2.json")))}, open(os.path.join(D, "results.json"), "w"), indent=1)
print("done")
