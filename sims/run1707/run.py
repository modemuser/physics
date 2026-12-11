"""run 1707 driver: python run.py  (partA, partA2 -> logs; partC -> results.json; partD). Each part is also runnable alone. ~20 s."""
import subprocess, sys
for p in ("partA.py", "partA2.py", "partC.py", "partD.py"):
    out = subprocess.run([sys.executable, "<local-path>" + p], capture_output=True, text=True)
    open("<local-path>" + p[:-3] + ".txt", "w").write(out.stdout + out.stderr)
    print(p, "exit", out.returncode)
