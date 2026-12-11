#!/usr/bin/env python3
"""Gate 4: Check every computed record has a runnable script or heavy marker."""
import glob
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    computed = 0
    missing = []
    for rf in sorted(glob.glob(os.path.join(ROOT, "registry/results/*.jsonl"))):
        for line in open(rf, encoding="utf-8"):
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") != "computed":
                continue
            computed += 1
            if r.get("heavy"):
                if not (r.get("seed") is not None or r.get("expected") is not None):
                    missing.append((r["id"], "marked heavy without seed/expected"))
                continue
            runs = r.get("runs") or []
            if not runs:
                missing.append((r["id"], "computed record with no runs and not marked heavy"))
                continue
            has_script = False
            for n in runs:
                rdir = os.path.join(ROOT, f"sims/run{n}")
                if os.path.isdir(rdir) and any(fn.endswith(".py") for fn in os.listdir(rdir)):
                    has_script = True
                    break
            if not has_script:
                missing.append((r["id"], f"runs {runs} have no .py script"))

    print(f"Computed-record gate: {computed} computed records checked, {len(missing)} without runnable script")
    for rid, msg in missing[:15]:
        print(f"  NOTE {rid}: {msg}")
    # Informative check: warn on older records lacking scripts if any, exit 0 unless --strict
    if "--strict" in sys.argv and missing:
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main()
