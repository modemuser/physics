"""Run 1930: driver. Runs parts A and B in order and writes out.txt next to this file."""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
py = sys.executable
with open(os.path.join(here, 'out.txt'), 'w') as out:
    for part in ('runa.py', 'runb1.py', 'runb2.py', 'runb3.py', 'runb4.py'):
        out.write('\n######## %s\n' % part); out.flush()
        subprocess.run([py, os.path.join(here, part)], stdout=out, stderr=subprocess.STDOUT, check=True)
