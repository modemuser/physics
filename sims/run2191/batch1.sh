#!/bin/sh
# run2191 batch 1: the control B and the walk A4, scalar + vector at once; one process at a time
cd <local-path>
PY=<local-path>
M=0.7853981634
/usr/bin/time -l $PY run.py scan B 96 1.1 2 $M 60 0,0.5,0.8,0.9,0.95
/usr/bin/time -l $PY run.py scan B 64 1.1 2 $M 60 0,0.5,0.8,0.9,0.95
/usr/bin/time -l $PY run.py scan A4 48 1.1 2 $M 28 0,0.5,0.8,0.9
/usr/bin/time -l $PY run.py scan A4 64 1.1 2 $M 28 0,0.5,0.8,0.9
/usr/bin/time -l $PY run.py scan B 96 0.8 2 $M 60 0,0.8,0.9
/usr/bin/time -l $PY run.py scan B 96 1.4 2 $M 60 0,0.8,0.9
echo BATCH1 DONE
