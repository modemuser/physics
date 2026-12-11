#!/bin/sh
# run2194 batch 4: the walk A4 at r_v = 0.85, 0.9 (L = 80, qc = 0.8, D = 0.10; batch 2's A4 line stopped in report() after rv = 0)
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan A4 80 0.8 ws:24:2.4 0.10 120 0.85,0.9
echo BATCH4 DONE
