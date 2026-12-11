#!/bin/sh
# run2200 batch D: the walk A4 in the own wells of 8, 20, 28 at r_v = 0.75, 0.8, 0.85; L = 64, qc = 0.8
cd <local-path>
PY=<local-path>
export MODEL=A4
/usr/bin/time -l $PY run.py scan 64 0.8 ws:13.029:2.4 0.10 50 0.75,0.8,0.85 N8w
/usr/bin/time -l $PY run.py scan 64 0.8 ws:17.683:2.4 0.10 90 0.75,0.85 N20w
/usr/bin/time -l $PY run.py scan 64 0.8 ws:19.782:2.4 0.10 120 0.75,0.8,0.85 N28w
echo BATCHD DONE
