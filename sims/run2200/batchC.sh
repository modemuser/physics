#!/bin/sh
# run2200 batch C: the walk A4 against B at one small well (N = 20, R = 17.683), L = 64, qc = 0.8, r_v = 0.8; memory watched
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan 64 0.8 ws:17.683:2.4 0.10 70 0.8 N20c
MODEL=A4 /usr/bin/time -l $PY run.py scan 64 0.8 ws:17.683:2.4 0.10 90 0.8 N20c
echo BATCHC DONE
