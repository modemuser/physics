#!/bin/sh
# run2200 batch A: tests 1 and 2 on control B, L = 96, qc = 0.8, D = 0.10; one process at a time
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan 96 0.8 fy:0.298854:24.698048 0.10 140 0.85,0,0.8,0.9 T2m
/usr/bin/time -l $PY run.py scan 96 0.8 fy:0.41667:24 0.10 140 0.85 T2o
/usr/bin/time -l $PY run.py scan 96 0.8 ws:24:2.4 0.10 140 0.3333,0.3536,0.6667,0.8889,0.9428 T1
echo BATCHA DONE
