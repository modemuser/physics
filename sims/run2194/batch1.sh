#!/bin/sh
# run2194 batch 1: control B, Woods-Saxon R = 24, d = 2.4, centre depth D = 0.10, L = 96, qc = 0.8; one process at a time
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan B 96 0.8 ws:24:2.4 0.10 100 0,0.5,0.8,0.9
echo BATCH1 DONE
