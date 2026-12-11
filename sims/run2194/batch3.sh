#!/bin/sh
# run2194 batch 3: the folded Yukawa (uniform sphere R = 24 convolved with e^{-r/2.4}/r), D = 0.10, L = 96, qc = 0.8
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan B 96 0.8 fy:0.41667:24 0.10 100 0,0.8,0.85,0.9
echo BATCH3 DONE
