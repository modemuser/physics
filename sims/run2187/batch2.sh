#!/bin/sh
# run2187 batch 2: second size L = 128 (A4), then the cut's effect (qc = 0.8, 1.4 at L = 96) and the whole zone (L = 48)
cd <local-path>
PY=<local-path>
for set in "2 0.7853981634" "3 0.7853981634" "4 0.7853981634" "3 0.5" "3 1.1"; do
  for way in V S; do
    /usr/bin/time -l $PY run.py A4 128 $set $way 28 1.1
  done
done
for qc in 0.8 1.4; do for set in "2 0.7853981634" "3 0.7853981634"; do for way in V S; do
  $PY run.py A4 96 $set $way 28 $qc
done; done; done
for way in V S; do $PY run.py A4 48 2 0.7853981634 $way 40 0; done
