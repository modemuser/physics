#!/bin/sh
# run2187 batch 2b (replaces batch 2 after its a = 2 V, L = 128 run): L = 64 for every setting, L = 128 for a = 3 and 4
cd <local-path>
PY=<local-path>
for set in "2 0.7853981634" "3 0.7853981634" "4 0.7853981634" "3 0.5" "3 1.1"; do
  for way in V S; do $PY run.py A4 64 $set $way 28 1.1; done
done
for set in "4 0.7853981634" "3 0.7853981634"; do
  for way in V S; do /usr/bin/time -l $PY run.py A4 128 $set $way 28 1.1; done
done
