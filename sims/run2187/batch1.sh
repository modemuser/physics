#!/bin/sh
# run2187 batch 1: the Gamma valley of the walk (A4) and the control (B) with the same cut, L = 96
cd <local-path>
PY=<local-path>
for set in "2 0.7853981634" "3 0.7853981634" "4 0.7853981634" "3 0.5" "3 1.1"; do
  for way in V S; do
    $PY run.py A4 96 $set $way 28 1.1
    $PY run.py B 96 $set $way 16 1.1
  done
done
