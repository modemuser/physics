#!/bin/bash
# fine structure (H-134) with run 2187 solver copied here (fs_run.py); no symmetry completion (memory)
cd <local-path>
P=../../.venv/bin/python
export FS_NOCOMP=1
$P fs_run.py A4 96 2 0.7853981634 V 60 1.1 _n3
$P fs_run.py A4 128 6 0.4 V 28 1.1 _m04
echo BATCH4 DONE
