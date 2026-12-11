#!/bin/zsh
# Run 226a full MC: 4 worlds in parallel. Logs in results/*.log
cd "$(dirname $0)"
PY=../.venv/bin/python
C="32 6 --settle 6000 --steps 40000"
$PY mc.py A-labels $=C --labels > results/A-labels.log 2>&1 &
$PY mc.py A-drift $=C --drift 0.03 > results/A-drift.log 2>&1 &
$PY mc.py A-sink $=C --sink 0.5 > results/A-sink.log 2>&1 &
$PY mc.py A-labels-decay $=C --labels --gamma 0.01 > results/A-labels-decay.log 2>&1 &
wait
for n in A-labels A-drift A-sink A-labels-decay; do $PY compare.py $n > results/$n.compare.txt 2>&1; done
echo done
