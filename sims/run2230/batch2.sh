#!/bin/bash
cd <local-path>
P=../../.venv/bin/python
$P part2_atom.py 3 192 ooo 1
for cfg in "3 256" "4 256" "4 320" "5 320" "5 384"; do
  set -- $cfg
  $P part2_atom.py $1 $2 eee 8
  $P part2_atom.py $1 $2 eeo 5
  $P part2_atom.py $1 $2 ooe 2
  $P part2_atom.py $1 $2 ooo 1
done
echo BATCH2 DONE
