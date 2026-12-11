#!/bin/bash
cd <local-path>
PY=<local-path>
while read u d r; do
  nohup $PY A3d.py 10 $u $d 0.4 $r 200 > outA3d_${u}_${d//,/}_$r.txt 2>&1 &
done <<EOF
net 0,0,1 N8
net 0,0,1 C0N8
net 0,0,1 F12
star 0,0,1 N8
star 0,0,1 C0N8
star 0,0,1 F12
net 1,1,1 C0N8
star 1,1,1 C0N8
EOF
