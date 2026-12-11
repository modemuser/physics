#!/bin/sh
# run2200 batch B: test 3, each closure N in its own well R = r0 (2N)^(1/3), r0 = 24/100^(1/3), a = 2.4, D = 0.10; control B
cd <local-path>
PY=<local-path>
RV=0,0.5,0.7,0.75,0.8,0.85,0.9
/usr/bin/time -l $PY run.py scan 64 1.1 ws:13.029:2.4 0.10 50 $RV N8
/usr/bin/time -l $PY run.py scan 64 1.1 ws:17.683:2.4 0.10 70 $RV N20
/usr/bin/time -l $PY run.py scan 64 1.1 ws:19.782:2.4 0.10 80 $RV N28
/usr/bin/time -l $PY run.py scan 96 0.8 ws:24:2.4 0.10 120 $RV N50
/usr/bin/time -l $PY run.py scan 96 0.8 ws:28.303:2.4 0.10 160 $RV N82
echo BATCHB DONE
