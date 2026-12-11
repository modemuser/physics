#!/bin/sh
cd <local-path>
until grep -q "BATCHB DONE" outB.txt 2>/dev/null; do sleep 20; done
./batchC.sh > outC.txt 2> errC.txt
