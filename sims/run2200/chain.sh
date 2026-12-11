#!/bin/sh
cd <local-path>
until grep -q "BATCHA DONE" outA.txt 2>/dev/null; do sleep 20; done
./batchB.sh > outB.txt 2> errB.txt
