#!/bin/bash
cd <local-path>
until grep -q "BATCH2 DONE" out_batch2.txt; do sleep 15; done
./batch3.sh > out_batch3.txt 2> err_batch3.txt
./batch4.sh > out_batch4.txt 2> err_batch4.txt
echo CHAIN DONE > chain_done.txt
