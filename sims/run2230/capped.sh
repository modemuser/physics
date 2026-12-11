#!/bin/bash
# run a command; kill it if its RSS passes 1.5 GB (memory cap of this run)
cd <local-path>
"$@" &
PID=$!
MAX=0
while kill -0 $PID 2>/dev/null; do R=$(ps -o rss= -p $PID | tr -d " "); [ -n "$R" ] && [ "$R" -gt "$MAX" ] && MAX=$R; if [ -n "$R" ] && [ "$R" -gt 1500000 ]; then kill $PID; echo "KILLED at RSS $R kB"; fi; sleep 2; done
echo "peak RSS $MAX kB"
