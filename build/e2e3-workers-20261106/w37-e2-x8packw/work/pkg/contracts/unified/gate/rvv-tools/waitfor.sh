#!/bin/bash
# usage: waitfor.sh <file> <regex> <max seconds>   -- poll until the regex appears in the file
f="$1"; re="$2"; max="$3"; t=0
while [ $t -lt $max ]; do
  if grep -q "$re" "$f" 2>/dev/null; then echo "found after ${t}s"; exit 0; fi
  sleep 10; t=$((t+10))
done
echo "not found after ${max}s"; exit 1
