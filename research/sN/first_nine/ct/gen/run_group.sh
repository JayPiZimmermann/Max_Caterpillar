#!/bin/bash
# usage (from the repository root, through the cn wrapper):
#   bash research/sN/first_nine/ct/gen/run_group.sh F1 F2 ...
# Generates ct/data/F<NN>.lean (chunks of 432 profiles) for each family index and compiles it to
# .lake/build/lib/research/sN/first_nine/ct/data/F<NN>.olean; log in ct/data/F<NN>.log.
set -u
D=research/sN/first_nine/ct
O=.lake/build/lib/research/sN/first_nine/ct/data
mkdir -p $D/data $O
for f in "$@"; do
  n=$(printf '%02d' $f)
  ( cd $D/gen && python3 certs.py lean $f 432 ../data/F$n.lean ) || { echo "GEN FAIL $f"; continue; }
  s=$(date +%s.%N)
  if lake env lean -o $O/F$n.olean $D/data/F$n.lean > $D/data/F$n.log 2>&1; then r=OK; else r=FAIL; fi
  e=$(date +%s.%N)
  echo "family $f $r $(echo "$e - $s" | bc) s" | tee -a $D/data/F$n.log
done
