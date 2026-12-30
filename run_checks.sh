#!/bin/sh
# The first three programs belong to the proof and use only the standard library (about 2 minutes).
# The others are floating-point computations and are not part of the proof.
set -e
cd "$(dirname "$0")"
mkdir -p outputs
for p in check_constants verify_proof verify_n2_strict independent_check compressed_reversals; do
  python3 -B checks/$p.py > outputs/$p.txt
  tail -n 1 outputs/$p.txt
done
python3 -B checks/figure_data.py outputs/figure_data.txt
