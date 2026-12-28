#!/bin/sh
# Runs all checks and compares with output.txt. About five minutes, most of it for order five.
cd "$(dirname "$0")" || exit 1
export PYTHONDONTWRITEBYTECODE=1
T=$(mktemp -d)
{ python3 steps.py && python3 order4.py && python3 order4_second.py && python3 order35.py &&
  python3 order8.py && c++ -O2 -std=c++17 -o "$T/recheck" recheck.cpp && "$T/recheck" &&
  python3 tests.py; } > "$T/out.txt" || { cat "$T/out.txt"; echo FAILED; exit 1; }
if [ "$1" = "--write" ]; then cp "$T/out.txt" output.txt; fi
diff "$T/out.txt" output.txt && echo "all checks agree with output.txt"
