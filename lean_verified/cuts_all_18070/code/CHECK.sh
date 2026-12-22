#!/usr/bin/env bash
set -euo pipefail
[[ $# == 0 ]]
cd "$(dirname "$(realpath "$0")")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for m in normal optimized; do
  flags=(-B -E -s); if [[ "$m" == optimized ]]; then flags+=(-O); fi
  python3 "${flags[@]}" integrity.py
  opt=(-O2); if [[ "$m" == optimized ]]; then opt=(-O3 -DNDEBUG); fi
  g++ -std=c++17 -Wall -Wextra "${opt[@]}" scores.cpp -o "$tmp/scores"
  "$tmp/scores" > "$tmp/scores.txt"
  cmp "$tmp/scores.txt" scores.txt
  g++ -std=c++17 -Wall -Wextra "${opt[@]}" residual.cpp -o "$tmp/residual"
  mkdir "$tmp/$m-residual"
  (cd "$tmp/$m-residual"; "$tmp/residual")
  for f in order-*.txt; do cmp "$f" "$tmp/$m-residual/$f"; done
  [[ $(find "$tmp/$m-residual" -mindepth 1 | wc -l) -eq 7 ]]
  python3 "${flags[@]}" check.py >"$tmp/$m"
  python3 "${flags[@]}" replay.py >>"$tmp/$m"
  cmp "$tmp/$m" "$m.txt"
  python3 "${flags[@]}" tamper.py >"$tmp/tamper-$m"
  cmp "$tmp/tamper-$m" "tamper-$m.txt"
done
cmp "$tmp/normal" "$tmp/optimized"
cmp "$tmp/tamper-normal" "$tmp/tamper-optimized"
python3 -B -E -s integrity.py
cat "$tmp/normal"
cat "$tmp/tamper-normal"
echo 'CUTS EXACT ALL FINAL PASS: all exact replays match the shipped transcripts in both modes.'
exit 0
