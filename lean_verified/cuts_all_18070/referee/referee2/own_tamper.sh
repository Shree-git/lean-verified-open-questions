#!/usr/bin/env bash
# Own tamper tests on disposable copies of the packet; each must be rejected.
set -u
SRC="$1"; W=$(mktemp -d)
t(){ name="$1"; prog="$2"; shift 2; rm -rf "$W/p"; cp -r "$SRC" "$W/p"; (cd "$W/p" && eval "$@"); out=$(cd "$W/p" && python3 -B -E -s $prog 2>&1 >/dev/null); rc=$?; echo "[$name] $prog rc=$rc :: ${out:0:90}"; }
t "order-71 last row z changed"      replay.py "python3 -c \"p='order-71.txt';L=open(p).read().splitlines();r=L[-1].split();r[6]=str(int(r[6])-1);L[-1]=' '.join(r);open(p,'w').write('\n'.join(L)+'\n')\""
t "order-41 row q -> b+1"            replay.py "python3 -c \"p='order-41.txt';L=open(p).read().splitlines();r=L[500].split();r[4]=str(int(r[1])+1);L[500]=' '.join(r);open(p,'w').write('\n'.join(L)+'\n')\""
t "order-31 row deleted"             replay.py "sed -i '700d' order-31.txt"
t "order-29 header C changed"        replay.py "sed -i '1s/^29 7 4/29 8 5/' order-29.txt"
t "residual list loses 71"           replay.py "sed -i 's/\[23,29,31,33,39,41,71\]/[23,29,31,33,39,41]/' replay.py"
t "scores.txt mu 23 -> 4"            replay.py "sed -i 's/^23 11605141649 4 3 63/23 11605141649 4 4 62/' scores.txt"
t "scores.txt count 21 changed"      replay.py "sed -i 's/^21 915695102 /21 915695103 /' scores.txt"
t "cone: drop square in bottom"      check.py  "sed -i 's/+square(D+1-2\*s)//' cone.json"
t "cone: ranges size constant"       check.py  "sed -i 's/3731/3732/' cone.json"
t "problem.json residual list"       check.py  "sed -i 's/71\]/73]/' problem.json"
# residual.cpp with non-strict exclusion must change its output (compare against shipped files)
rm -rf "$W/p"; cp -r "$SRC" "$W/p"; (cd "$W/p" && sed -i 's/if(2\*z<k-D)/if(2*z<=k-D)/' residual.cpp && g++ -O2 -std=c++17 residual.cpp -o r && mkdir o && cd o && ../r; echo "rc=$?"; for f in ../order-*.txt; do cmp -s $f $(basename $f) || echo "differs: $(basename $f)"; done) | tr '\n' ' '; echo " <- [residual.cpp <= instead of <]"
# scores.cpp with a wrong pruning test (prune only on exact k^2) must change output or fail
rm -rf "$W/p"; cp -r "$SRC" "$W/p"; (cd "$W/p" && sed -i 's/(reach\[p\]\[k\]&target(best))/(reach[p][k]\&target(best+1))/' scores.cpp && g++ -O2 -std=c++17 scores.cpp -o sc && timeout 900 ./sc > out.txt; echo "rc=$?"; cmp -s out.txt scores.txt && echo same || echo differs) | tr '\n' ' '; echo " <- [scores.cpp over-pruning target(best+1)]"
rm -rf "$W"
