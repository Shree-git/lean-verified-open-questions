#!/bin/sh
# Completes this project: copies the proof sources of the exact formula (item 236) into src/.
# Run from this folder. Files that exist here (Main.lean, Lemmas/Exact.lean, Lemmas/Fourth/) are kept.
set -e
B=../../../../dicut_18070/lean/proof/dicut/src
cp -n "$B/Statements.lean" src/
cp -rn "$B/Lemmas/." src/Lemmas/
(find src -type f | sort | xargs sha256sum) | diff - ../../SRC_SHA256SUMS && echo "sources complete and identical to the gated tree"
