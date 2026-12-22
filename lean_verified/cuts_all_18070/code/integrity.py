#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import re
import sys

PINS={
    "problem.json":"18c588ca81137cabb9e273fc24668f73909e436d9b7afc5926db072295e9e909",
    "cone.json":"562bd2b5c4aaafcb71bf9b584dcc1542b9c7bee060f02dc8dde73886b529da76",
    "scores.txt":"1dc138233523f4a9b7f6953c7630bbf392935fd81a9c50cd2ba4b6ad7f301cea",
    "order-23.txt":"c98a675d45a997e6ff2057cf16760b086eb0563f54a6ea4ca0d8476d25c9d784",
    "order-29.txt":"34cd2b4fe4b8cb64919e6d147a0dceca995e2ecb06c09217cd9898cf797edc1f",
    "order-31.txt":"da0b3c450ba6bbeb68203610dca4293ba8d924ac2118ff9ddafc8cf3a3a782a9",
    "order-33.txt":"8b934957bfe067146f3ecfa9ec915509b0a7435a3fc815df5e370467d2fbb7d8",
    "order-39.txt":"64a36fc3ea773ae41ce7a7bb1113af73e89a81362cde7e96748dce52a30c3140",
    "order-41.txt":"e96f5c1ce1d2f39fdb6f00fa07338df0f670d48cd401596c63f03e88dc344db0",
    "order-71.txt":"da61628bc254a8fbb86860dc9b0d79b123581c19a35019fac9af2161e9a1cffd",
}
EXPECTED=set(PINS)|set("NOTE.md SOURCE_READING.md CLEARANCE.md VERIFICATION.md CHECK.sh check.py kernel.py replay.py residual.cpp scores.cpp integrity.py tamper.py normal.txt optimized.txt tamper-normal.txt tamper-optimized.txt".split())

def need(ok,code,reason):
    if not ok:
        print("FAIL:",reason,file=sys.stderr)
        sys.exit(code)

def manifest(d):
    entries=list(d.iterdir())
    need(all(not p.is_symlink() and p.is_file() for p in entries),61,"nonregular packet member")
    expected=EXPECTED|{"SHA256SUMS"}
    names={p.name for p in entries}
    need(not (expected-names),62,"missing file")
    need(not (names-expected),63,"extra file")
    sums={}
    for line in (d/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9._-]+)",line)
        need(m is not None,64,"malformed digest line")
        digest,name=m.groups()
        need(name not in sums,65,"duplicate manifest entry")
        sums[name]=digest
    need(set(sums)==EXPECTED,66,"manifest set mismatch")
    for name in sorted(sums):
        digest=sha256((d/name).read_bytes()).hexdigest()
        need(sums[name]==digest,67,"manifest digest mismatch")
        if name in PINS:
            need(PINS[name]==digest,70+list(PINS).index(name),"independent pin mismatch "+name)

if __name__=="__main__":
    try:
        need(len(sys.argv)==1,60,"no arguments")
        manifest(Path(__file__).resolve().parent)
        print(f"INTEGRITY PASS: {len(EXPECTED)} manifested files; {len(PINS)} mathematical input pins.")
        sys.exit(0)
    except (OSError,ValueError,TypeError) as exc:
        print("FAIL:",exc,file=sys.stderr);sys.exit(68)
