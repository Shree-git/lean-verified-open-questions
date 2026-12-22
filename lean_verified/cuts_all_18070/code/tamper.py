#!/usr/bin/env python3
"""Exercise the actual CLI entry points, independently of the integrity gate."""
import json
from hashlib import sha256
from pathlib import Path
from shutil import copytree
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent

tested=set()

def trial(name,program,status,expected,edit):
    if status in tested or status<=0:raise ValueError('duplicate status')
    tested.add(status)
    with TemporaryDirectory() as scratch:
        d=copytree(ROOT,Path(scratch)/"packet")
        edit(d)
        argv=[sys.executable,"-B","-E","-s"]
        if sys.flags.optimize:argv.append("-O")
        proc=subprocess.run(argv+[program],cwd=d,capture_output=True,text=True,timeout=15)
        if proc.returncode!=status or proc.stderr.strip()!="FAIL: "+expected:
            raise ValueError("not a controlled rejection: "+name+"; "+repr((proc.returncode,proc.stdout,proc.stderr)))
    print(f"REJECTED rc={status}: {name}")

def mutate(filename,fn):
    def edit(d):
        target=d/filename
        record=json.loads(target.read_text(encoding="utf-8"))
        fn(record)
        target.write_text(json.dumps(record)+"\n",encoding="utf-8")
    return edit

def append(d,name,payload):
    with (d/name).open("ab") as f:
        f.write(payload)

def omit(d):
    p=d/"SHA256SUMS"
    p.write_bytes(b"".join(line for line in p.read_bytes().splitlines(True) if not line.endswith(b"  cone.json\n")))

def duplicate(d):
    p=d/"SHA256SUMS"
    append(d,p.name,p.read_bytes().splitlines(True)[0])

def rehash(d,filename):
    p=d/filename
    old=sha256(p.read_bytes()).hexdigest()
    append(d,filename,b" ")
    new=sha256(p.read_bytes()).hexdigest()
    m=d/"SHA256SUMS"
    m.write_bytes(m.read_bytes().replace(old.encode(),new.encode()))

def alter(before,after):
    def edit(d):
        path=d/"order-23.txt"
        data=path.read_bytes()
        if data.count(before)!=1:raise ValueError("invalid mutation target")
        path.write_bytes(data.replace(before,after))
    return edit

def badscore(d):
    p=d/"scores.txt"
    p.write_bytes(p.read_bytes().replace(b"23 11605141649 4 3 63 ",b"23 11605141649 4 3 64 "))

def main():
    trial("off-by-one in contradiction","check.py",11,"wrong problem",mutate("problem.json",lambda r:r.update(D="C-2")))
    trial("duplicate JSON key","check.py",13,"duplicate JSON key",lambda d:(d/"cone.json").write_bytes(b'{"x":"0","x":"1"}'))
    trial("missing overshoot construction","check.py",14,"wrong proof inventory",mutate("cone.json",lambda r:r.pop("above")))
    trial("wrong sign of exceptional correction","check.py",15,"wrong polynomial for high",mutate("cone.json",lambda r:r["above"].update(high=r["below"]["high"])))
    trial("weakened capacity","check.py",16,"wrong polynomial for room",mutate("cone.json",lambda r:r["inverse"].update(room="0")))
    trial("missing integral branch","check.py",17,"missing proof step tooLow",mutate("cone.json",lambda r:r["inverse"].pop("tooLow")))
    trial("negative operation in cone","check.py",18,"operation outside proof cone",mutate("cone.json",lambda r:r["below"].update(cost="1-1")))
    trial("extra step","check.py",19,"unconsumed proof steps",mutate("cone.json",lambda r:r["inverse"].update(unused="0")))
    trial("wrong side of absolute value","check.py",20,"wrong polynomial for dminus",mutate("cone.json",lambda r:r["inverse"].update(dminus="2*negBound")))
    trial("bad connector","check.py",21,"wrong polynomial for upper",mutate("cone.json",lambda r:r["connector"].update(upper="left")))
    trial("wrong large-range endpoint","check.py",22,"wrong polynomial for trial",mutate("cone.json",lambda r:r["ranges"].update(trial="0")))
    trial("wrong B(23)","replay.py",41,"bad small witness",badscore)
    row=b"\n2 1 1 2 0 0 3\n"
    trial("wrong residual threshold","replay.py",48,"order header",alter(b"23 6 3\n",b"23 6 4\n"))
    trial("duplicated exclusions","replay.py",49,"duplicate summary",alter(row,row+row[1:]))
    trial("omitted exclusion","replay.py",50,"missing summary",alter(row,b"\n"))
    trial("impossible profile","replay.py",51,"invalid profile",alter(row,b"\n2 1 1 2 2 0 3\n"))
    trial("false profile score","replay.py",52,"wrong balanced score",alter(row,b"\n2 1 1 2 0 0 2\n"))
    trial("equality does not exclude","replay.py",53,"nonstrict exclusion",alter(row,b"\n2 1 1 2 0 1 4\n"))
    trial("outside summary domain","replay.py",54,"extraneous summary",lambda d:append(d,"order-23.txt",b"1 0 0 1 0 0 0\n"))
    trial("symlink","integrity.py",61,"nonregular packet member",lambda d:(d/"extra").symlink_to("NOTE.md"))
    trial("missing input","integrity.py",62,"missing file",lambda d:(d/"order-71.txt").unlink())
    trial("extra input","integrity.py",63,"extra file",lambda d:append(d,"extra.json",b"{}"))
    trial("bad syntax","integrity.py",64,"malformed digest line",lambda d:append(d,"SHA256SUMS",b"invalid\n"))
    trial("duplicate manifest member","integrity.py",65,"duplicate manifest entry",duplicate)
    trial("omitted manifest member","integrity.py",66,"manifest set mismatch",omit)
    trial("changed transcript","integrity.py",67,"manifest digest mismatch",lambda d:append(d,"normal.txt",b"X"))
    pins=["problem.json","cone.json","scores.txt"]+[f"order-{n}.txt" for n in (23,29,31,33,39,41,71)]
    for i,filename in enumerate(pins):
        trial("rehash of "+filename,"integrity.py",70+i,"independent pin mismatch "+filename,lambda d:rehash(d,filename))
    if len(tested)!=36:raise ValueError("missing cases")
    print("TAMPER PASS: 36 distinct controlled rejection codes.")

if __name__=="__main__":
    try:
        if len(sys.argv)!=1:raise ValueError("no subset mode")
        main()
        sys.exit(0)
    except (OSError,ValueError,TypeError,KeyError,subprocess.SubprocessError) as exc:
        print("FAIL:",exc,file=sys.stderr)
        sys.exit(80)
