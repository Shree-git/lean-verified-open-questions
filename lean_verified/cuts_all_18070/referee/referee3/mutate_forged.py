#!/usr/bin/env python3
"""Referee 3 mutations on copies of the packet; every mutation re-forges SHA256SUMS and the
independent pins in integrity.py (and integrity.py's own digest) so the math checkers must catch it."""
import sys,os,hashlib,re,pathlib,shutil,subprocess,argparse
ap=argparse.ArgumentParser(description='forged-hash mutation tests; run CHECK.sh on mutated copies')
ap.add_argument('packet',help='packet folder (read only, copied)')
ap.add_argument('work',help='scratch folder for mutated copies (created; must be outside the packet)')
args=ap.parse_args()
SRC=pathlib.Path(args.packet).resolve(); WORK=pathlib.Path(args.work).resolve()
if WORK==SRC or SRC in WORK.parents: sys.exit('work folder must be outside the packet')
WORK.mkdir(parents=True,exist_ok=True)
def forge(d,name):
    h=hashlib.sha256((d/name).read_bytes()).hexdigest()
    s=(d/'SHA256SUMS').read_text(); s=re.sub(r'[0-9a-f]{64}  '+re.escape(name)+r'\n',h+'  '+name+'\n',s); (d/'SHA256SUMS').write_text(s)
    ip=(d/'integrity.py').read_text(); ip=re.sub(r'("'+re.escape(name)+r'":\s*")[0-9a-f]{64}',r'\g<1>'+h,ip); (d/'integrity.py').write_text(ip)
    h2=hashlib.sha256((d/'integrity.py').read_bytes()).hexdigest()
    s=(d/'SHA256SUMS').read_text(); s=re.sub(r'[0-9a-f]{64}  integrity.py\n',h2+'  integrity.py\n',s); (d/'SHA256SUMS').write_text(s)
def sub(d,name,old,new):
    t=(d/name).read_text(); assert t.count(old)>=1,(name,old); (d/name).write_text(t.replace(old,new,1)); forge(d,name)
M={
 # 1: weaken residual threshold to non-strict (generator) -> regenerated order files must differ
 'residual_nonstrict': lambda d: sub(d,'residual.cpp','if(2*z<k-D){','if(2*z<=k-D){'),
 # 2: falsify an exclusion row in order-71 (change last row's profile score) with forged pins
 'order71_row': lambda d: (lambda p: (p.write_text('\n'.join(p.read_text().split('\n')[:-2]+[' '.join(p.read_text().split('\n')[-2].split()[:-1]+[str(int(p.read_text().split('\n')[-2].split()[-1])-1)]),''])), forge(d,'order-71.txt')))(d/'order-71.txt'),
 # 3: scores.cpp prunes too aggressively (incumbent+1) -> optimum/visited counts change
 'scores_overprune': lambda d: sub(d,'scores.cpp','(reach[p][k]&target(best))','(reach[p][k]&target(best+1))'),
 # 4: replay formula check off by one (B formula uses C instead of C-1)
 'replay_formula': lambda d: sub(d,'replay.py','need(2*B==k*k+cost(n)-1','need(2*B==k*k+cost(n)'),
}
bad=False
for name,fn in M.items():
    d=WORK/('mut_'+name); shutil.rmtree(d,ignore_errors=True); shutil.copytree(SRC,d)
    fn(d)
    p=subprocess.run(['bash','CHECK.sh'],cwd=d,capture_output=True,text=True,env=dict(os.environ))
    err=(p.stderr.strip().splitlines() or [''])[-1]
    out=(p.stdout.strip().splitlines() or [''])[-1]
    print(f"{name}: exit={p.returncode} rejected={p.returncode!=0} last_stdout={out!r} last_stderr={err!r}",flush=True)
    if p.returncode==0: bad=True
sys.exit(1 if bad else 0)
