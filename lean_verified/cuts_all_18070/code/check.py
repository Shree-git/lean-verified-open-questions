#!/usr/bin/env python3
"""Independent goals: all constants, endpoint hypotheses and arithmetic case splits are fixed here."""
from pathlib import Path
import json
import sys
from kernel import Kernel,need

ROOT=Path(__file__).resolve().parent

def unique(items):
    d={}
    for k,v in items:
        need(k not in d,"duplicate JSON key")
        d[k]=v
    return d

def read(path):
    return json.loads(path.read_text(encoding="utf-8"),object_pairs_hook=unique)

FIXED={"arxiv":"2612.18070v1","tex_sha256":"ac2db0b9df76cf7b6c75538ea8b83c116f6b588c34a07a31eb76960a21f890fa","odd_min":3,"abs_divisor":2,"D":"C-3","B":"(k^2+C-1)/2","residual":[23,29,31,33,39,41,71],"score_max":23,"proof_cutoff":121}

def construction(sign,cert):
    K=Kernel("s t e i j",cert)
    f=K.define;h=K.input;q=K.step
    f("a","2*s+1");f("b","2*t+1")
    f("sig",str(sign));f("lam","a*t+sig*e")
    f("n","a*b+2*sig*e");f("k","(n-1)/2")
    f("U","s+t+1+e");f("M","s*t" if sign==1 else "s*t-e")
    f("S","(s+t-k)*i+s*(k-i)+sig*j")
    for v in ("s","t","e","j"):h(v+"n",v)
    h("ej","e-j");h("bound","k+1-U")
    K.identity("cross","a*t-(lam-sig*e)")
    K.identity("order","n-a-2*lam")
    K.identity("size","k-s-lam")
    q("room","lam-e")
    q("slope","k-t")
    K.identity("sum","S-((t-k)*i+s*k+sig*j)")
    h("gaplo","s-i");q("low","S-M")
    del K.facts["gaplo"],K.facts["low"]
    h("gaphi","i-s-1");q("high","-M-S")
    del K.facts["gaphi"],K.facts["high"]
    K.identity("cost","k-2*M-(U-1)")
    K.identity("transfer","k*(k+1)/2-M-(k**2+U-1)/2")
    return K.finish()


def inverse(cert):
    K=Kernel("s k D l b j U V d",cert)
    f=K.define;h=K.input;q=K.step
    f("n","2*k+1");f("a","b+2*s+1");f("m","n-a-b")
    f("p","k-s");f("y","m-p");f("mu","(k-D)/2")
    f("delta","D-l");f("spread","p*(V-U)")
    h("sn","s");h("bn","b");h("ls","l-(a-1)/2");h("dn","delta")
    h("large","k-4*D-1");h("gap","k-2*D-1")
    h("size","5*k-2*D-(D+1)**2")
    h("least","s*(l-k)+p*U-mu")
    h("most","(s+1)*(k-l)-p*V-mu")
    h("ord","V-U")
    q("lower","l-s");q("room","y-4*delta-1");q("positive","p-1")
    q("spreadcap","delta-spread")
    q("bottom","4*p*(U-s)+3*p")
    q("top","4*p*(s-V)+3*p")
    # Positive p permits cancellation. Sorted-list implications and
    # integrality for the two conditional branch inputs are in NOTE.md.
    need(K.facts["positive"]+K.raw("1")==K.raw("p"),"bad cancellation")
    h("left","4*(U-s)+3");h("right","4*(s-V)+3")
    q("Y","y")
    K.absurd("tooHigh","4*spread-4*y*(s+1-U)")
    K.absurd("tooLow","4*spread-4*y*(V-s+1)")
    h("us","s-U");h("vs","V-s")
    h("lo","s*(j-k)+p*U-mu");h("hi","(s+1)*(k-j)-p*V-mu")
    f("t","j-s");f("eta","(n-(2*s+1)*(2*t+1))/2")
    K.identity("product","eta-k+j+2*s*t")
    q("posBound","s*t-mu");q("negBound","k-j-s*t-mu")
    q("dplus","D-j+eta");q("dminus","D-j-eta")
    K.identity("exact","k*(k+1)/2-(k-d)/2-(k**2+d)/2")
    K.identity("overlap","(k**2+d)/2-(n**2/8-n/4+(d+1)/2-3/8)")
    return K.finish()

def ranges(cert):
    K=Kernel("w D",cert)
    K.define("k","(w**2-1)/2")
    K.input("u","w-11");K.input("cap","13*w/10-D");K.input("dn","D")
    K.step("trial","(3*w/10+3/2)**2-(2*w+1)")
    K.step("large","k-4*D-1")
    K.step("size","5*k-2*D-(D+1)**2")
    return K.finish()

def connector(cert):
    K=Kernel("D l h z q s k b i",cert)
    K.define("change","l-h-z")
    K.input("ln","l");K.input("hn","h")
    K.input("left","z-l+D");K.input("right","D-h-z")
    K.step("upper","D-change");K.step("lower","D+change")
    K.identity("move","(s+q+1)+(k+1-s-2*q-2)+(q+1)-(k+1)")
    K.identity("opposite","(b+2*s+1-(s+q))-(b-q)-(s+1)")
    K.identity("odd","2*k+1-(b+2*s+1)-b-2*(k-s-b)")
    K.identity("even","2*k+1-(b+2*s)-b-(2*(k-s-b)+1)")
    return K.finish()

def main():
    need(len(sys.argv)==1,"no subset mode")
    p=read(ROOT/"problem.json");c=read(ROOT/"cone.json")
    need(json.dumps(p,sort_keys=True)==json.dumps(FIXED,sort_keys=True),"wrong problem")
    need(type(c) is dict and set(c)=={"below","above","inverse","ranges","connector"},"wrong proof inventory")
    for obj in c.values():
        need(type(obj) is dict and all(type(x) is str for x in obj.values()),"wrong proof type")
    i=construction(1,c["below"]);j=construction(-1,c["above"])
    r=ranges(c["ranges"]);g=connector(c["connector"]);v=inverse(c["inverse"])
    print(f"ALGEBRA PASS: constructions {i}+{j}; large range {r}; connector {g}; inverse {v}.")
    print("Combinatorial hypotheses, integrality, sorted-list arguments and case splits: NOTE.md.")

if __name__=="__main__":
    try:
        main()
        sys.exit(0)
    except (OSError,KeyError,ValueError,TypeError,SyntaxError) as exc:
        print("FAIL:",exc,file=sys.stderr)
        codes={"wrong problem":11,"duplicate JSON key":13,"wrong proof inventory":14,
               "wrong polynomial for high":15,"wrong polynomial for room":16,
               "missing proof step tooLow":17,"operation outside proof cone":18,
               "unconsumed proof steps":19,"wrong polynomial for dminus":20,
               "wrong polynomial for upper":21,"wrong polynomial for trial":22}
        sys.exit(codes.get(str(exc),10))
