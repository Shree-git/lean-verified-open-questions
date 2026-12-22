#!/usr/bin/env python3
"""Referee 3: construction for ALL odd pairs (a,b) (not only minimizers) with valid parameters
(sigma=+1 any, sigma=-1 requires e<=st), n<=121; checks d <= s+t+e from the explicit matrix."""
import importlib.util,sys
spec=importlib.util.spec_from_file_location("cc","construction_check.py")
src=open("construction_check.py").read().split("N=int(sys.argv[1])")[0]; g={}; exec(src,g)
tot=0;bad=0;tight=0
for n in range(3,122,2):
    k=(n-1)//2
    for a in range(1,n+1,2):
        for b in range(1,n+1,2):
            s,t=(a-1)//2,(b-1)//2; sig=1 if a*b<=n else -1; e=abs(n-a*b)//2
            if sig==-1 and e>s*t: continue
            deg,err=g['build'](n,a,b)
            if err: print("ERR",n,a,b,err); bad+=1; continue
            d=k-2*g['mu_of'](deg); tot+=1
            if d>s+t+e: bad+=1; print("FAIL",n,a,b,d,s+t+e)
            tight+= d==s+t+e
print(f"pairs built={tot} failures={bad} tight(d==s+t+e)={tight}")
