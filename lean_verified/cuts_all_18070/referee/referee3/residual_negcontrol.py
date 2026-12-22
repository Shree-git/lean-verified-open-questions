#!/usr/bin/env python3
"""Negative control: the residual exclusion test must NOT exclude everything when the threshold is set
at the true value (D' = C-1, which the explicit construction attains). Shows the test is not vacuous/over-strong."""
import importlib.util
src=open('params_residual.py').read()
g={}; exec(src.split('bad=[n for n')[0],g)
exec('def tsmall_max'+src.split('def tsmall_max')[1].split('for n in resid')[0],g)
C_fast=g['C_fast']; tsm=g['tsmall_max']
for n in (23,29,31):
    k=(n-1)//2; C=C_fast(n)
    for Dp in (C-3, C-1):
        if not k>2*Dp: print(n,Dp,"k<=2D', skip"); continue
        un=[]; tot=0
        for a in range(1,2*Dp+2):
            for b in range(0,a):
                if (a-b)%2==0: continue
                s=(a-b-1)//2; m=n-a-b
                for L0 in range(a*(a-1)//2,a*Dp+1):
                    for H0 in range(b*(b-1)//2,b*Dp+1):
                        tot+=1; M0=(a-b)*k-L0+H0; ok=False
                        for i in (0,1):
                            for q in range(b+1):
                                t=k+i-s-2*q
                                if t<0 or t>m: continue
                                Z=tsm(a,L0,s+q)-(s+q)*k+q*k-(H0-tsm(b,H0,b-q))+tsm(m,M0,t)
                                if 2*Z<k-Dp: ok=True;break
                            if ok:break
                        if not ok: un.append((a,b,L0,H0))
        print(f"n={n} D'={Dp} ({'C-3 real test' if Dp==C-3 else 'C-1 control'}): tuples={tot} unexcluded={len(un)} e.g. {un[:3]}")
