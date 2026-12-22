# Referee's independent exact check of (N1)-(N6) of PROOF.md Section 6, plus k >= 4D.
import sys
from fractions import Fraction as F
def E(k):
    return min(s*s+q+min(r,2*s+2-r) for s in range(0,k+1) if s*s<=k+2 for q,r in [divmod(k-s,2*s+1)])
def Ebr(k):
    return min(s*s+t+abs(k-2*s*t-s-t) for s in range(0,k+1) for t in range(0,k+1))
def Bok(k,D,h,s,b):  # Lemma B hypotheses at level h for actual (s,b)
    Dh=D+h*h+h
    if not k>D+Dh: return False
    return (k-s)*(k-Dh)>(s+1)*k if b==0 else k>=s+2*b
def UVok(k,D,s,b,l):
    Ds=D+s*s+s; nu=F(k-Ds,2); p=k-2*s
    if not 2*s*(s+1)+F(k-2*s-2*b,k)*((s+1)*l+nu) > Ds-l: return False
    if s>=1:
        W=(nu+s*(k-l))/p
        if not (k-2*b)*W-(k-2*s-2*b)*(s-1) > Ds-l: return False
    return True
def check(k,full):
    D=E(k)-2
    if D<0 or not k>=2*D+1: return 'N1'
    if not k>=4*D: return '4D'
    sstar=D
    h=1
    while D+D+h*h+h<k:
        # every s<=D, b<=2D-2s: B1, B2 (worst s=D for b=0; k>=4D+h covers b>0 and k>=s+2b+h)
        if k>=4*D+h and all(Bok(k,D,h,s,0) for s in range(D+1)):
            sstar=min(sstar,(D+h*h)//(2*h))
        h+=1
    for s in range(sstar+1):
        Ds=D+s*s+s
        if s==0: ls=F(D)
        else:
            if not k-2*s*s-2*s>0: return ('N3',s)
            # Lemma D needs Lemma B at level s and k>=2s+2b for EVERY a-priori b<=2D-2s
            if not (k>=2*s+2*(2*D-2*s) and all(Bok(k,D,s,s,b) for b in (0,1,2*D-2*s) if b<=2*D-2*s)): return ('LemD-hyp',s)
            ls=min(F(D),k-F((k-s)*(k-Ds),k-2*s*s-2*s))
        if ls<s: continue
        bs=min(2*D-2*s,int((2*(ls-s))//1))
        if not all(Bok(k,D,s,s,b) for b in range(0,bs+1)) if full else not (Bok(k,D,s,s,0) and Bok(k,D,s,s,bs)): return ('N4',s)
        if not k>=2*s+2*bs: return ('N4b',s)
        if full:
            for b in range(bs+1):
                for l in (s+F(b,2),ls):
                    if l<=ls and not UVok(k,D,s,b,l): return ('UV',s,b)
        else:
            if not all(UVok(k,D,s,b,l) for b in (0,bs) for l in (F(s),ls)):
                for b in range(bs+1):
                    for l in (s+F(b,2),ls):
                        if l<=ls and not UVok(k,D,s,b,l): return ('UV',s,b)
    return 'OK'
if __name__=='__main__':
    lo,hi,full=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]=='full'
    bad=[]
    for k in range(lo,hi+1):
        if k<=400: assert E(k)==Ebr(k)
        r=check(k,full)
        if r!='OK': bad.append((k,r))
    print("range",lo,hi,"full" if full else "corners","fails",len(bad),bad[:20],flush=True)
