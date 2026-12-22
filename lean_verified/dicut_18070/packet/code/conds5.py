# AI checks only. Exact (integer/Fraction) check of the numeric hypotheses (N0)-(N6)
# of PROOF.md v1.1, Section 6, in the repaired logical order:
# for each s, Lemma B at level s and the Lemma D preconditions are checked for EVERY
# actual b <= 2D-2s (via (N0)) BEFORE l* is used to skip s or to bound b by b*.
from fractions import Fraction as Fr
import sys

def Efun(k):
    best = None; s = 0
    while s*s <= k+1:
        q, r = divmod(k-s, 2*s+1); c = s*s+q+min(r, 2*s+2-r)
        best = c if best is None or c < best else best
        s += 1
    return best

def UV(k, D, s, b, l):
    Ds = D+s*s+s; nu = Fr(k-Ds, 2)
    U = 2*s*(s+1)+Fr(k-2*s-2*b, k)*((s+1)*l+nu)
    if not U > Ds-l: return 'N5'
    if s > 0:
        W = (nu+s*(k-l))/(k-2*s)
        V = (k-2*b)*W-(k-2*s-2*b)*(s-1)
        if not V > Ds-l: return 'N6'
    return None

def check(k, st):
    D = Efun(k)-2
    if D < 0: return 'D<0'
    if not k >= 2*D+1: return 'N1'
    # (N0): with 2s+b <= 2D (A2) it gives k >= s+2b ((B2), b>0) and k >= 2s+2b (Lemma D/E) for the actual b
    if not k >= 4*D: return 'N0'
    # (N2): s* from Lemma C at the best admissible level h (worst case s = D for the b = 0 clause)
    smax = D; h = 1
    while k > 2*D+h*h+h:
        if k >= 4*D+h and (k-D)*(k-(D+h*h+h)) > (D+1)*k:
            smax = min(smax, (D+h*h)//(2*h))
        h += 1
    if smax == D: st['fallback'] += 1
    for s in range(0, smax+1):
        Ds = D+s*s+s
        # (N3) pre-Lemma-D, for every actual b: Lemma B at level s and k-2s^2-2s > 0
        if not k > D+Ds: return ('N3:B1', s)
        if not (k-s)*(k-Ds) > (s+1)*k: return ('N3:B2', s)
        if not k-2*s*s-2*s > 0: return ('N3:den', s)
        # only now Lemma D applies: l <= l*, hence b <= b*
        lmax = Fr(D) if s == 0 else min(Fr(D), k-Fr((k-s)*(k-Ds), k-2*s*s-2*s))
        if lmax < s:
            st['skipped'] += 1; continue
        bmax = min(2*D-2*s, (2*(lmax-s)).__floor__())
        # (N5)/(N6): corners of [0,b*]x[s,l*] (bilinear), else every integer b at l in {s+b/2, l*}
        if all(UV(k, D, s, b, l) is None for b in (0, bmax) for l in (Fr(s), lmax)): continue
        st['perb'] += 1
        for b in range(0, bmax+1):
            for l in (s+Fr(b, 2), lmax):
                r = UV(k, D, s, b, l)
                if r: return (r, s, b)
    return 'OK'

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    st = {'skipped': 0, 'perb': 0, 'fallback': 0}
    bad = []
    for k in range(lo, hi+1):
        r = check(k, st)
        if r != 'OK': bad.append((k, r))
    print("range", lo, hi, "fails", len(bad), "skipped_(k,s)", st['skipped'],
          "perb_(k,s)", st['perb'], "N2_fallback_k", st['fallback'])
    print(bad[:30])
