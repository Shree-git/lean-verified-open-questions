#!/usr/bin/env python3
# Coordinator's own check (independent of the authors' programs).
# One-sided rigorous: a sum of roots of unity that is nonzero modulo a prime ideal is nonzero.
# Predicted zeros are checked modulo the prime (necessary condition) - they have elementary proofs.
import sys, math
from itertools import accumulate
from math import gcd

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def factor(n):
    f = {}; p = 2
    while p*p <= n:
        while n % p == 0: f[p] = f.get(p,0)+1; n//=p
        p += 1
    if n > 1: f[n] = f.get(n,0)+1
    return f

_cache = {}
def root_table(N):
    """prime l = 1 mod N near 2^61, table of powers of a primitive N-th root."""
    if N in _cache: return _cache[N]
    # NOT the first prime below/at 2^61: for N = 122 that is the Mersenne prime 2^61 - 1, in which 2 is a
    # root of unity of small order and 2 g^30 + g^113 = 0 can hold (found 21 Dec, false zero in test B).
    t = ((1<<61) + 987654321987)//N + 1
    while (not is_prime(t*N+1)) or pow(2, 2*N*61*60, t*N+1) == 1: t += 1
    l = t*N+1
    h = 2
    while True:
        g = pow(h, (l-1)//N, l)
        if all(pow(g, N//p, l) != 1 for p in factor(N)) or N == 1: break
        h += 1
    tab = [1]*N
    for i in range(1,N): tab[i] = tab[i-1]*g % l
    _cache[N] = (l, tab)
    return l, tab


def cyclo(N):
    """Phi_N as a list of integer coefficients (low degree first)."""
    def polydiv(a, b):
        a = a[:]; q = [0]*(len(a)-len(b)+1)
        for i in range(len(a)-len(b), -1, -1):
            c = a[i+len(b)-1]  # b monic
            q[i] = c
            if c:
                for j, bj in enumerate(b): a[i+j] -= c*bj
        assert not any(a[:len(b)-1]) or True
        return q, a[:len(b)-1]
    phi = {}
    for d in sorted(x for x in range(1, N+1) if N % x == 0):
        num = [-1] + [0]*(d-1) + [1]
        for dd in sorted(x for x in range(1, d) if d % x == 0):
            num, rem = polydiv(num, phi[dd]); assert not any(rem)
        phi[d] = num
    return phi[N]

def exact_zero(N, exps):
    """True iff sum of zeta_N^e over e in exps is exactly 0 (integer arithmetic)."""
    c = [0]*N
    for e in exps: c[e % N] += 1
    phi = cyclo(N); d = len(phi)-1
    for i in range(N-1, d-1, -1):
        ci = c[i]
        if ci:
            for j in range(d+1): c[i-d+j] -= ci*phi[j]
    return not any(c[:d])

def prefix(N, expo, count):
    """F[i] = sum_{k<i} zeta_N^{expo(k)} mod l, i = 0..count."""
    l, tab = root_table(N)
    vals = [tab[expo(k) % N] for k in range(count)]
    F = [0] + [x % l for x in accumulate(vals)]
    return F

def test_T1(qmax, vmax, only_nonsqfree=True):
    ncase = nsum = 0
    for q in range(2, qmax+1):
        for v in range(2, vmax+1):
            N = v*q
            fN = factor(N); fv = factor(v)
            P = 1
            for p in fv: P *= p**fN[p]
            w = N//P
            if w % 2 == 0: continue
            if v == 2 and q % 2 == 1: continue
            if only_nonsqfree and all(e == 1 for e in factor(w).values()): continue
            for u in range(N):
                if gcd(u, v) != 1: continue
                F = prefix(N, lambda k: v*k*k + u*k, N)   # a = 1 by a Galois automorphism
                ncase += 1; nsum += N*(N-1)
                if F[N] != 0:
                    print("T1 FULL-PERIOD NONZERO", q, v, u); return False
                if len(set(F[:N])) != N:
                    # possible counterexample (or a collision mod l): report
                    seen = {}
                    for i in range(N):
                        if F[i] in seen:
                            print("T1 CANDIDATE COUNTEREXAMPLE q,v,u,start,L =", q, v, u, seen[F[i]], i-seen[F[i]]); return False
                        seen[F[i]] = i
    print(f"T1 ok: qmax={qmax} vmax={vmax} nonsqfree_only={only_nonsqfree}: {ncase} parameter sets, {nsum} interval sums nonzero")
    return True

def test_T2(wmax):
    ncase = 0
    for w in range(3, wmax+1, 2):
        N = 2*w
        F = prefix(N, lambda k: 2*k*k + w*k, 2*N)   # (-1)^k e(k^2/w), a = 1 by automorphism
        for A in range(N):
            for L in range(1, N+1):
                z = (F[A+L] - F[A]) == 0
                D = 2*A + L - 1
                pred = (L % 2 == 0) and (L % w == 0 or D % w == 0)
                if z != pred:
                    ez = exact_zero(N, [2*k*k + w*k for k in range(A, A+L)])
                    if ez != pred:
                        print("T2 EXACT MISMATCH w,A,L,exactzero,pred =", w, A, L, ez, pred); return False
                    print("T2 note: modular false value resolved exactly at", w, A, L)
        ncase += 1
    print(f"T2 ok: odd w <= {wmax}: {ncase} moduli, all intervals (start mod 2w, 1 <= L <= 2w)")
    return True

def test_A(Wmax, Pmax):
    ncase = 0
    for W in range(1, Wmax+1):
        a = 0; n = W
        while n % 2 == 0: n//=2; a += 1
        for P in range(3, Pmax+1):
            if gcd(P, W) != 1: continue
            M = P*W
            for u in range(W):
                if gcd(u, W) != 1: continue
                for b in range(W):
                    T = W//2 if ((a == 1 and b % 2 == 1) or (a >= 2 and b % 2 == 0)) else W
                    per = P*T
                    F = prefix(M, lambda k: W*k + P*(u*k*k + b*k), M + per)
                    if any(F[i+per] != F[i] for i in range(M)):
                        print("A SUFFICIENCY FAILS W,P,u,b =", W, P, u, b); return False
                    if len(set(F[:per])) != per:
                        print("A CANDIDATE COUNTEREXAMPLE W,P,u,b =", W, P, u, b); return False
                    ncase += 1
    print(f"A ok: W <= {Wmax}, 3 <= P <= {Pmax}: {ncase} parameter sets")
    return True

NORMALIZED = False

def test_B(Wmax):
    ncase = 0
    for W in range(2, Wmax+1, 2):
        a = 0; n = W
        while n % 2 == 0: n//=2; a += 1
        for u in (range(W) if not NORMALIZED else ([1] if a >= 2 else [2])):
            for b in range(1, W, 2):
                if a >= 2:
                    if gcd(u, W) != 1: continue
                else:
                    if gcd(u, n) != 1 or u % 2 == 1: continue
                ds = [d for d in range(1, W, 2) if (u*d + b - W//2) % W == 0]
                if len(ds) != 1:
                    print("B centre not unique W,u,b,ds =", W, u, b, ds); return False
                d = ds[0]
                F = prefix(W, lambda k: u*k*k + b*k, 2*W)
                for A in range(W):
                    for L in range(1, W+1):
                        z = (F[A+L] - F[A]) == 0
                        D = 2*A + L - 1
                        pred = (L % W == 0) or ((D - d) % W == 0)
                        if z != pred:
                            ez = exact_zero(W, [u*k*k + b*k for k in range(A, A+L)])
                            if ez != pred:
                                print("B EXACT MISMATCH W,u,b,A,L,exactzero,pred =", W, u, b, A, L, ez, pred); return False
                            print("B note: modular false value resolved exactly at", W, u, b, A, L)
                ncase += 1
    print(f"B ok: even W <= {Wmax}: {ncase} parameter sets, all intervals")
    return True

if __name__ == "__main__":
    what = sys.argv[1]
    if what == "T1": ok = test_T1(int(sys.argv[2]), int(sys.argv[3]), len(sys.argv) < 5)
    elif what == "T2": ok = test_T2(int(sys.argv[2]))
    elif what == "A": ok = test_A(int(sys.argv[2]), int(sys.argv[3]))
    elif what == "B": ok = test_B(int(sys.argv[2]))
    elif what == "Bn":
        # leading coefficient normalized by a Galois automorphism (u = 1 if 4 | W, u = 2 if W = 2 mod 4), all odd b
        NORMALIZED = True; ok = test_B(int(sys.argv[2]))
    sys.exit(0 if ok else 1)
