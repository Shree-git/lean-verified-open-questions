# Independent checks of the intermediate (combinatorial) lemmas in the proof of B.
# All tests are exact integer tests except T5 (an analytic inequality, checked in floating point with a reported margin).
import sys, math
from math import gcd
def crt(res, mods):
    x, M = 0, 1
    for r, m in zip(res, mods):
        # solve x = r mod m
        t = ((r - x) * pow(M, -1, m)) % m if m > 1 else 0
        x += M * t; M *= m
    return x % M
def factor(n):
    f = {}; p = 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

# T1: box lemma (7). N=p^e, l=2jh, B = 1_[0,l-1] - 1_[0,l-1](.+N) on Z/2N.
def box_lemma(p, e):
    N = p**e; h = N // p; Z = 2 * N; bad = 0; cnt = 0; alt2 = 0
    for j in range(1, p):
        l = 2 * j * h
        box = [1 if t < l else 0 for t in range(Z)]
        B = [box[t] - box[(t + N) % Z] for t in range(Z)]
        for u in range(Z):
            for v in range(Z):
                if (u + v) % 2 == 0: continue
                C = (l - 1 - u - v) % Z  # even
                assert C % 2 == 0
                c = (C // 2) % p
                U = [B[t] - B[(t + u) % Z] - B[(t + v) % Z] + B[(t + u + v) % Z] for t in range(Z)]
                if e == 1: ok = all(x == 0 for x in U)
                else: ok = all(U[t] == 0 for t in range(Z) if t % p != c)
                if not ok: continue
                cnt += 1
                a0, b0 = (u, v) if u % 2 == 0 else (v, u)
                concl = (a0 % Z == 0) or (e >= 2 and a0 % p == 0 and (b0 % Z in (1, Z - 1)))
                if concl and a0 % Z != 0: alt2 += 1
                if not concl:
                    bad += 1
                    if bad <= 5: print("  BOX LEMMA FAIL p=%d e=%d j=%d u=%d v=%d" % (p, e, j, u, v))
    print("T1 box lemma (7): p=%d e=%d N=%d hypotheses_met=%d second_alternative=%d failures=%d" % (p, e, N, cnt, alt2, bad))
    return bad

# Common: counts G on Z/W for interval [0, L-1] (L < W), B0, F, sigma maps.
def setup(W, L, delta):
    G = [0] * W
    for k in range(L): G[k % W] += 1
    H2 = W // 2
    B0 = [G[k] - G[(k + H2) % W] for k in range(W)]
    F = [B0[k] - B0[(k + delta) % W] for k in range(W)]
    return G, B0, F

# T2: one-prime core. If (3) holds on the allowed classes then W | delta (with W/p | L, 0<L<W).
def one_prime(M, p, e):
    N = p**e; m = 2 * M; W = m * N; bad = 0; met = 0
    for j in range(1, p):
        L = j * W // p
        for delta in range(0, W, 2):
            d = (L - 1 - delta) % W  # A = 0, D = L-1, d odd
            G, B0, F = setup(W, L, delta)
            sig = [crt([(d - k) % N, k % m], [N, m]) for k in range(W)]
            ok = True
            for k in range(W):
                if e >= 2 and (2 * k - d) % p == 0: continue
                if F[k] + F[sig[k]] != 0: ok = False; break
            if ok:
                met += 1
                if delta % W != 0:
                    bad += 1
                    if bad <= 5: print("  ONE-PRIME FAIL M=%d p=%d e=%d L=%d delta=%d" % (M, p, e, L, delta))
    print("T2 one-prime core: W=%d (M=%d, N=%d^%d) relation(3)_holds=%d nontrivial=%d" % (W, M, p, e, met, bad))
    return bad

# T3/T4: two-prime core. W = 2M p^e r^f, W/p | L, W/r | delta, neither multiple of W.
def two_prime(M, p, e, r, f):
    Np, Nr = p**e, r**f; N = Np * Nr; m = 2 * M; W = m * N; mods = [Np, Nr, m]
    bad_all = 0; bad_prog = 0; met_all = 0; checks = 0
    H = W // (2 * p * r); n0 = N // (p * r); Bs = 2 * p * r
    for jl in range(1, p):
        L = jl * W // p
        for jd in range(0, r):
            delta = jd * W // r
            d = (L - 1 - delta) % W
            G, B0, F = setup(W, L, delta)
            def sp(k): return crt([(d - k) % Np, k % Nr, k % m], mods)
            def sr(k): return crt([k % Np, (d - k) % Nr, k % m], mods)
            def spr(k): return crt([(d - k) % Np, (d - k) % Nr, k % m], mods)
            K = [F[k] + F[sp(k)] + F[sr(k)] + F[spr(k)] for k in range(W)]
            def allowed(k):
                x = 2 * k - d
                return (e == 1 or x % p != 0) and (f == 1 or x % r != 0)
            inv_all = all(K[k] == K[(k + W // r) % W] for k in range(W) if allowed(k))
            if jd == 0:
                # W | delta: B holds (centre or length alternative); invariance is allowed here
                continue
            if inv_all:
                met_all += 1; bad_all += 1
                print("  TWO-PRIME: K invariant on all allowed classes W=%d L=%d delta=%d" % (W, L, delta))
            # explicit progression of the proof
            if M == 1: i, ip = 0, n0 - 1; s0 = None
            else:
                s0 = 3 if (M % (p * r)) in (1, p * r - 1) else 1
                tot = (M + s0) * n0 - 1; dif = 0 if n0 == 1 else M
                i, ip = (tot + dif) // 2, (tot - dif) // 2
            assert 0 <= i < H and 0 <= ip < H and (i - ip) % M == 0 and (i + ip + 1) % n0 == 0
            ks = [(i + H * t) % W for t in range(Bs)]
            assert all(allowed(k) for k in ks), "explicit progression not allowed"
            # C_i from sigma_p sigma_r: spr(i + H t) = ip + H (C - t)
            img = spr(i)
            C = None
            for cc in range(Bs):
                if (ip + H * cc) % W == img: C = cc
            assert C is not None
            for t in range(Bs): assert spr((i + H * t) % W) == (ip + H * (C - t)) % W
            l = L // H; v = delta // H
            z = (l - 1 - C - v) % Bs
            Ft = [F[(i + H * t) % W] for t in range(Bs)]
            # identity (4): (F + F o spr)(t) = F(t) - F(t + z), with F on every progression the same function of t
            Fip = [F[(ip + H * t) % W] for t in range(Bs)]
            assert Ft == Fip
            for t in range(Bs):
                assert F[ks[t]] + F[spr(ks[t])] == Ft[t] - Ft[(t + z) % Bs]
            assert (M * z - ((i + ip + 1) // n0 - M)) % (p * r) == 0
            if z % Bs in (0, 1, Bs - 1):
                print("  explicit z in {0,+-1}: W=%d L=%d delta=%d z=%d" % (W, L, delta, z)); bad_prog += 1
            # K restricted to this progression must fail to be 2p-step invariant
            Kt = [K[k] for k in ks]
            if all(Kt[t] == Kt[(t + 2 * p) % Bs] for t in range(Bs)):
                bad_prog += 1; print("  explicit progression invariant: W=%d L=%d delta=%d" % (W, L, delta))
            checks += 1
    print("T3/T4 two-prime core: W=%d (M=%d, %d^%d * %d^%d) configs=%d K_invariant_all=%d explicit_progression_failures=%d" % (W, M, p, e, r, f, checks, met_all, bad_prog))
    return bad_all + bad_prog

# T5: Fourier maximum claim: for z not in {0,+-1} mod B, g_z(s)=|sin(pi s z/B)/sin(pi s/B)| over units s has unique max at s=+-1.
def fourier_max(B):
    units = [s for s in range(1, B) if gcd(s, B) == 1]
    worst = 1e9; bad = 0
    for z in range(2, B - 1):
        g = {s: abs(math.sin(math.pi * s * z / B) / math.sin(math.pi * s / B)) for s in units}
        top = g[1]
        other = max(g[s] for s in units if s not in (1, B - 1))
        worst = min(worst, top - other)
        if not top > other: bad += 1
    print("T5 Fourier max: B*=%d min(g(1)-max_other)=%.6g failures=%d" % (B, worst, bad))
    return bad

tot = 0
which = sys.argv[1] if len(sys.argv) > 1 else "all"
if which in ("all", "box"):
    for (p, e) in [(3, 1), (5, 1), (7, 1), (3, 2), (5, 2), (3, 3), (7, 2)]:
        tot += box_lemma(p, e)
if which in ("all", "one"):
    for (M, p, e) in [(1, 3, 1), (1, 3, 2), (1, 5, 2), (2, 3, 2), (2, 5, 2), (4, 3, 2), (4, 3, 3), (8, 3, 2), (2, 7, 2), (1, 7, 1), (4, 5, 1), (2, 3, 3), (16, 3, 2)]:
        tot += one_prime(M, p, e)
if which in ("all", "two"):
    for (M, p, e, r, f) in [(1, 3, 1, 5, 1), (2, 3, 1, 5, 1), (4, 3, 1, 5, 1), (1, 3, 2, 5, 1), (1, 3, 1, 5, 2), (2, 3, 2, 5, 1), (1, 3, 2, 5, 2), (2, 3, 2, 5, 2), (1, 3, 1, 7, 1), (1, 5, 1, 7, 1), (8, 3, 1, 5, 1), (16, 3, 1, 5, 1), (16, 3, 1, 7, 1), (2, 3, 3, 5, 1), (4, 3, 2, 5, 1), (32, 3, 1, 11, 1), (1, 3, 2, 7, 1)]:
        tot += two_prime(M, p, e, r, f)
if which in ("all", "max"):
    for (p, r) in [(3, 5), (3, 7), (5, 7), (3, 11), (3, 13), (5, 11), (7, 11), (3, 17), (5, 13), (7, 13), (11, 13)]:
        tot += fourier_max(2 * p * r)
print("TOTAL failures", tot)
