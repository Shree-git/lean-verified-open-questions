# Evaluate both sides of the four Challenge.lean inequalities (own code; exact E by direct minimum).
import math, mpmath as mp
mp.mp.dps = 50
def E(k):  # direct minimum over s, t with s^2 <= k, t <= k (cost >= s^2 and >= t, and E <= k)
    return min(s*s + t + abs(k - 2*s*t - s - t) for s in range(math.isqrt(k) + 1) for t in range(k + 1)) if k <= 3000 else \
           min(min(s*s + t + abs(k - 2*s*t - s - t) for t in ((k - s)//(2*s+1), (k - s)//(2*s+1) + 1)) for s in range(math.isqrt(k) + 1))
P_brute = {3: 1, 5: 3, 7: 6, 21: 52}   # brute-force P(n) values recorded in the earlier packet (pn21.out)
def kap(k): return (mp.mpf(k)/4)**(mp.mpf(1)/3)
def four(k):
    n = mp.mpf(2*k + 1); m1 = mp.mpf(2*k)
    return n**2/8 - n/4 + mp.mpf(1)/8 + mp.mpf(3)/8*m1**(mp.mpf(2)/3) - mp.mpf(1)/4*m1**(mp.mpf(1)/3)
for k in (1, 2, 3, 10, 131072, 131073, 500000):
    e = E(k); K = kap(k); n = 2*k + 1; P2 = k*k + e  # 2P(n) = k^2 + E(k) (proved exact formula)
    assert P2 % 2 == 0; P = P2 // 2
    if n in P_brute: assert P_brute[n] == P
    lo_E = 3*K**2 - K - mp.mpf(1)/3
    line = "k=%d n=%d E=%d P=%d | E_gt slack E-(3k^2-k-1/3)=%.6f | P_lower slack P-(four-1/6)=%.6f" % (
        k, n, e, P, float(e - lo_E), float(P - (four(k) - mp.mpf(1)/6)))
    if n >= 64**3:
        up_E = 3*K**2 - K + 268*mp.mpf(n)**(mp.mpf(1)/4)
        up_P = four(k) + 134*mp.mpf(n)**(mp.mpf(1)/4)
        line += " | E_le slack=%.3f (R=%.4f, 268 n^(1/4)=%.2f) | P_upper slack=%.3f" % (
            float(up_E - e), float(e - 3*K**2 + K), float(268*mp.mpf(n)**0.25), float(up_P - P))
    assert abs((P - four(k)) - (e - 3*K**2 + K)/2) < mp.mpf(10)**-30   # P - fourTerms = R/2 exactly
    print(line)
