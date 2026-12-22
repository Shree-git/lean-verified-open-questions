"""Independent cross-check of emin.two_E: for every s with s^2 <= (best so far) and every t in a
window of +-3 around the two odd e next to N/d (and t = 0), take the minimum of 2(s^2 + t) + |N - de|.
For fixed s the function of t is convex piecewise linear with breakpoint at e = N/d, so this
window contains its minimizer; s with s^2 > E cannot improve. Usage: python -B check_full.py JMAX MBMAX"""
import sys
from emin import two_E


def full(k):
    N = 2 * k + 1
    best = None
    s = 0
    while best is None or 2 * s * s <= best:
        d = 2 * s + 1
        t0 = (N // d - 1) // 2
        for t in set(max(0, t0 + i) for i in range(-3, 5)) | {0}:
            v = 2 * (s * s + t) + abs(N - d * (2 * t + 1))
            if best is None or v < best:
                best = v
        s += 1
    return best


def main():
    JMAX, MB = int(sys.argv[1]), int(sys.argv[2])
    bad = rows = 0
    for J in range(1, JMAX + 1):
        m0 = 31 * J ** 3 + 60 * J * J + 43 * J + 12
        m0 += (m0 % 2 == 0)
        for i in range(5):
            m = m0 + 2 * i
            k = (m ** 3 + (2 * J + 1) ** 3) // 2
            a, b = full(k), two_E(k)[0]
            rows += 1
            bad += a != b
    for m in range(3, MB + 1, 2):
        k = (m * (m * m - m + 1) - 1) // 2
        a, b = full(k), two_E(k)[0]
        rows += 1
        bad += a != b
    print("check_full rows", rows, "mismatches", bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
