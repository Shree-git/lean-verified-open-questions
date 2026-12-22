"""Scan k = K0 .. K1 and report the smallest values of R(k) = E(k) - 3 kappa^2 + kappa
(E from emin.two_E, the direct minimum), and whether R(k) < -1/3 ever occurs (exact test).
R(k) < -1/3  <=>  3 kappa^2 - kappa > E + 1/3  <=>  (with B = 3E + 1, 9 kappa^2 - 3 kappa > B)
kappa > (1 + sqrt(1 + 4B))/6 =: (1 + S)/6  <=>  54k > (1+S)^3 = 1 + 3(1+4B) + S(4 + 4B)... see code.
Usage: python -B minscan.py K0 K1
"""
import sys
from decimal import Decimal, getcontext

from emin import two_E
from family import R_dec

getcontext().prec = 50


def below_third(k, E):
    # 3x^2 - x > E + 1/3  <=>  9x^2 - 3x - B > 0 with B = 3E + 1  <=>  x > (3 + sqrt(9 + 36B))/18
    # = (1 + S)/6 with S = sqrt(1 + 4B).  x^3 = k/4, so  <=>  54k > (1+S)^3 = 4 + 12B + S(4 + 4B).
    B = 3 * E + 1
    L = 54 * k - 4 - 12 * B
    if L <= 0:
        return False
    return L * L > (1 + 4 * B) * (4 + 4 * B) ** 2


def main():
    K0, K1 = int(sys.argv[1]), int(sys.argv[2])
    worst = []
    nbelow = 0
    for k in range(K0, K1 + 1):
        twoE, _ = two_E(k)
        E = twoE // 2
        if below_third(k, E):
            nbelow += 1
            print("BELOW -1/3 at k =", k, "E =", E, flush=True)
        if k >= 8 and k % 1 == 0:
            Rv = R_dec(k, twoE)
            worst.append((Rv, k))
            if len(worst) > 4000:
                worst.sort()
                worst = worst[:10]
    worst.sort()
    for Rv, k in worst[:10]:
        print("k=%d R=%s" % (k, format(Rv, ".15f")))
    print("range", K0, K1, "count R < -1/3:", nbelow)


if __name__ == "__main__":
    main()
