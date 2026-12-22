"""v2 checks with E computed by the direct minimum (emin.two_E).
  A JMAX MPER : family A, J = 1..JMAX, first MPER odd m >= M(J): E == (3m^2-2m+3)/4 + 9J^2 + 2J
                (exact integers), 9J^2+2J+1/4 < R < 9J^2+2J+3/4, and for m = M(J)+1
                0.62 < R - 9J^2 - 2J < 0.66 (60-digit decimals).
  B MMAX      : family B, all odd m in [3, MMAX]: E == (3m^2-4m+1)/4 (exact) and
                kappa (R + 1/3) <= 13/54 + 1/(27m) - 1/(81m^2) + 2/(729m^3); prints m (R + 1/3) range.
  K K0 K1     : every k in [K0, K1] (K0 >= 108): kappa (R + 1/3) >= 13/54 - 1/(432(kappa-1)) - 1/(4(kappa+1));
                prints the smallest values of kappa (R + 1/3) and the value at k = 1007 if in range.
"""
import sys
from decimal import Decimal, getcontext
from emin import two_E
from family import cbrt_dec

getcontext().prec = 60
D = Decimal


def M(J):
    return 31 * J ** 3 + 60 * J * J + 43 * J + 12


def famA(JMAX, MPER):
    bad = rows = 0
    for J in range(1, JMAX + 1):
        m0 = M(J) + 1
        assert m0 % 2 == 1
        for i in range(MPER):
            m = m0 + 2 * i
            k = (m ** 3 + (2 * J + 1) ** 3) // 2
            twoE = two_E(k)[0]
            ok = 4 * twoE == 2 * (3 * m * m - 2 * m + 3) + 8 * (9 * J * J + 2 * J)
            kap = cbrt_dec(D(k) / 4)
            R = D(twoE) / 2 - 3 * kap * kap + kap
            base = 9 * J * J + 2 * J
            ok = ok and (base + D(1) / 4 < R < base + D(3) / 4)
            if i == 0:
                ok = ok and (D("0.62") < R - base < D("0.66"))
                if J <= 3 or J % 10 == 0:
                    print("A J=%d m=%d R-9J^2-2J=%s" % (J, m, format(R - base, ".6f")), flush=True)
            rows += 1
            bad += not ok
            if not ok:
                print("A FAIL J=%d m=%d" % (J, m), flush=True)
    print("family A exact: rows", rows, "failures", bad)
    return bad


def famB(MMAX):
    bad = rows = 0
    lo = hi = None
    for m in range(3, MMAX + 1, 2):
        k = (m * (m * m - m + 1) - 1) // 2
        twoE = two_E(k)[0]
        ok = 2 * twoE == 3 * m * m - 4 * m + 1
        kap = cbrt_dec(D(k) / 4)
        R = D(twoE) / 2 - 3 * kap * kap + kap
        v = kap * (R + D(1) / 3)
        bnd = D(13) / 54 + D(1) / (27 * m) - D(1) / (81 * m * m) + D(2) / (729 * m ** 3)
        ok = ok and v <= bnd
        mv = m * (R + D(1) / 3)
        lo = mv if lo is None or mv < lo else lo
        hi = mv if hi is None or mv > hi else hi
        rows += 1
        bad += not ok
        if not ok:
            print("B FAIL m=%d" % m, flush=True)
    print("family B exact: rows", rows, "failures", bad, "m(R+1/3) in [%s, %s]" % (format(lo, ".6f"), format(hi, ".6f")),
          "13/27 =", format(D(13) / 27, ".6f"))
    return bad


def kscan(K0, K1):
    assert K0 >= 108
    bad = 0
    worst = []
    for k in range(K0, K1 + 1):
        twoE = two_E(k)[0]
        kap = cbrt_dec(D(k) / 4)
        R = D(twoE) / 2 - 3 * kap * kap + kap
        v = kap * (R + D(1) / 3)
        if v < D(13) / 54 - 1 / (432 * (kap - 1)) - 1 / (4 * (kap + 1)):
            bad += 1
            print("K FAIL k=%d" % k, flush=True)
        if k == 1007:
            print("k=1007 kappa(R+1/3)=%s" % format(v, ".6f"), flush=True)
        worst.append((v, k))
        if len(worst) > 4000:
            worst.sort()
            worst = worst[:10]
    worst.sort()
    for v, k in worst[:10]:
        print("k=%d kappa(R+1/3)=%s" % (k, format(v, ".6f")))
    print("kscan range", K0, K1, "failures", bad, "13/54 =", format(D(13) / 54, ".6f"))
    return bad


if __name__ == "__main__":
    a = sys.argv
    if a[1] == "A":
        r = famA(int(a[2]), int(a[3]))
    elif a[1] == "B":
        r = famB(int(a[2]))
    else:
        r = kscan(int(a[2]), int(a[3]))
    sys.exit(1 if r else 0)
