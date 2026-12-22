"""Check the families of STATEMENT.md with E computed by emin.two_E (direct minimum).

Family A (Theorem 1): J >= 1, m odd, m >= M(J) = 31J^3 + 60J^2 + 43J + 12, k = (m^3 + (2J+1)^3)/2.
  Claim checked: E(k) >= 3 kappa^2 - kappa + 6J^2 + 3J, kappa = (k/4)^(1/3), by an exact
  integer test (no floating point), and R(k) is printed to 12 decimal places.
Family B (Theorem 2(ii)): m odd >= 3, k = (m(m^2 - m + 1) - 1)/2; R(k) printed (tends to -1/3),
  and both proved bounds -1/3 - 1/(18 kappa + 6) <= R(k) <= -1/3 + 13/(18 m) are checked (60 digits).
Usage: python -B family.py A JMAX MPER | python -B family.py B MMAX STEP
"""
import sys
from decimal import Decimal, getcontext

from emin import two_E

getcontext().prec = 60


def cbrt_dec(x):
    x = Decimal(x)
    y = Decimal(float(x) ** (1.0 / 3.0))
    for _ in range(200):
        y2 = y - (y * y * y - x) / (3 * y * y)
        if abs(y2 - y) < Decimal(10) ** -55:
            y = y2
            break
        y = y2
    return y


def R_dec(k, twoE):
    kap = cbrt_dec(Decimal(k) / 4)
    return Decimal(twoE) / 2 - 3 * kap * kap + kap


def exact_ge(k, A):
    """Exact test of A >= 3 kappa^2 - kappa with kappa^3 = k/4 (A an integer or half-integer
    given as 2A = A2). Here A is an integer.
    3x^2 - x <= A  <=>  x <= (1 + S)/6, S = sqrt(1 + 12A) (for A >= 0, x > 0)
    <=> 54k <= (1+S)^3 = 4 + 36A + S(4 + 12A)."""
    if A < 0:
        return False
    L = 54 * k - 4 - 36 * A
    if L <= 0:
        return True
    return L * L <= (1 + 12 * A) * (4 + 12 * A) ** 2


def famA(JMAX, MPER):
    bad = 0
    rows = 0
    for J in range(1, JMAX + 1):
        m0 = 31 * J ** 3 + 60 * J * J + 43 * J + 12
        if m0 % 2 == 0:
            m0 += 1
        for i in range(MPER):
            m = m0 + 2 * i
            r = (2 * J + 1) ** 3
            k = (m ** 3 + r) // 2
            assert 2 * k == m ** 3 + r
            twoE, arg = two_E(k)
            assert twoE % 2 == 0
            E = twoE // 2
            ok = exact_ge(k, E - 6 * J * J - 3 * J)
            Rv = R_dec(k, twoE)
            if not ok:
                bad += 1
            rows += 1
            if i == 0 or not ok:
                print("A J=%d m=%d k=%d E=%d argmin_s=%s R=%s bound=%d ok=%s"
                      % (J, m, k, E, arg, format(Rv, ".12f"), 6 * J * J + 3 * J, ok), flush=True)
    print("family A: rows", rows, "failures", bad)
    return bad


def famB(MMAX, STEP):
    mn = None
    bad = 0
    for m in range(3, MMAX + 1, 2 * STEP):
        N = m * (m * m - m + 1)
        k = (N - 1) // 2
        twoE, arg = two_E(k)
        Rv = R_dec(k, twoE)
        mn = Rv if mn is None or Rv < mn else mn
        kap = cbrt_dec(Decimal(k) / 4)
        third = Decimal(1) / 3
        if not (-third - 1 / (18 * kap + 6) <= Rv <= -third + Decimal(13) / (18 * m)):
            bad += 1
            print("B BOUND FAILS m=%d" % m, flush=True)
        if m < 40 or (m - 3) % (2 * STEP * 50) == 0:
            print("B m=%d k=%d E=%d R=%s R+1/3=%s" % (m, k, twoE // 2, format(Rv, ".15f"),
                  format(Rv + Decimal(1) / 3, ".3e")), flush=True)
    print("family B: min R", format(mn, ".15f"), "bound failures", bad)
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "A":
        sys.exit(1 if famA(int(sys.argv[2]), int(sys.argv[3])) else 0)
    else:
        sys.exit(famB(int(sys.argv[2]), int(sys.argv[3])))
