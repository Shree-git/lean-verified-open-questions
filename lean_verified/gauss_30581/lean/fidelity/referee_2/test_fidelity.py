import math
from sympy import cyclotomic_poly, Poly, Symbol

X = Symbol('X')

def exact_cyclo_zero(N, exp_counts):
    """Exact check whether sum_{r} exp_counts[r] * zeta_N^r == 0 using Phi_N(X)."""
    if not exp_counts:
        return True
    coeffs = [0] * N
    for r, c in exp_counts.items():
        coeffs[r % N] += c
    if all(c == 0 for c in coeffs):
        return True
    # Build polynomial sum coeffs[r] X^r and reduce mod Phi_N(X)
    p = Poly(list(reversed(coeffs)), X)
    phi = Poly(cyclotomic_poly(N, X), X)
    rem = p.rem(phi)
    return rem.is_zero

def test_conj_9_1(a, q, u, v, w, k0, L):
    # Verify Lean hypotheses
    assert a > 0 and q > 0 and math.gcd(a, q) == 1
    assert v >= 2 and math.gcd(abs(u), v) == 1
    assert q % w == 0 and math.gcd(w, v) == 1 and (w % 2 == 1)
    assert not (v == 2 and q % 2 == 1)
    # Check hrest: every prime of q//w divides v
    rem = q // w
    p = 2
    while p * p <= rem:
        if rem % p == 0:
            assert v % p == 0
            while rem % p == 0:
                rem //= p
        p += 1
    if rem > 1:
        assert v % rem == 0

    N = v * q
    counts = {}
    for k in range(k0, k0 + L):
        r = (a * v * k * k + u * k) % N
        counts[r] = counts.get(r, 0) + 1
    actual = exact_cyclo_zero(N, counts)
    lean_rhs = (L % (v * q) == 0)
    assert actual == lean_rhs, f"MISMATCH conj_9_1: actual={actual} rhs={lean_rhs}"
    return actual, lean_rhs

def test_conj_9_2(w, a, k0, L):
    assert w % 2 == 1 and math.gcd(abs(a), w) == 1
    N = 2 * w
    counts = {}
    for k in range(k0, k0 + L):
        # e(a k^2 / w) * (-1)^k = e((2 a k^2 + w k) / (2 w))
        r = (2 * a * k * k + w * k) % N
        counts[r] = counts.get(r, 0) + 1
    actual = exact_cyclo_zero(N, counts)
    D = 2 * k0 + L - 1
    lean_rhs = (L % 2 == 0) and ((L % w == 0) or (D % w == 0))
    assert actual == lean_rhs, f"MISMATCH conj_9_2: actual={actual} rhs={lean_rhs}"
    return actual, lean_rhs

def test_assertion_A(s, n, u, b, P, theta_exp, k0, L):
    W = (2 ** s) * n
    assert n % 2 == 1 and math.gcd(abs(u), W) == 1
    assert P >= 3 and math.gcd(P, W) == 1 and math.gcd(theta_exp, P) == 1
    period = W // 2 if ((s == 1 and b % 2 == 1) or (s >= 2 and b % 2 == 0)) else W
    N = P * W
    counts = {}
    for k in range(k0, k0 + L):
        r = (W * theta_exp * k + P * (u * k * k + b * k)) % N
        counts[r] = counts.get(r, 0) + 1
    actual = exact_cyclo_zero(N, counts)
    lean_rhs = (L % (P * period) == 0)
    assert actual == lean_rhs, f"MISMATCH assertion_A: actual={actual} rhs={lean_rhs}"
    return actual, lean_rhs

def test_assertion_B(s, n, u, b, d, k0, L):
    W = (2 ** s) * n
    assert n % 2 == 1
    b1 = (s >= 2 and math.gcd(abs(u), W) == 1 and b % 2 == 1)
    b2 = (s == 1 and math.gcd(abs(u), n) == 1 and u % 2 == 0 and b % 2 == 1)
    assert b1 or b2
    assert d % 2 == 1 and (u * d + b - W // 2) % W == 0
    counts = {}
    for k in range(k0, k0 + L):
        r = (u * k * k + b * k) % W
        counts[r] = counts.get(r, 0) + 1
    actual = exact_cyclo_zero(W, counts)
    D = 2 * k0 + L - 1
    lean_rhs = (L % W == 0) or ((D - d) % W == 0)
    assert actual == lean_rhs, f"MISMATCH assertion_B: actual={actual} rhs={lean_rhs}"
    return actual, lean_rhs

tests = [
    ("conjecture_9_1 (w=9, L=0 empty)",        lambda: test_conj_9_1(1, 9, -1, 4, 9, -5, 0)),
    ("conjecture_9_1 (w=9, L=1 singleton)",    lambda: test_conj_9_1(1, 9, 1, 4, 9, -3, 1)),
    ("conjecture_9_1 (w=9, L=36=vq vanish)",   lambda: test_conj_9_1(2, 9, -3, 4, 9, -7, 36)),
    ("conjecture_9_1 (q=18, v=2, w=9, L=18)",  lambda: test_conj_9_1(5, 18, 1, 2, 9, 0, 18)),
    ("conjecture_9_2 (w=9, D=9 vanish)",       lambda: test_conj_9_2(9, -2, 3, 4)),   # D=2*3+4-1=9, L=4 even
    ("conjecture_9_2 (w=9, L=6, D=11 nonvan)", lambda: test_conj_9_2(9, 1, 3, 6)),    # D=11
    ("assertion_A (W=9, P=4, L=36 vanish)",    lambda: test_assertion_A(0, 9, 1, 2, 4, 1, -4, 36)),
    ("assertion_A (W=9, P=4, L=12 nonvan)",    lambda: test_assertion_A(0, 9, 1, 0, 4, 1, 0, 12)),
    ("assertion_A (W=1, P=3, L=3 vanish)",     lambda: test_assertion_A(0, 1, 1, 0, 3, 1, -2, 3)),
    ("assertion_B (W=18, s=1, D=d vanish)",    lambda: test_assertion_B(1, 9, 2, 1, 13, 5, 4)),  # 2*13+1-9=18, D=2*5+4-1=13=d
    ("assertion_B (W=36, s=2, D=d=17 vanish)", lambda: test_assertion_B(2, 9, 1, 1, 17, 0, 18)), # 1*17+1-18=0, D=17=d
    ("assertion_B (W=36, s=2, L=10 nonvan)",   lambda: test_assertion_B(2, 9, 1, 1, 17, 0, 10)), # D=9!=17
]

print(f"{'Test case':<42s} | {'Exact zero?':<11s} | {'Lean RHS':<8s} | Status")
print("-" * 76)
for name, fn in tests:
    actual, rhs = fn()
    print(f"{name:<42s} | {str(actual):<11s} | {str(rhs):<8s} | MATCH")
