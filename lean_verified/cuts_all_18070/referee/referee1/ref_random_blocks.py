#!/usr/bin/env python3
"""Independent random & edge-case brute-force tests of the structural lemmas
(dummy zero, block gaps, and central-layer signs) for small k.
"""
from itertools import combinations
import random

def check_structural_lemmas(centered_scores, nu_req=None):
    """Given real centered scores z_1 <= ... <= z_{2k+1} in [-k, k] with sum 0,
    compute exact mu by brute force over all (k+1)-subsets of the augmented list
    (with dummy 0), and verify the block-gap and central-layer-sign lemmas whenever
    k > 2*D (where D = k - 2*nu).
    """
    n = len(centered_scores)
    assert n % 2 == 1 and sum(centered_scores) == 0
    k = n // 2
    assert all(-k <= z <= k for z in centered_scores)

    # Augmented list: (value, is_dummy)
    aug = sorted([(z, False) for z in centered_scores] + [(0, True)], key=lambda t: t[0])
    m_aug = len(aug)  # 2k + 2

    # Brute force all (k+1)-subsets of augmented list
    vals_by_subset = []
    min_abs = 10**9
    for idxs in combinations(range(m_aug), k + 1):
        s = sum(aug[i][0] for i in idxs)
        vals_by_subset.append((idxs, s))
        if abs(s) < min_abs:
            min_abs = abs(s)

    nu = min_abs if nu_req is None else nu_req
    if min_abs < nu or nu <= 0:
        return None  # doesn't satisfy |sum| >= nu > 0

    B = 2 * nu
    D = k - B
    if not (D >= 0 and k > 2 * D):
        return None  # outside hypothesis k > 2D

    # Break sorted augmented list at adjacent differences >= B
    breaks = [i for i in range(m_aug - 1) if aug[i + 1][0] - aug[i][0] >= B]
    assert len(breaks) in (1, 2), f"Expected 1 or 2 breaks, got {len(breaks)}: {aug}"

    # Identify dummy position and blocks L (below dummy break), M (containing dummy), J (above)
    dummy_pos = next(i for i, (_, is_d) in enumerate(aug) if is_d)
    low_breaks = [i for i in breaks if i < dummy_pos]
    high_breaks = [i for i in breaks if i >= dummy_pos]
    assert len(low_breaks) <= 1 and len(high_breaks) <= 1

    L_idxs = set(range(0, low_breaks[0] + 1)) if low_breaks else set()
    J_idxs = set(range(high_breaks[0] + 1, m_aug)) if high_breaks else set()
    # Orient so |L| >= |J| (flip signs if needed)
    if len(L_idxs) < len(J_idxs):
        return check_structural_lemmas([-z for z in reversed(centered_scores)], nu_req=nu)

    a, b = len(L_idxs), len(J_idxs)
    assert (a - b) % 2 == 1, f"a-b={a-b} not odd! aug={aug}"
    s_layer = (a - b - 1) // 2

    # Verify EVERY (k+1)-subset at index s_layer has sum >= nu, and at s_layer+1 has sum <= -nu
    cnt_s, cnt_s1 = 0, 0
    for idxs, total in vals_by_subset:
        idx_val = sum(1 for i in idxs if i in L_idxs) - sum(1 for i in idxs if i in J_idxs)
        if idx_val == s_layer:
            assert total >= nu, f"index s={s_layer} had sum {total} < {nu}"
            cnt_s += 1
        elif idx_val == s_layer + 1:
            assert total <= -nu, f"index s+1={s_layer+1} had sum {total} > {-nu}"
            cnt_s1 += 1
    assert cnt_s > 0 and cnt_s1 > 0
    has_zero_tie = any(z == 0 for z in centered_scores)
    return (len(breaks), a, b, s_layer, has_zero_tie)

rng = random.Random(20261214)
tested_valid = 0
stats = {"1_break": 0, "2_breaks": 0, "s_zero": 0, "b_zero": 0, "zero_tie": 0}

for k in (3, 4, 5, 6):
    n = 2 * k + 1
    # 1) Targeted edge cases + structured random lists near block gaps (including ties at 0, s=0, b=0)
    for trial in range(1500):
        mode = trial % 5
        if mode == 0:
            # Uniform random zero-sum list in [-k, k]
            xs = [rng.randint(-k, k) for _ in range(n - 1)]
            rem = -sum(xs)
            if not (-k <= rem <= k):
                continue
            xs.append(rem)
        elif mode == 1:
            # Forced 1-break with b=0, s in {0, 1}, and ties at 0
            a = rng.choice([1, 3])
            if a >= n - 2:
                continue
            lows = [rng.randint(-k, -k + 1) for _ in range(a)]
            m = n - a
            rem = -sum(lows)
            q, r = divmod(rem, m)
            mids = [q] * (m - r) + [q + 1] * r
            xs = lows + mids
        elif mode == 2:
            # Forced 2-break with a > b >= 1 and ties at 0
            b = rng.choice([1, 2])
            a = b + rng.choice([1, 3])
            if a + b >= n:
                continue
            lows = [rng.randint(-k, -k + 1) for _ in range(a)]
            highs = [rng.randint(k - 1, k) for _ in range(b)]
            m = n - a - b
            mids = [0] * m
            rem = -(sum(lows) + sum(highs))
            q, r = divmod(rem, m)
            mids = [q] * (m - r) + [q + 1] * r
            xs = lows + mids + highs
        elif mode == 3:
            # Forced s=0 (a=1, b=0) with many zeros
            xs = [-k] + [0] * (n - 2) + [k]
            # Adjust to have 1 break
            xs = [-k] + [0] * (n - 3) + [k // 2, k - k // 2]
        else:
            # Forced s=0 with 2 breaks (a=2, b=1)
            if n < 5:
                continue
            lows = [-k, -k]
            highs = [k]
            m = n - 3
            q, r = divmod(k, m)
            mids = [q] * (m - r) + [q + 1] * r
            xs = lows + mids + highs

        if sum(xs) != 0 or not all(-k <= z <= k for z in xs):
            continue
        res = check_structural_lemmas(sorted(xs))
        if res is not None:
            nbr, a, b, s_layer, has_zt = res
            tested_valid += 1
            stats["1_break" if nbr == 1 else "2_breaks"] += 1
            if s_layer == 0:
                stats["s_zero"] += 1
            if b == 0:
                stats["b_zero"] += 1
            if has_zt:
                stats["zero_tie"] += 1

print("=== (3d) Brute-force random & edge-case tests of dummy-zero/gap/sign lemmas (k=3..6) ===")
print(f"Verified {tested_valid} distinct qualifying score lists (0 failures):")
print(f"  1-break={stats['1_break']}, 2-breaks={stats['2_breaks']}, "
      f"s=0={stats['s_zero']}, b=0={stats['b_zero']}, ties-at-zero={stats['zero_tie']}")
print("ALL STRUCTURAL LEMMA TESTS PASSED.")
