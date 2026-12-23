#!/usr/bin/env python3
"""Independent exact-rational (fractions.Fraction) verification suite for
CausalSensitivityBounds.lean: 10,000 randomized trials + exact witness checks."""

import random
from fractions import Fraction


def confounding_bias(p0, p1, r):
    return (1 + (r - 1) * p1) / (1 + (r - 1) * p0)


def dv_bound(x, y):
    return (x * y) / (x + y - 1)


def pooled_rate(n1, n2, r1, r2):
    return (n1 * r1 + n2 * r2) / (n1 + n2)


def obs_prev(pi, se, sp):
    return pi * se + (1 - pi) * (1 - sp)


def atten_factor(pi, se, sp):
    q = obs_prev(pi, se, sp)
    return (pi * (1 - pi) * (se + sp - 1)) / (q * (1 - q))


def obs_exposed_risk(pi, se, sp, r1, r0):
    q = obs_prev(pi, se, sp)
    return (pi * se * r1 + (1 - pi) * (1 - sp) * r0) / q


def obs_unexposed_risk(pi, se, sp, r1, r0):
    q = obs_prev(pi, se, sp)
    return (pi * (1 - se) * r1 + (1 - pi) * sp * r0) / (1 - q)


def manski_lower(p1, mu1, p0, mu0):
    return p1 * mu1 - (p0 * mu0 + (1 - p0))


def manski_upper(p1, mu1, p0, mu0):
    return (p1 * mu1 + (1 - p1)) - p0 * mu0


def ipw_var(e):
    return Fraction(1, 1) / e + Fraction(1, 1) / (1 - e)


def main():
    rng = random.Random(20261223)

    # 1. Exact witness checks matching Section 8 of CausalSensitivityBounds.lean
    assert dv_bound(Fraction(3), Fraction(3)) == Fraction(9, 5)
    assert dv_bound(Fraction(2), Fraction(2)) == Fraction(4, 3)
    assert dv_bound(Fraction(8), Fraction(8)) == Fraction(64, 15) < 9
    assert dv_bound(Fraction(18), Fraction(18)) == Fraction(324, 35) > 9
    assert pooled_rate(Fraction(10), Fraction(90), Fraction(8, 10), Fraction(4, 10)) == Fraction(44, 100)
    assert pooled_rate(Fraction(80), Fraction(20), Fraction(7, 10), Fraction(3, 10)) == Fraction(62, 100)
    assert atten_factor(Fraction(1, 2), Fraction(4, 5), Fraction(9, 10)) == Fraction(70, 99) < 1
    assert manski_lower(Fraction(4, 5), Fraction(3, 4), Fraction(4, 5), Fraction(1, 4)) == Fraction(1, 5)
    assert manski_upper(Fraction(4, 5), Fraction(3, 4), Fraction(4, 5), Fraction(1, 4)) == Fraction(3, 5)
    assert ipw_var(Fraction(1, 2)) == 4
    assert ipw_var(Fraction(1, 10)) == Fraction(100, 9) > 11

    # 2. 10,000 randomized exact-rational trials across all 4 theorem families
    for _ in range(10000):
        # Part A: Cornfield & Ding-VanderWeele
        p0 = Fraction(rng.randint(1, 50), 100)
        p1 = p0 + Fraction(rng.randint(0, 100 - int(p0 * 100)), 100)
        r = Fraction(rng.randint(100, 800), 100)
        rr_eu = p1 / p0
        b = confounding_bias(p0, p1, r)
        ub = dv_bound(rr_eu, r)
        assert b <= ub
        if p0 < p1 and r > 1:
            assert (b == ub) == (p1 == 1)
        x = Fraction(rng.randint(101, 600), 100)
        y = Fraction(rng.randint(101, 600), 100)
        assert dv_bound(x, y) < x and dv_bound(x, y) < y
        assert dv_bound(x, y) == dv_bound(y, x)
        # Rational E-value family: E = k/m > 1 => RR = E^2 / (2E - 1)
        E = Fraction(rng.randint(11, 50), 10)
        rr_e = (E * E) / (2 * E - 1)
        assert 2 * rr_e - 1 < E < 2 * rr_e
        if dv_bound(x, y) >= rr_e:
            assert x >= E or y >= E

        # Part B: Simpson's Paradox balanced allocation no-reversal
        k = Fraction(rng.randint(1, 20), 1)
        n01 = Fraction(rng.randint(1, 50), 1)
        n02 = Fraction(rng.randint(1, 50), 1)
        n11, n12 = k * n01, k * n02
        r01 = Fraction(rng.randint(1, 40), 100)
        r11 = r01 + Fraction(rng.randint(1, 40), 100)
        r02 = Fraction(rng.randint(1, 40), 100)
        r12 = r02 + Fraction(rng.randint(1, 40), 100)
        assert pooled_rate(n01, n02, r01, r02) < pooled_rate(n11, n12, r11, r12)

        # Part C: Non-differential misclassification attenuation & sign flip
        pi = Fraction(rng.randint(5, 95), 100)
        se = Fraction(rng.randint(55, 99), 100)
        sp = Fraction(rng.randint(55, 99), 100)
        r0 = Fraction(rng.randint(1, 40), 100)
        r1 = r0 + Fraction(rng.randint(1, 40), 100)
        d_obs = obs_exposed_risk(pi, se, sp, r1, r0) - obs_unexposed_risk(pi, se, sp, r1, r0)
        af = atten_factor(pi, se, sp)
        assert d_obs == (r1 - r0) * af
        assert 0 < af < 1 and 0 < d_obs < (r1 - r0)
        se_bad = Fraction(rng.randint(5, 45), 100)
        sp_bad = Fraction(rng.randint(5, 45), 100)
        assert obs_exposed_risk(pi, se_bad, sp_bad, r1, r0) < obs_unexposed_risk(pi, se_bad, sp_bad, r1, r0)

        # Part D: Manski bounds & IPW positivity floor
        p1m = Fraction(rng.randint(10, 100), 100)
        p0m = Fraction(rng.randint(10, 100), 100)
        mu1 = Fraction(rng.randint(0, 100), 100)
        mu0 = Fraction(rng.randint(0, 100), 100)
        m1 = Fraction(rng.randint(0, 100), 100)
        m0 = Fraction(rng.randint(0, 100), 100)
        ate = (p1m * mu1 + (1 - p1m) * m1) - (p0m * mu0 + (1 - p0m) * m0)
        lo = manski_lower(p1m, mu1, p0m, mu0)
        hi = manski_upper(p1m, mu1, p0m, mu0)
        assert lo <= ate <= hi
        assert hi - lo == (1 - p1m) + (1 - p0m)

        e = Fraction(rng.randint(1, 99), 100)
        iv = ipw_var(e)
        assert iv == Fraction(1, 1) / (e * (1 - e))
        assert iv >= 4
        assert (iv == 4) == (e == Fraction(1, 2))

    print("CAUSAL_SENSITIVITY_VERIFY_ALL_PASS (10000 trials + 5 exact witnesses)")


if __name__ == "__main__":
    main()
