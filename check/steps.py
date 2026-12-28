"""Theorem 5(i): progressions in sets of at most 20000 points (Section 6.1).

Exact integer arithmetic, Python standard library only.
G(t, h) is the largest s <= t^2 with s^2/h <= 2 t^2 + (t^2 - s)^(4/3).
"""
if not __debug__:
    raise SystemExit("run without -O")

LIMIT, P, Q = 20000, 95, 53
assert 12**Q > 4**P                  # 95/53 < b
assert LIMIT**P > 5**(11*Q)          # dimension 11


def largest(top, test):
    """Largest passing integer in [0, top], for a test that passes on an initial segment."""
    lo, hi = 0, top + 1
    while hi - lo > 1:
        mid = (lo + hi)//2
        lo, hi = (mid, hi) if test(mid) else (lo, mid)
    assert test(lo) and (lo == top or not test(lo + 1))
    return lo


def G(t, h):
    a = t*t
    # negative left sides must pass, so compare without cubing them
    def test(s):
        x = s*s - 2*h*a
        return x <= 0 or x**3 <= h**3*(a - s)**4
    return largest(a, test)


if __name__ == "__main__":
    cases = 0
    for t in range(LIMIT + 1):
        s = G(t, LIMIT)
        for k in range(min(t, 3) + 1):
            # [G - 13k/3]_+^(4/7) <= (437/200)(t - k)
            assert 200**7*max(3*s - 13*k, 0)**4 <= 3**4*437**7*(t - k)**7, (t, k)
            cases += 1
    print("local inequality:", cases, "cases")
    by_count = by_mass = 0
    for h in range(3, LIMIT + 1):
        m = largest(h*h, lambda m: m**Q <= h**P) + 1      # least m with m > h^(95/53)
        if 3*m > h*h:
            by_count += 1
            continue
        x = m*m - 26*h*m
        # (m^2/h - 26m)^(11/7) > (437/200)^2 (h^2 - 3m)^2
        assert x > 0 and x**11*200**14 > h**11*(437*(h*h - 3*m))**14, h
        by_mass += 1
    print("excluded by the pair count:", by_count)
    print("excluded by the mass inequality:", by_mass)
    print("Theorem 5(i) checked for all sizes from 3 to", LIMIT)
