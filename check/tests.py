"""Tests of formulas and lemmas of the paper on small examples.

These are tests, not proofs. Python standard library only, under a minute.
"""
from collections import Counter
from itertools import product, combinations
from math import gcd, log2, sqrt, pi, e as euler, isqrt, comb
import random

from steps import G

random.seed(2812)
b = log2(12)/2
c = 2 - b


def H(masses):
    t = sum(masses)
    return -sum(m/t*log2(m/t) for m in masses if m > 0)


def ent(law, f):
    out = Counter()
    for p, m in law.items():
        out[f(p)] += m
    return H(out.values())


def close(x, y, tol=1e-9):
    assert abs(x - y) < tol, (x, y)


def sigma(Q):
    return 2 - log2(4/3)/(log2(Q) + log2(4/3))


pairs = [(u, v) for u in range(-7, 8) for v in range(-7, 8)
         if gcd(u, v) == 1 and u*v*(u - v)]

# Section 3: the weights and Lemma 12
for u, v in pairs:
    Q = u*u - u*v + v*v
    d = (u*(u - v), v*(v - u), u*v)
    s = sigma(Q)
    lam = [2/3*(s - 1) + (2 - s)*x/Q for x in d]
    assert Q >= 3 and sum(d) == Q and min(lam) >= b - 4/3 - 1e-12
    assert [Q + 3*x for x in d] == [(2*u - v)**2, (2*v - u)**2, (u + v)**2]
    close(sum(lam), s)
    T, R = log2(Q) + c, log2(Q)/2 + c
    close(T/R, s)

    def excess(t):
        z = [4**x for x in t]
        P = z[0]*z[1] - (z[2] - z[0] - z[1])**2/4
        return ((s - 1)*log2(P) + (2 - s)*log2(sum(x*y for x, y in zip(d, z))))/2 \
            - sum(x*y for x, y in zip(lam, t))
    close(excess((0, 0, 0)), 0)
    for i in range(3):
        for eps in (1e-3, 1e-4):
            t = [0, 0, 0]
            t[i] = eps
            assert abs(excess(t)) < 60*Q*eps**2
    # the complementary form of Section 6.2
    a, m = v - u/2, -(u - v/2)
    close(a*a - a*m + m*m, 3*Q/4)
    close((a*v - m*u)/Q, 1)
print("weights, noise excess and complementary form:", len(pairs), "slopes")

# Lemma 11: discrete Gaussian noise
for u, v, z in [(1, -1, (1, 1, 1)), (1, -1, (.9, .9, 1)), (1, 2, (1, 1, 1)), (3, 1, (1, 1.05, .97))]:
    M, cut = 9, 5.5
    cov = (z[2] - z[0] - z[1])/2
    P = z[0]*z[1] - cov**2
    law = {}
    n = int(M*cut)
    for i in range(-n, n + 1):
        for j in range(-n, n + 1):
            x, y = i/M, j/M
            q = (z[1]*x*x - 2*cov*x*y + z[0]*y*y)/P
            if q < cut**2:
                law[i, j] = 2.718281828459045**(-q/2)
    L = log2(M) + log2(2*pi*euler)/2
    U = u*(u - v)*z[0] + v*(v - u)*z[1] + u*v*z[2]
    close(ent(law, lambda p: p), 2*L + log2(P)/2, 1e-4)
    close(ent(law, lambda p: u*p[0] + v*p[1]), L + log2(U)/2, 1e-4)
    for f, zz in zip((lambda p: p[0], lambda p: p[1], lambda p: p[0] + p[1]), z):
        close(ent(law, f), L + log2(zz)/2, 1e-4)
    for k in (2, 4, 5):
        close(ent(law, lambda p: (u*p[0] + v*p[1]) % k), log2(k), 1e-4)
print("discrete Gaussian entropies")

# Section 2: small values of W_n, and Theorem 1 on random laws
def wins(n):
    N = 1 << n
    best = 0
    for f in product(range(N), repeat=N):
        if f[0]:
            continue                       # normalize by a constant shift
        for g in product(range(N), repeat=N):
            if g[0]:
                continue
            tab = [Counter() for _ in range(N)]
            for x in range(N):
                for y in range(N):
                    tab[x ^ y][f[x] ^ g[y] ^ (x | y)] += 1
            best = max(best, sum(max(t.values()) for t in tab))
    return best


W = [1, wins(1), wins(2)]
assert W == [1, 3, 10] and all(w*w <= 12**n for n, w in enumerate(W))
print("W_1, W_2 =", W[1:])


def rate_gap(law, m):
    """theta P + (4 - theta) A - J at theta = b for a law on G_m^2."""
    third = lambda p: tuple(-(x + y) % 4 for x, y in zip(*p))
    rows = (lambda p: p[0], lambda p: p[1], third)
    par = lambda w: tuple(x % 2 for x in w)
    P = sum(ent(law, lambda p, f=f: par(f(p))) for f in rows)/3
    X = sum(ent(law, f) for f in rows)/3
    return b*P + (4 - b)*(X - P) - ent(law, lambda p: p)


worst = 9
for _ in range(3000):
    m = random.choice((1, 1, 2))
    G4 = list(product(range(4), repeat=m))
    law = Counter()
    for _ in range(random.randint(2, 9)):
        law[random.choice(G4), random.choice(G4)] += random.choice((1, 1, 2, 5))
    worst = min(worst, rate_gap(law, m))
assert worst > -1e-9
print("no violation of (3) at theta = b among 3000 random laws")

# Theorem 2 and Proposition 9 on random sections of G_m
for _ in range(3000):
    m = random.choice((1, 2, 3))
    par = list(product((0, 1), repeat=m))

    def section():
        return [tuple(x + 2*random.randint(0, 1) for x in w)
                for w in par if random.random() < .8]
    A, B, S = section(), section(), section()
    add = lambda x, y, s=1: tuple((i + s*j) % 4 for i, j in zip(x, y))
    C = {tuple(random.randint(0, 3) for _ in range(m)) for _ in range(random.randint(1, 4**m))}
    if not (A and B and S):
        continue
    D = {add(x, y, -1) for x in A for y in B if add(x, y) in C}
    assert not D or log2(len(D)) <= 2/3*log2(len(A)*len(B)) + (b - 4/3)*log2(len(C)) + 1e-9
    T = [(x, y) for x in A for y in B if add(x, y) in set(S)]
    assert len({add(x, y, -1) for x, y in T}) == len(T)
    assert not T or log2(len(T)) <= b/3*log2(len(A)*len(B)*len(S)) + 1e-9
print("two and three sections: 3000 random examples")

# Corollary 4: the case m = 1, and the comparison of the three quantities for m = 2
def steps_of(K, m):
    return {d for d in product(range(5), repeat=m)
            if any(all(tuple((x + s*y) % 5 for x, y in zip(z, d)) in K for s in (-1, 1)) for z in K)}


def full(K, m):
    dif = {tuple((i - j) % 5 for i, j in zip(x, y)) for x in K for y in K
           if tuple((i + j) % 5 for i, j in zip(x, y)) in K}
    return len(dif) == 5**m


def least(m, test):
    pts = list(product(range(5), repeat=m))
    return next(k for k in range(1, 5**m + 1)
                if any(test(set(K), m) for K in combinations(pts, k)))


A1, M1 = least(1, lambda K, m: len(steps_of(K, m)) == 5), least(1, full)
assert A1 >= 5**(1/b) and M1 >= 5**(1/b) and A1 <= 2*M1 and M1 <= 2*A1 and A1 <= 6
print("A_1 =", A1, " M_5(1) =", M1, " L_1 = 3")
dbl = lambda K: K | {tuple(2*x % 5 for x in z) for z in K}
pts = list(product(range(5), repeat=2))
dirs = [(1, k) for k in range(5)] + [(0, 1)]
for _ in range(300):
    K = set()
    for d in dirs:                          # three random points on a line in each direction
        z = random.choice(pts)
        for s in random.sample(range(5), 3):
            K.add(tuple((x + s*y) % 5 for x, y in zip(z, d)))
    assert len(steps_of(K, 2)) >= 13 and len(steps_of(dbl(K), 2)) == 25
    assert full(dbl(dbl(K)), 2)
print("lines, progressions and M_5: 300 random sets")

# Section 6.1 on random sets
count = 0
for _ in range(400):
    m = random.choice((1, 2, 2, 3))
    pts = list(product(range(5), repeat=m))
    base = random.sample(pts, min(len(pts), random.randint(3, 22)))
    K = set(base)
    h = len(K)
    if h < 3:
        continue
    sub = lambda x, y: tuple((i - j) % 5 for i, j in zip(x, y))
    r = Counter(sub(x, y) for x in K for y in K)
    edge = {}
    for d in pts:
        for z in K:
            x, y = tuple((i + j) % 5 for i, j in zip(z, d)), sub(z, d)
            if x in K and y in K:
                edge[d] = (x, y)
                break
    M = len(edge)
    T, rows, cols = Counter(), Counter(), Counter()
    E = list(edge.values())
    add = lambda x, y: tuple((i + j) % 5 for i, j in zip(x, y))
    for x, y in E:
        for x2, y2 in E:
            if add(x, y) == add(x2, y2):
                p, q = sub(x, x2), sub(x, y2)
                T[p, q] += 1
                rows[p] += 1
                cols[q] += 1
    assert max(T.values()) == 1 and sum(T.values())*h >= M*M
    for p in pts:
        lam = 2*(p in edge) + (tuple(2*x % 5 for x in p) in edge)
        assert r[p] >= lam and rows[p] <= G(r[p], h) and cols[p] <= G(r[p], h)
    assert 3*M <= h*h and M <= h**(95/53) + 1e-9
    count += 1
print("matrix of equal sums:", count, "random sets")

# Section 6.2: the region used for the volume of the shell
for n in range(2, 60):
    for _ in range(50):
        z2 = random.uniform(1 - 1/n, 1)
        tau = random.uniform(-1, 1)/(8*n)
        y2 = random.uniform(.75 - 1/(2*n), .75 - 1/(4*n))
        for sg in (1, -1):
            val = z2/4 + sg*tau*sqrt(z2) + tau*tau + y2
            assert 1 - 7/(8*n) - 1e-12 <= val <= 1 - 1/(8*n) + 1/(64*n*n) + 1e-12
    x = (1 - 1/(3*n))**((n - 1)/2) - (1 - 2/(3*n))**((n - 1)/2)
    assert x > .08
print("shell region")

# Section 7: Theorem 6 on random laws, the case of equality, the numerical constants
low = 9
for _ in range(20000):
    n = random.choice((2, 3, 4, 5))
    law = Counter()
    for _ in range(random.randint(2, 10)):
        law[random.randrange(n), random.randrange(n)] += random.choice((1, 2, 3, 9))
    X, Y = ent(law, lambda p: p[0]), ent(law, lambda p: p[1])
    S, D = ent(law, lambda p: sum(p) % n), ent(law, lambda p: (p[0] - p[1]) % n)
    low = min(low, 16*X + 16*Y + 11*S - 19*ent(law, lambda p: p) - 5*D)
assert low > -1e-9
assert 3**12 > 2**19 and 3**65 > 2**103 and 2**(-7/3) < 1/5 and 2**(-5/12) < 3/4
assert 2**(-13/16) > 9/16 and 27/512 > 99/2048 and 2**(-7.5) < 2**(-7)
print("Theorem 6: 20000 random laws")
print("all tests passed")
