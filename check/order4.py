"""Theorem 6 for the cyclic group of order 4 (Section 7 of the paper).

Python 3.10+ standard library. All arithmetic is over integers, rounded in the
safe direction. The text of the paper proves that this check is sufficient.
"""

from itertools import product

SCALE = 2**32
PIECES = 2**14
S = SCALE


def root(n, k):
    """Return floor(n^(1/k)), with exact endpoint checks."""
    if n < 0 or k < 1:
        raise ValueError("root domain")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k-1)*x + n//(x**(k-1)))//k
        if y >= x:
            break
        x = y
    if not x**k <= n < (x+1)**k:
        raise ArithmeticError("bad root")
    return x


def matrix(f, g, r):
    """Rows d=r,r+2. Columns S=x+y=r,r+2. Scale S^2."""
    out = []
    for d in (r, r+2):
        for z in (r, r+2):
            out.append(sum(f[x]*g[(x-d) % 4]
                           for x in range(4) if (2*x-d) % 4 == z))
    return tuple(out)


def choose_dual(m):
    """Heuristic integer bisection to choose two positive dual weights.

    Accuracy is irrelevant to soundness. The returned weights are rounded
    *up* from pi^(-5/19) and (1-pi)^(-5/19) at a common rational pi.
    """
    a,b,c,d = m
    L,U = 0,PIECES
    while U-L > 1:
        i = (L+U)//2
        t = root(S**19 * i**5 // (PIECES-i)**5, 19)
        x = root((a + c*t//S)**11, 8)
        y = root((b + d*t//S)**11, 8)
        if (a*x+b*y)*(PIECES-i)*S > (c*x+d*y)*i*t:
            L = i
        else:
            U = i
    return tuple(1+root(S**19 * (2*PIECES)**5 // j**5,19)
                 for j in (L+U, 2*PIECES-L-U))


def upper(m, weights):
    """Upper bound for S times the (19/13)-power of the dual (19/8)-norm."""
    a,b,c,d = m
    v,w = weights
    x,y = a*v+c*w, b*v+d*w
    # x,y are scaled by S^3. The next two terms have scale S.
    p = 1+root(x**19 // S**49,8)
    q = 1+root(y**19 // S**49,8)
    return 1+root((p+q)**8*S**5,13)


def corners(l,u):
    """Choose a positive supporting functional and return its lower bounds."""
    # Only the direction matters. Secants of t^(19/16) give a good choice.
    v = [S]
    for a,b in zip(l[1:],u[1:]):
        if b <= a:
            raise ArithmeticError("exhausted subdivision precision")
        delta = root(b**19//S**3,16) - root(a**19//S**3,16)
        v.append(max(1,16*delta*S//(19*(b-a))))
    # T/S >= sum_i (v_i/S)^(19/3).
    T = sum(1+root(z**19//S**16,3) for z in v)
    for t in product(*zip(l[1:],u[1:])):
        f = (S,)+t
        A = sum(x*y for x,y in zip(f,v))  # dot product, scale S^2
        # S * ((A/S^2) / (T/S)^(3/19))^(19/13), rounded down.
        yield f,root(A**19//(T**3*S**22),13)


def grid_points(l,u):
    """The box is represented in square-root coordinates, on scale S."""
    lo,hi,mid=[S],[S],[S]
    for a,b in zip(l,u):
        if a*a%S or b*b%S:
            raise ArithmeticError("a box endpoint is not on the grid")
        lo.append(a*a//S)
        hi.append(b*b//S)
        mid.append((a+b)**2//(4*S))
    return lo,hi,mid


def certify(l,u):
    fl,fu,fm=grid_points(l[:3],u[:3])
    gl,gu,gm=grid_points(l[3:],u[3:])
    weights = [choose_dual(matrix(fm,gm,r)) for r in (0,1)]
    X,Y = list(corners(fl,fu)),list(corners(gl,gu))
    for f,F in X:
        for g,G in Y:
            bound=sum(upper(matrix(f,g,r),weights[r]) for r in (0,1))
            if bound*S >= F*G:
                return False
    return True


stats = dict(nodes=0, checked=0, symmetry=0, near_uniform=0, subgroup=0, depth=0)


def visit(l,u,depth=0):
    stats["nodes"]+=1
    stats["depth"]=max(stats["depth"],depth)
    # A maximizing counterexample can be chosen with f[1] the largest odd entry.
    if max(l[i] for i in (2,3,5)) > u[0]:
        stats["symmetry"]+=1
        return
    if min(l)**2*2 >= S*S:
        stats["near_uniform"]+=1
        return
    if max(u[i] for i in (0,2,3,5))*16 <= S:
        stats["subgroup"]+=1
        return
    if certify(l,u):
        stats["checked"]+=1
        return
    i=max(range(6),key=lambda j:u[j]-l[j])
    if (l[i]+u[i])%2 or l[i]>=u[i]:
        raise ArithmeticError("inconclusive subdivision")
    mid=(l[i]+u[i])//2
    visit(l,u[:i]+(mid,)+u[i+1:],depth+1)
    visit(l[:i]+(mid,)+l[i+1:],u,depth+1)


if __name__=="__main__":
    visit((0,)*6,(S,)*6)
    print("Verified cyclic order four, coefficient 5/24.")
    print(stats)
