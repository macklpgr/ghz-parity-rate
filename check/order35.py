"""Theorem 6 for the cyclic groups of order 3 and 5 (Section 7 of the paper).

There is a single coset of 2G. All arithmetic is over integers.
Usage: python3 order35.py [orders]
"""
from itertools import product
import sys

from order4 import S, root, grid_points


def dual(f, g):
    """Choose a positive rational vector by a few power iterations."""
    n = len(f)
    A = [[0]*n for _ in f]
    for i in range(n):
        for j in range(n):
            A[(i-j)%n][(i+j)%n] += f[i]*g[j]
    w = [S]*n
    for _ in range(10):
        D = S**19 * sum(w)**5
        k = [1+root(D//(r**5),19) for r in w]
        z = [root((sum(x*y for x,y in zip(c,k))//(S*S))**11,8)
             for c in zip(*A)]
        w = [1+root((sum(x*y for x,y in zip(r,z))//(S*S))**19,24)
             for r in A]
    # pi_i=w_i / sum(w). k_i/S is an upper bound on pi_i^(-5/19).
    D = S**19 * sum(w)**5
    return [1+root(D//(r**5),19) for r in w]


def vectors(l,u):
    v = [S]
    for a,b in zip(l[1:],u[1:]):
        if b <= a:
            raise ArithmeticError("exhausted precision")
        delta = root(b**19//S**3,16) - root(a**19//S**3,16)
        v.append(max(1,16*delta*S//(19*(b-a))))
    B = sum(1+root(z**19//S**16,3) for z in v)
    for t in product(*zip(l[1:],u[1:])):
        f = (S,)+t
        A = sum(x*y for x,y in zip(f,v))
        # S * ((A/S^2) / (B/S)^(3/19))^(19/8), rounded down.
        yield f,root(A**19//(B**3*S**27),8)


def certify(l,u):
    m = len(l)//2
    n = m+1
    fl,fu,fm = grid_points(l[:m],u[:m])
    gl,gu,gm = grid_points(l[m:],u[m:])
    k = dual(fm,gm)
    U,V = list(vectors(fl,fu)),list(vectors(gl,gu))
    for f,F in U:
        # z column contributions in increasing order of the second input y.
        C = [[f[(z-y)%n]*k[(z-2*y)%n] for y in range(n)] for z in range(n)]
        for g,G in V:
            bound = 0
            for c in C:
                x = sum(a*b for a,b in zip(c,g))
                bound += 1+root(x**19//S**49,8)
            if bound*S >= F*G:
                return False
    return True


def visit(l,u,stats,depth=0):
    stats["nodes"]+=1
    stats["depth"]=max(stats["depth"],depth)
    if max(l[1:]) > u[0]:
        stats["symmetry"]+=1
        return
    if min(l)**2*2 >= S*S:
        stats["near_uniform"]+=1
        return
    if max(u)*16 <= S:
        stats["subgroup"]+=1
        return
    if certify(l,u):
        stats["checked"]+=1
        return
    i=max(range(len(l)),key=lambda j:u[j]-l[j])
    if (l[i]+u[i])%2 or l[i]>=u[i]:
        raise ArithmeticError("inconclusive subdivision")
    mid=(l[i]+u[i])//2
    visit(l,u[:i]+(mid,)+u[i+1:],stats,depth+1)
    visit(l[:i]+(mid,)+l[i+1:],u,stats,depth+1)


if __name__=="__main__":
    for n in map(int, sys.argv[1:] or (3,5)):
        stats = dict(nodes=0, checked=0, symmetry=0, near_uniform=0, subgroup=0, depth=0)
        visit((0,)*(2*n-2),(S,)*(2*n-2),stats)
        print(f"Verified cyclic order {n}, coefficient 5/24.")
        print(stats)
