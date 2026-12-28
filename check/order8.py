"""Theorem 6, last statement: the law with 14 atoms on Z/8 and on the integers."""
from collections import Counter
from math import prod

table = [[0,0,5,11,1],[0,11,106,50,1],[1,50,106,11,0],[1,11,5,0,0]]
law = {(x,y): n for x,row in enumerate(table) for y,n in enumerate(row) if n}
N = sum(law.values())


def counts(fun):
    mass = Counter()
    for (x,y),n in law.items():
        mass[fun(x,y)] += n
    return mass


def kappa(mass):
    return prod(n**n for n in mass.values())


def check():
    J = kappa(law)
    X = kappa(counts(lambda x,y:x))
    Y = kappa(counts(lambda x,y:y))
    S = kappa(counts(lambda x,y:x+y))
    D = kappa(counts(lambda x,y:x-y))
    if N != 370 or S != kappa(counts(lambda x,y:(x+y)%8)) or D != kappa(counts(lambda x,y:(x-y)%8)):
        raise ValueError('unexpected mass or collision')
    if (X*Y)**16 * S**11 <= N**(19*N) * J**19 * D**5:
        raise ValueError('no strict violation at 5/24')
    if 3**65 <= 2**103 or (X*Y)**260 * S**179 >= N**(309*N) * J**309 * D**81:
        raise ValueError('upper bracket for the conjectured coefficient failed')
    print('14-atom law of denominator 370 on Z and Z/8 violates 5/24, satisfies 27/130 > log_2(2/sqrt(3)).')


if __name__ == '__main__':
    check()
