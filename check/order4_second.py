"""Second verification for order 4. It takes the subdivision and the dual vectors
from order4.py as hints and checks every numerical conclusion by separate code.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

source = Path(__file__).resolve().parent / "order4.py"
hints = run_path(str(source))
scale = 1 << 32
count = Counter()


def demand(test):
    if not test:
        raise ArithmeticError("independent audit failed")


def upwards(a, n):
    # Give an upper nth root by any means and verify the integer inequality.
    demand(a >= 0)
    if a == 0:
        return 0
    b = 1 << ((a.bit_length() + n - 1)//n)
    while True:
        c = b - (b + ((-a)//(b**(n-1))))//n
        if c >= b:
            break
        b = c
    demand(b**n >= a)
    return b


def vector(l, u):
    # Direction is arbitrary and held fixed for the box. Use the secant hints.
    v = [scale]
    for lo, hi in zip(l[1:], u[1:]):
        delta = hints["root"](hi**19//scale**3,16)-hints["root"](lo**19//scale**3,16)
        v.append(max(1,16*delta*scale//(19*(hi-lo))))
    demand(len(v)==4 and all(isinstance(t,int) and t>0 for t in v))
    return v, sum(upwards(t**19,3) for t in v)


def verify(l, u):
    # A failing certificate tells us to split the box. The first implementation
    # is used only to supply box choices and directions, never for a conclusion.
    if not hints["certify"](l,u):
        return False
    demand(all(x*x%scale==0 for x in l+u))
    lo = [x*x//scale for x in l]
    hi = [x*x//scale for x in u]
    mid = [(x+y)**2//(4*scale) for x,y in zip(l,u)]
    F, G = [scale]+mid[:3], [scale]+mid[3:]
    weights = []
    for r in range(2):
        k = hints["choose_dual"](hints["matrix"](F,G,r))
        demand(len(k)==2 and all(isinstance(t,int) and t>0 for t in k))
        # There exists a probability vector exactly when sum (scale/k)^(19/5) <= 1.
        D = 1 << 80
        lower_prob = [upwards((scale**19 * D**5 + t**19-1)//t**19,5) for t in k]
        demand(sum(lower_prob)<=D)
        demand(all(p**5*t**19 >= D**5*scale**19 for p,t in zip(lower_prob,k)))
        weights.append(k)
    vf,V = vector([scale]+lo[:3],[scale]+hi[:3])
    vg,W = vector([scale]+lo[3:],[scale]+hi[3:])
    for bits in product((0,1), repeat=6):
        a=[(lo,hi)[bits[i]][i] for i in range(6)]
        f,g=[scale]+a[:3],[scale]+a[3:]
        dotf=sum(f[i]*vf[i] for i in range(4))
        dotg=sum(g[i]*vg[i] for i in range(4))
        col=[0,0,0,0]
        for x,y in product(range(4),repeat=2):
            d,z=(x-y)%4,(x+y)%4
            col[z]+=f[x]*g[y]*weights[d%2][d//2]
        U=0
        for r in range(2):
            A=sum(upwards(col[z]**19,8) for z in (r,r+2))
            U+=upwards(A**8,13)
        demand(U**13 * V**3 * W**3 < (scale*dotf*dotg)**19)
        count["corners"]+=1
    return True


def visit(l,u,depth=0):
    demand(all(0<=a<b<=scale for a,b in zip(l,u)))
    count["nodes"]+=1
    count["depth"]=max(count["depth"],depth)
    if any(l[i]>u[0] for i in (2,3,5)):
        count["symmetry"]+=1
    elif all(x*x*2>=scale**2 for x in l):
        count["near_uniform"]+=1
    elif all(u[i]**2*256<=scale**2 for i in (0,2,3,5)):
        count["subgroup"]+=1
    elif verify(l,u):
        count["boxes"]+=1
    else:
        lengths = [b-a for a,b in zip(l,u)]
        j=lengths.index(max(lengths))
        m=(l[j]+u[j])//2
        demand(l[j]<m<u[j])
        a,b=list(l),list(u)
        a[j]=m
        b[j]=m
        visit(l,b,depth+1)
        visit(a,u,depth+1)


if __name__=="__main__":
    demand(3**12>2**19 and 2**7>5**3 and 2**5*3**12>4**12)
    demand(16**16>9**16*2**13 and 99*512<27*2048)
    visit([0]*6,[scale]*6)
    print("Independent integer test passed",dict(count))
