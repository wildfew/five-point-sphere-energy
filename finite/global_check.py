"""Verify the full four-dimensional subdivision using only integer interval arithmetic.

The tree contains split directions and leaf labels. Each leaf is checked independently.
All fixed-point integers represent multiples of 2**-68. Run with ordinary Python 3.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt
from multiprocessing import Pool
from pathlib import Path
import zlib

S = 1 << 68
ROOT = Path(__file__).resolve().parent


def ceildiv(n, d):
    return -(-n // d)


def floor_decimal(text):
    frac = Fraction(text) * S
    return frac.numerator // frac.denominator


def ceil_decimal(text):
    return -floor_decimal(-Fraction(text))


def down(x, y):
    return (x*y) // S


def up(x, y):
    return ceildiv(x*y, S)


class I:
    __slots__ = ("l", "h")

    def __init__(self, l, h=None):
        self.l, self.h = l, l if h is None else h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, b):
        return I(self.l+b.l, self.h+b.h)

    def __sub__(self, b):
        return I(self.l-b.h, self.h-b.l)

    def __mul__(self, b):
        terms = (self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h)
        return I(min(terms)//S, ceildiv(max(terms), S))

    def times(self, n):
        return I(self.l*n, self.h*n) if n >= 0 else I(self.h*n,self.l*n)

    def divide(self, n):
        return I(self.l//n, ceildiv(self.h,n))

    def magnitude(self):
        return max(-self.l,self.h)


ZERO = I(0)
ONE = I(S)
G_CEIL = ceil_decimal(".05")
Q_FLOOR = floor_decimal(".957")
Z_CEIL = ceil_decimal(".29")
THRESHOLD = ceil_decimal("8.037909621")
SUPPORT_CAP = floor_decimal(".035")
WEIGHTS = (1,2,2,2,1,1,1)
EDGES = ((0,1),(0,2),(1,2))
CORE = tuple((ceil_decimal(a),floor_decimal(b)) for a,b in
             [(".016735",".018737"),("-.005",".005"),(".1979297",".2079298"),(".1979297",".2079298")])
BOX = tuple((floor_decimal(a),ceil_decimal(b)) for a,b in
            [("0",".2265625"),("0","3.25"),("-.1875",".875"),("-.1875",".875")])


@lru_cache(maxsize=100000)
def sincos(x):
    # Degree 39 (sin) or 38 (cos). Taylor's remainder after degree 39 is <= |x|^40/40!.
    assert abs(x)*4 <= 13*S
    arg = I(x)
    step = -(arg*arg)
    s, c, ts, tc = arg, ONE, arg, ONE
    for k in range(1,20):
        ts = (ts*step).divide((2*k)*(2*k+1))
        tc = (tc*step).divide((2*k)*(2*k-1))
        s,c = s+ts,c+tc
    return I(s.l-1,s.h+1), I(c.l-1,c.h+1)


@lru_cache(maxsize=32768)
def potential(g):
    assert g < S
    v = I(S*S//(S-g), ceildiv(S*S,S-g))
    v2=v*v; v4=v2*v2; v8=v4*v4; v16=v8*v8; v32=v16*v16
    s=v8*v2; h=(v32*v32).divide(3)
    return s+h, (s.times(10)+h.times(64))*v, (s.times(110)+h.times(4160))*v2


def minor_test(diag, off):
    # Sylvester's criterion; factors are in common fixed-point units, so divisions cancel.
    d,e,f=diag
    if min(diag)<=0:
        return False
    a,b,c=off
    return (d*e>a.h*a.h and d*e*f+2*a.l*b.l*c.l >
            d*c.h*c.h+e*b.h*b.h+f*a.h*a.h)


def height_correction(diag, slopes, heights):
    off=[v.divide(2) for v in slopes]
    if minor_test(diag,off):
        return 0
    # Normalize the height variables by independent upper bounds on their magnitudes.
    d=[D*z*z//(S*S) for D,z in zip(diag,heights)]
    off=[a*(I(heights[i])*I(heights[j])) for a,(i,j) in zip(off,EDGES)]
    fallback=sum(min(0,v) for v in d)-sum(2*a.h for a in off)
    a,b,c=off
    right=S+max(0,a.h+b.h-d[0],a.h+c.h-d[1],b.h+c.h-d[2])
    left=0
    for _ in range(10):
        middle=(left+right)//2
        if minor_test([v+middle for v in d],off):
            right=middle
        else:
            left=middle
    if minor_test([v+right for v in d],off):
        fallback=max(fallback,-3*right)
    return fallback


def leaf(box, local):
    if local:
        return "core" if all(lo<=a<=b<=hi for (a,b),(lo,hi) in zip(box,CORE)) else None
    mid=[(a+b)//2 for a,b in box]
    assert all(2*v==a+b for (a,b),v in zip(box,mid))
    u,t,b,c=mid
    widths=[hi-v for v,(_,hi) in zip(mid,box)]
    du,dt,db,dc=widths
    st,ct=sincos(t); sb,cb=sincos(b); sc,cc=sincos(c)
    h1=-ct; h2=st*cb+ct*sb; h3=ct*sc-st*cc
    dh1=st; dh2=ct*cb-st*sb; dh3=-(ct*cc+st*sc)
    bc=cb*cc-sb*sc; bs=sb*cc+cb*sc
    ui=I(u)
    centers=[(ui*ui).times(2)-ONE,ui*h1,ui*h2,ui*h3,-sb,-sc,-bc]
    grad=[[(0,I(4*u))],[(0,h1),(1,ui*dh1)],[(0,h2),(1,ui*dh2),(2,ui*dh2)],
          [(0,h3),(1,ui*dh3),(3,-(ui*dh3))],[(2,-cb)],[(3,-cc)],[(2,bs),(3,bs)]]
    def product_remainder(width):
        return ceildiv(u*width**2,2*S*S)+up(du,width)
    remainders=[up(2*du,du),product_remainder(dt),product_remainder(dt+db),product_remainder(dt+dc),
                ceildiv(db*db,2*S),ceildiv(dc*dc,2*S),ceildiv((db+dc)**2,2*S)]
    lo=[]; hi=[]
    for g,coeff,r in zip(centers,grad,remainders):
        err=r+sum(up(term.magnitude(),widths[j]) for j,term in coeff)
        lo.append(max(-S,g.l-err));hi.append(min(S,g.h+err))
    umax=box[0][1]; hfloor=isqrt(S*S-umax*umax)
    min_t=[min(v,down(Q_FLOOR,v)) for v in lo[1:4]]
    if max(min_t)>G_CEIL:
        return "geometry"
    zmax=[min(Z_CEIL,ceildiv((G_CEIL-v)*S,hfloor)) for v in min_t]
    farthest=2*down(box[0][0],box[0][0])-S
    for k,(i,j) in enumerate(EDGES,4):
        za,zb=zmax[i],zmax[j]
        qprod=isqrt((S*S-za*za)*(S*S-zb*zb))//S
        if max(hi[k],up(qprod,hi[k]))+up(za,zb)<farthest:
            return "geometry"
        if min(lo[k],down(qprod,lo[k]))-up(za,zb)>G_CEIL:
            return "geometry"
    taylor=natural=0
    derivative=[ZERO]*4
    slopes=[]
    for i,(g,coeff,r,w) in enumerate(zip(centers,grad,remainders,WEIGHTS)):
        at=min(SUPPORT_CAP,max(-S,(g.l+g.h)//2))
        f,k,_=potential(at); slopes.append(k)
        taylor+=w*(f.l+(k*(g-I(at))).l-(up(k.h,r) if i else 0))
        natural+=w*(f.l+(k*I(lo[i]-at)).l)
        for j,term in coeff:
            derivative[j]=derivative[j]+(k*term).times(w)
    taylor-=sum(up(v.magnitude(),d) for v,d in zip(derivative,widths))
    base=max(taylor,natural)
    if base<=THRESHOLD:
        return None
    # Each height z_i has the positive pole-pair curvature and the possible radial losses.
    hsquared=S-up(umax,umax)
    diag=[down(hsquared,potential(v)[2].l)-ceildiv(2*slopes[i].h*max(0,hi[i]),S+Q_FLOOR)
          for i,v in enumerate(min_t,1)]
    for k,(i,j) in enumerate(EDGES,4):
        loss=ceildiv(slopes[k].h*max(0,hi[k]),S+Q_FLOOR)
        diag[i]-=loss;diag[j]-=loss
    lower=base+height_correction(diag,slopes[4:],zmax)
    return "energy" if lower>THRESHOLD else None


def children(box, axis):
    a,b=box[axis]
    assert (a+b)%2==0
    mid=(a+b)//2
    return tuple(box[:axis]+(interval,)+box[axis+1:] for interval in ((a,mid),(mid,b)))


def skip(tree, i):
    todo=1
    while todo:
        ch=tree[i];i+=1
        assert ch in b'0123PL'
        todo+=1 if ch in b'0123' else -1
    return i


def tasks(tree, i, box, depth):
    if depth==0 or tree[i] in b'LP':
        end=skip(tree,i)
        return [(tree[i:end],box)],end
    l,r=children(box,tree[i]-48)
    left,j=tasks(tree,i+1,l,depth-1)
    right,k=tasks(tree,j,r,depth-1)
    return left+right,k


def check(task):
    tree,box=task
    counts=Counter()
    stack=[box]
    for ch in tree:
        box=stack.pop()
        if ch in b'0123':
            l,r=children(box,ch-48); stack.extend((r,l))
        else:
            why=leaf(box,ch==ord('L'))
            if why is None:
                raise ValueError(("unverified box",ch,box))
            counts[why]+=1
    assert not stack
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=4)
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    assert (13**40)*S < (4**40)*factorial(40)
    g=Fraction(1,20)
    assert (1-g)**-10+(1-g)**-64/3 > Fraction(8037909621,10**9)
    assert Q_FLOOR**2 + Z_CEIL**2 < S*S
    tree=zlib.decompress((ROOT/'subdivision.zlib').read_bytes())
    if not tree or set(tree).difference(b'0123PL'):
        raise ValueError("invalid subdivision alphabet")
    jobs,end=tasks(tree,0,BOX,8)
    assert end==len(tree)
    with Pool(args.workers) as pool:
        counts=sum(pool.imap_unordered(check,jobs),Counter())
    print("Verified leaves:",dict(sorted(counts.items())))
    print("Tree nodes:",len(tree))
    assert 2*sum(counts.values())-1==len(tree)


if __name__=='__main__':
    main()

