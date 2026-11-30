"""Integer-only interval certificate for an unrestricted strict five-point local minimum.

Every number is an interval with integer endpoints in units of 10**-125.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

S = 10**125

class I:
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
        assert lo <= hi
    def __add__(self, other):
        b=iv(other)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self, other):
        return self+-iv(other)
    def __rsub__(self, other):
        return -self+other
    def __mul__(self,other):
        b=iv(other)
        vals=[v*w for v in (self.lo,self.hi) for w in (b.lo,b.hi)]
        return I(min(vals)//S,-(-max(vals)//S))
    __rmul__=__mul__
    def __truediv__(self,other):
        b=iv(other)
        assert b.hi<0 or b.lo>0
        return self*I(S*S//b.hi,-(-S*S//b.lo))
    def __rtruediv__(self, other):
        return iv(other)/self
    def __pow__(self,n):
        if n<0: return 1/(self**(-n))
        if not n: return iv(1)
        if n==1: return self
        half=self**(n//2)
        result=half*half
        return result*self if n%2 else result
    def sqrt(self):
        assert self.lo>=0
        h=isqrt(self.hi*S)
        return I(isqrt(self.lo*S),h+(h*h!=self.hi*S))
    def mag(self):
        return max(abs(self.lo),abs(self.hi))
    def text(self,n=28):
        q=10**(125-n)
        return [str(self.lo//q)+f"e-{n}",str(-(-self.hi//q))+f"e-{n}"]

def iv(x):
    if isinstance(x,I): return x
    f=Fraction(x)*S
    return I(f.numerator//f.denominator,-(-f.numerator//f.denominator))

def fj(t,j):
    def term(n):
        coefficient = 1
        for k in range(j): coefficient *= n+k
        return coefficient / (1-t)**(n+j)
    return term(10)+term(64)/3

def grad(x,y):
    return -2*fj(-x,1)+4*y*fj(x*y,1)+4*x*fj(2*x*x-1,1)

def diag(x,y):
    return 2*fj(-x,2)+4*y*y*fj(x*y,2)+4*fj(2*x*x-1,1)+16*x*x*fj(2*x*x-1,2)

def energy(x,y):
    return 2*fj(-x,0)+2*fj(-y,0)+4*fj(x*y,0)+fj(2*x*x-1,0)+fj(2*y*y-1,0)

def critical_box():
    center=[iv("0.01773635988441848394452590586197207185316584174042031671522714427453396718368531"),
            iv("0.20153980794536047200104975101471431480121655919030113926538838624760551624939498")]
    radius=iv("1e-66")
    box=[I(t.lo-radius.hi,t.hi+radius.hi) for t in center]
    x,y=box
    g=[grad(*center),grad(*reversed(center))]
    off=4*fj(x*y,1)+4*x*y*fj(x*y,2)
    H=[[diag(x,y),off],[off,diag(y,x)]]
    Q=[[iv("0.00522112"),iv("-0.03439342")],[iv("-0.03439342"),iv("0.2639776")]]
    A=[[int(i==j)-sum(Q[i][k]*H[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    defect=max(sum(t.mag() for t in row) for row in A)
    residual=max(sum(Q[i][j]*g[j] for j in range(2)).mag() for i in range(2))
    assert defect*100000 < S
    assert residual*S+defect*radius.hi<radius.lo*S
    assert (Q[0][0]*Q[1][1]-Q[0][1]**2).lo>0
    print("contraction infinity-norm <", "1e-5")
    print("x bracket",x.text(68),"y bracket",y.text(68))
    print("E bracket",energy(x,y).text(59))
    return x,y

def full_hessian(x,y,angle_width=0):
    # Order of local coordinates: z1,z2,z3,z4,phi2,phi3,phi4;
    # the north pole and phi1=0 fix the three rotational freedoms.
    zero=(0,0,0)
    pos=[(0,0,1)]
    der=[[zero]*7 for _ in range(5)]
    sec=[[[zero]*7 for _ in range(7)] for _ in range(5)]
    for i,(z,C,T) in enumerate([(-x,1,0),(-x,-1,0),(-y,0,1),(-y,0,-1)],1):
        # Bound each of the three free angles independently by its center +/- d.
        # Identical interval endpoints for two heights impose no equality on
        # those heights, since this generic formula never substitutes z1=z2.
        if i>1 and angle_width:
            d=iv(angle_width)
            c0=I((1-d**2/2).lo,S)
            s0=I(-d.hi,d.hi)
            C,T=C*c0-T*s0,T*c0+C*s0
        r=(1-z*z).sqrt()
        dr=-z/r
        ddr=-1/r**3
        k=i-1
        pos.append((r*C,r*T,z))
        der[i][k]=(dr*C,dr*T,1)
        sec[i][k][k]=(ddr*C,ddr*T,0)
        if i>1:
            j=i+2
            der[i][j]=(-r*T,r*C,0)
            sec[i][j][j]=(-r*C,-r*T,0)
            sec[i][k][j]=sec[i][j][k]=(-dr*T,dr*C,0)
    def dot(v,w):
        return iv(0)+sum(a*b for a,b in zip(v,w))
    out=[[iv(0) for k in range(7)] for j in range(7)]
    for i,j in combinations(range(5),2):
        d=dot(pos[i],pos[j])
        first,second=fj(d,1),fj(d,2)
        grad=[dot(der[i][a],pos[j])+dot(pos[i],der[j][a]) for a in range(7)]
        for a in range(7):
            for b in range(a+1):
                dd=(dot(sec[i][a][b],pos[j])+dot(pos[i],sec[j][a][b])
                   +dot(der[i][a],der[j][b])+dot(der[i][b],der[j][a]))
                out[a][b]+=second*grad[a]*grad[b]+first*dd
                out[b][a]=out[a][b]
    return out

def thicken(x,radius):
    d=iv(radius)
    return I(x.lo-d.hi,x.hi+d.hi)

def certify_eigenvalue(H,shift):
    # Interval symmetric Gaussian elimination; each certified positive
    # Schur-complement pivot proves one step of Sylvester's criterion.
    M=[[e-int(i==j)*iv(shift) for j,e in enumerate(row)] for i,row in enumerate(H)]
    pivots=[]
    for k in range(len(H)):
        pivot=M[k][k]
        if pivot.lo<=0: return None
        pivots.append(pivot)
        for i in range(k+1,len(H)):
            for j in range(k+1,i+1):
                M[i][j]=M[i][j]-M[i][k]*M[j][k]/pivot
                M[j][i]=M[i][j]
    return pivots

if __name__=="__main__":
    x,y=critical_box()
    h=full_hessian(x,y)
    pivots=certify_eigenvalue(h,"3/2")
    assert pivots is not None
    print("full Hessian strictly above 1.5 I; interval LDL pivots",
          [p.text(3) for p in pivots])
    radius="0.0002"
    box=full_hessian(thicken(x,radius),thicken(y,radius),radius)
    assert certify_eigenvalue(box,"1/2") is not None
    print("independent seven-dimensional box, radius",radius,"certified Hessian shift 0.5")
    bipyramid=full_hessian(iv(0),iv("0.5"))
    assert certify_eigenvalue(bipyramid,"0.1") is not None
    assert energy(iv(0),iv("0.5")).lo > iv("8.053").hi
    print("bipyramid Hessian strictly above 0.1 I and energy above 8.053")
