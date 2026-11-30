"""Certify a basin in the four-dimensional planar coordinates of the global reduction."""
from functools import lru_cache
from fractions import Fraction
from math import factorial
from certify import I, S, iv, fj, critical_box, certify_eigenvalue, energy

def ival(a,b):
    return I(iv(a).lo,iv(b).hi)

# Trigonometry with rigorous Taylor remainder. Evaluating the endpoints first
# avoids cancellation loss on intervals. All angle arguments lie in [-1,1].
@lru_cache(maxsize=8192)
def scpoint(k):
    q=I(k,k)
    assert q.mag()<=S
    sine=sum((-1)**j*q**(2*j+1)/factorial(2*j+1) for j in range(14))
    cosine=sum((-1)**j*q**(2*j)/factorial(2*j) for j in range(15))
    rs=(abs(k)*iv(1)/S)**29/factorial(29)
    rc=(abs(k)*iv(1)/S)**30/factorial(30)
    return I(sine.lo-rs.hi,sine.hi+rs.hi), I(cosine.lo-rc.hi,cosine.hi+rc.hi)

def sc(z):
    s1,c1=scpoint(z.lo)
    s2,c2=scpoint(z.hi)
    return I(s1.lo,s2.hi),I(min(c1.lo,c2.lo),S if z.lo<=0<=z.hi else max(c1.hi,c2.hi))

def Hess(coords,transform):
    u,t,B,C=coords
    e0=(1,0,0,0)
    lp=[(0,1,0,0),(0,1,1,0),(0,-1,0,1),(0,0,1,0),(0,0,0,1),(0,0,1,1)]
    terms=[]
    def add_trig(mult,angle,di,withu,sine,coeff):
        ss,cc=sc(angle)
        v,dv=(ss,cc) if sine else (cc,-ss)
        v,dv=coeff*v,coeff*dv
        g= u*v if withu else v
        a=[sum(row[i]*di[i] for i in range(4)) for row in transform]
        z=[row[0] for row in transform]
        q=[u*dv*a[i]+v*z[i] if withu else dv*a[i] for i in range(4)]
        d2=[[(dv*(z[i]*a[j]+z[j]*a[i])-u*v*a[i]*a[j]) if withu else -v*a[i]*a[j]
                for j in range(4)] for i in range(4)]
        terms.append((mult,g,q,d2))
    z=[r[0] for r in transform]
    terms.append((1,2*u*u-1,[4*u*k for k in z],[[4*i*j for j in z] for i in z]))
    add_trig(2,t,lp[0],True,False,-1)
    add_trig(2,t+B,lp[1],True,True,1)
    add_trig(2,C-t,lp[2],True,True,1)
    add_trig(1,B,lp[3],False,True,-1)
    add_trig(1,C,lp[4],False,True,-1)
    add_trig(1,B+C,lp[5],False,False,-1)
    H=[[iv(0) for _ in range(4)] for i in range(4)]
    for mult,g,q,d2 in terms:
        f1,f2=mult*fj(g,1),mult*fj(g,2)
        for i in range(4):
            for j in range(i+1):
                H[i][j]+=f2*q[i]*q[j]+f1*d2[i][j]
                H[j][i]=H[i][j]
    return H

def ranges(p,q,parts):
    # Shared endpoints or outward overlapping integer intervals.
    return [I(p+((q-p)*i)//parts,p-(-(q-p)*(i+1)//parts)) for i in range(parts)]

def domain_checks():
    G=Fraction(1,20)
    U=Fraction(29,128)
    Z=Fraction(29,100)
    Q=Fraction(957,1000)
    threshold=Fraction("8.037909620208755")
    val=(1-G)**(-10)+(1-G)**(-64)/3
    assert val>threshold
    assert G<U**2
    assert (G+U)**2 < Z**2*(1-U**2)
    assert Q**2<1-Z**2
    angle=Fraction(3,20)
    assert (G+Z**2)/(1-Z**2) < angle-angle**3/6
    # pi/4=atan(1) is bounded above by this alternating partial sum.
    pi4_hi=sum(Fraction((-1)**k,2*k+1) for k in range(25))
    assert pi4_hi < Fraction(4,5)
    assert pi4_hi+angle/2 < Fraction(7,8)
    assert -angle > Fraction(-3,16)
    assert 4*pi4_hi < Fraction(13,4)
    print("seven-coordinate domain constants verified")

def transverse_core(box):
    """Lower-bound the full energy relative to the actual, untangented planar energy."""
    u,t,B,C=box
    Q=iv("0.957")
    raw=[-u*sc(t)[1],u*sc(t+B)[0],u*sc(C-t)[0]]
    edge=[-sc(B)[0],-sc(C)[0],-sc(B+C)[1]]
    H=[[iv(0) for _ in range(3)] for _ in range(3)]
    for i,a in enumerate(raw):
        rad_a=a*I(Q.lo,S)
        force=fj(a,1)
        penalty=2*force*I(0,max(0,a.hi))/(1+Q)
        H[i][i]=(1-u**2)*fj(rad_a,2)-penalty
    for (i,j),b in zip(((0,1),(0,2),(1,2)),edge):
        force=fj(b,1)
        penalty=force*I(0,max(0,b.hi))/(1+Q)
        H[i][i]-=penalty
        H[j][j]-=penalty
        H[i][j]=H[j][i]=force/2
    # E_full-E_planar >= z^T H z. Actual f'(b), not a clipped tangent slope,
    # is used in the cross terms. An interval LDL works for every feasible z.
    pivots=certify_eigenvalue(H,"100")
    assert pivots is not None
    print("E_full >= E_planar + 100 ||z||^2 on full core; pivots",
          [p.text(3) for p in pivots])

if __name__=="__main__":
    domain_checks()
    x,y=critical_box()
    threshold=iv("8.037909620208755")
    assert energy(x,y).hi < threshold.lo
    # Direct brackets for asin(y), obtained by monotonicity of sin on [-1,1].
    center=iv("0.20292973349490")
    l=center-iv('1e-13'); h=center+iv('1e-13')
    assert sc(l)[0].hi<y.lo and y.hi<sc(h)[0].lo
    print("angle bracket",l.text(14),h.text(14))
    theta=I(l.lo,h.hi)
    chi=[x,iv(0),theta,theta]
    change=[[1,0,0,0],[0,1,0,0],[iv("-.128"),0,1,1],[0,iv("-.764"),1,-1]]
    box=[ival(".016735",".018737"),ival("-.005",".005"),
         ival(".1979297",".2079298"),ival(".1979297",".2079298")]
    assert all(r.lo<v.lo<=v.hi<r.hi for r,v in zip(box,chi))
    transverse_core(box)
    assert 2*x.hi*x.hi-S*S < 2*y.lo*y.lo-S*S < 0
    assert 2*x.hi*x.hi-S*S < -y.hi*S <= -x.hi*S < 0
    def check(sub,depth=0):
        if certify_eigenvalue(Hess(sub,change),"0.1"):
            return 1
        assert depth<20,("failed",depth,[(h.lo/S,h.hi/S) for h in sub])
        idx=depth%4
        count=0
        for small in ranges(sub[idx].lo,sub[idx].hi,2):
            parts=sub.copy()
            parts[idx]=small
            count+=check(parts,depth+1)
        return count
    print("CERTIFIED planarity box",check(box),"leaves")
