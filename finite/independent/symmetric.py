if not __debug__:
    raise SystemExit("Verification requires assertions. Run Python without -O or -OO.")

from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec=70
def kernel(t,k=0):
    c=1
    for j in range(k): c*=10+j
    d=1
    for j in range(k): d*=64+j
    return c*(1-t)**(-10-k)+(d*(1-t)**(-64-k))/3

def energy(x,y): return 2*kernel(-x)+2*kernel(-y)+4*kernel(x*y)+kernel(2*x*x-1)+kernel(2*y*y-1)
def grad(x,y): return -2*kernel(-x,1)+4*y*kernel(x*y,1)+4*x*kernel(2*x*x-1,1)
def diag(x,y): return 2*kernel(-x,2)+4*y*y*kernel(x*y,2)+4*kernel(2*x*x-1,1)+16*x*x*kernel(2*x*x-1,2)
def off(x,y): return 4*(kernel(x*y,1)+x*y*kernel(x*y,2))
def newton():
    x,y=D('.018'),D('.20')
    for n in range(12):
        A,B,C=diag(x,y),off(x,y),diag(y,x)
        gx,gy=grad(x,y),grad(y,x)
        x,y=x-(C*gx-B*gy)/(A*C-B*B),y-(A*gy-B*gx)/(A*C-B*B)
    return F(x),F(y)
def certificate():
    v,w=newton()
    a,b=F('.01755'),F('.01792');u,z=F('.2011'),F('.2020')
    ref=energy(v,w)
    # Squared-distance convexity at a certified neighborhood; subtract 1 I.
    def dl(a,b,u,z):
        return 2*kernel(-b,2)+4*u*u*kernel(a*u,2)+4*kernel(2*a*a-1,1)+16*a*a*kernel(2*a*a-1,2)
    A=dl(a,b,u,z)-1;C=dl(u,z,a,b)-1; B=off(b,z)
    assert A>0 and A*C>B*B and a<v<b and u<w<z
    err=(grad(v,w)**2+grad(w,v)**2)/2
    r=F('8.037909620208')
    assert r<ref-err<=ref<r+F('0.000000000001')
    # Strong monotonicity of the gradient bounds distance to the unique root
    # by the norm of the residual (mu=1). Print rational enclosures.
    resid=abs(grad(v,w))+abs(grad(w,v))
    for name,center,error in [('x',v,resid),('y',w,resid),('energy',ref,err)]:
        den=10**50
        j=(center*den).__floor__()
        assert F(j,den)<center-error and center+error<F(j+1,den)
        print(name,'in',str(D(j)/D(den)),str(D(j+1)/D(den)))
    # Closed two-dimensional domain from the farthest-pair angular chart.
    # beta is half the face gap in [7/32,9/16] turns, hence cos(beta) in [-1/4,4/5].
    todo=[(F(0),F(9,40),F(-1,4),F(4,5))];count=0
    while todo:
        l,h,j,k=todo.pop();count+=1
        if l>max(abs(j),abs(k)): continue # polar pair is farthest
        if a<=l and h<=b and u<=j and k<=z: continue
        x,y=(l+h)/2,(j+k)/2;dx,dy=(h-l)/2,(k-j)/2
        # Exact sum of the ten supporting lines. The two opposed-pair
        # quadratic remainders are nonnegative; the mixed one is at worst:
        low=energy(x,y)-abs(grad(x,y))*dx-abs(grad(y,x))*dy-4*kernel(x*y,1)*dx*dy
        if low>ref: continue
        if 5*dx>dy: todo.extend(((l,x,j,k),(x,h,j,k)))
        else: todo.extend(((l,h,j,y),(l,h,y,k)))
        assert count<50000
    print('2-D sublevel cover',count,'rational rectangles; strong convexity >= 1')
    print('enclosed value',r,'< minimum <',r+F('0.000000000001'))
    print('stationary point approximations',float(v),float(w))
    print('trial upper < 8.038:',ref<F(8038,1000))
if __name__=='__main__': certificate()
