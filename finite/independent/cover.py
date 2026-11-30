"""Integer interval coverage for the five-site mixed inverse powers.

Reproduce the full certificate from this directory in PowerShell:
    $env:PROOF_BIGINT = '1'
    python cover.py --target 8.038 --reduce

The run exhausts 91,359 boxes. All energy comparisons use integers.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Run Python without -O or -OO.")

import argparse, time, os
from fractions import Fraction as F
import numpy as np

DT=object if os.getenv("PROOF_BIGINT")=="1" else np.int64
def idx(x): return np.asarray(x,dtype=np.intp)

R=1<<18  # fixed-point arithmetic for correlations and energies
N=1<<16  # angle units per turn
S=1<<13  # scalar kernel table density
G=(R+19)//20 # upper approximation to 1/20
def ceildiv(a,b): return -((-a)//b)
def lo(a,b): return (a*b)//R
def hi(a,b): return ceildiv(a*b,R)
def U(x): return ceildiv(x.numerator*R,x.denominator)
def L(x): return x.numerator*R//x.denominator

def arctan(x):
    s=sum(((-1)**k*x**(2*k+1)/(2*k+1) for k in range(22)),F(0))
    return s,s+x**45/45
a,A=arctan(F(1,5)); b,B=arctan(F(1,239))
pi_lo,pi_hi=16*a-4*B,16*A-4*b # Machin's formula
def trig():
    q=1<<27
    i=np.arange(N//4+1,dtype=DT)
    piL=int(pi_lo*q); piU=piL+2
    assert F(piU,q)>pi_hi
    x=i*(2*piL)//N
    X=ceildiv(i*(2*piU),N)
    y=x*x//q; Y=ceildiv(X*X,q)
    tl=tu=np.full_like(i,q); l=u=np.full_like(i,q)
    for k in range(1,10):
        div=q*(2*k)*(2*k-1)
        tl=tl*y//div; tu=ceildiv(tu*Y,div)
        if k%2: l=l-tu
        else: l=l+tl
        if k==9: break # degree 18 is the lower Taylor sum; degree 16 the upper
        if k%2: u=u-tl
        else: u=u+tu
    l=l//(q//R); u=ceildiv(u,q//R)
    return (np.concatenate([l[:-1],-u[:0:-1],-u[:-1],l[:0:-1]]),
            np.concatenate([u[:-1],-l[:0:-1],-l[:-1],u[:0:-1]]))
ct,CT=trig()
def cosine(a,b):
    assert np.all((a<=b)&(b-a<=N))
    minimum=np.minimum(ct[idx(a%N)],ct[idx(b%N)])
    maximum=np.maximum(CT[idx(a%N)],CT[idx(b%N)])
    minimum=np.where(ceildiv(a-N//2,N)<=(b-N//2)//N,-R,minimum)
    maximum=np.where(ceildiv(a,N)<=b//N,R,maximum)
    return minimum,maximum

# The considered upper energy 8.038 forces g<1/20. Independent Radon and
# cap inequalities below justify the domain for every configuration.
assert F(20,19)**10+F(20,19)**64/3>F(8038,1000)
assert F(9,40)**2>F(1,20) and F(97,100)**2<1-F(9,40)**2
assert (F(1,20)+F(9,40))/F(97,100)<F(29,100)
assert F(19,20)**2<1-F(29,100)**2
assert F(1,1+F(19,20))<F(13,25)
assert F(1,20)+F(29,100)**2<F(int(ct[7*N//32]),R)*F(19,20)**2
assert F(int(CT[7*N//64]),R)<F(4,5) and F(int(ct[9*N//32]),R)>F(-1,4)

def kernels():
    low=[];high=[]
    for k in range(-S,ceildiv(G*S,R)+2):
        v=F(S,S-k)
        h=v**10+v**64/3
        d=10*v**11+F(64,3)*v**65
        dd=110*v**12+F(64*65,3)*v**66
        row=(h,d,dd)
        low.append([L(x) for x in row]); high.append([U(x) for x in row])
    return np.array(low,dtype=DT),np.array(high,dtype=DT)
ft,FT=kernels()
def ker(x,n=0,upper=False):
    x=np.maximum(-R,np.minimum(x,G))
    if upper: return FT[idx(ceildiv(x*S,R)+S),n]
    key=(x*S)//R
    result=ft[idx(key+S),n]
    if n<2: result=result+lo(ft[idx(key+S),n+1],x-key*(R//S))
    return result

def bounds(box,reduce_shape=False):
    # m, first angle, then two consecutive angular gaps
    a,b=box[:,:,0].T,box[:,:,1].T
    m,M=a[0],b[0]
    angles=[(a[1],b[1]),(a[1]+a[2],b[1]+b[2]),(a[1]+a[2]+a[3],b[1]+b[2]+b[3])]
    gaps=[(a[2],b[2]),(a[3],b[3]),(N-b[2]-b[3],N-a[2]-a[3])]
    C=[cosine(*s) for s in angles]
    # first site is the one closest to the negative midpoint direction
    outside=(C[0][0]>C[1][1])|(C[0][0]>C[2][1])|(gaps[2][1] < (7*N//32))|(gaps[2][0]>9*N//16)
    fcs=np.stack([cosine(*s)[0] for s in gaps])
    cs=np.stack([s[0] for s in C]); u=np.minimum(lo(m,cs),lo(M,cs))
    tg=np.minimum(u,lo(u,L(F(19,20))))
    H=np.maximum(0,ceildiv((G-tg)*100,97)) # sqrt(1-m²) > .97
    H=np.minimum(H,U(F(29,100)))
    r=R-hi(hi(H,H),U(F(13,25)))
    tg=np.minimum(u,lo(r,u))
    outside |= np.any(tg>G,axis=0)
    us=np.minimum(u,G)
    s2=R-hi(M,M)
    A=lo(s2,ker(tg,2))-ceildiv(2*ker(us,1,True)*np.maximum(us,0),R+r)
    base=ker(2*lo(m,m)-R)+np.sum(2*ker(us),axis=0)
    plain=ker(2*lo(m,m)-R)+np.sum(2*ker(tg),axis=0)
    edges=[(0,1),(1,2),(2,0)]; weights=[]
    for (i,j),c in zip(edges,fcs):
        c=np.maximum(c,-R)
        p=np.minimum(c,G)
        edge_lower=np.minimum(c,lo(lo(r[i],r[j]),c))-hi(H[i],H[j])
        outside |= edge_lower>G
        plain+=ker(edge_lower)
        base+=ker(p)+lo(ker(p,1),c-p)
        w=ker(p,1,True); weights.append(w)
        for k in [i,j]:
            A[k]-=ceildiv(w*np.maximum(c,0),R+r[k])
    # Apply Young twice with independent diagonal scalings.  Float chooses a
    # rational scale only; every subsequent inequality uses integer arithmetic.
    def penalty(scales):
        coef=A.copy()
        for (i,j),w in zip(edges,weights):
            z=scales(i,j)
            coef[i]-=ceildiv(w*z,2*64)
            coef[j]-=ceildiv(w*64,2*z)
        return np.sum(hi(np.maximum(-coef,0),hi(H,H)),axis=0)
    simple=penalty(lambda i,j:64)
    mass=np.maximum(A,R//256)
    scaled=penalty(lambda i,j:np.maximum(1,np.minimum(4096,(64*np.sqrt(np.asarray(mass[i]/mass[j],dtype=float))).astype('int64'))))
    val=np.maximum(plain,base-np.minimum(simple,scaled))
    # Strict projection certificate on the whole box.  For a projected
    # correlation above the table ceiling this optional test simply declines.
    cmax=np.stack([z[1] for z in C])
    umax=np.maximum(hi(m,cmax),hi(M,cmax))
    edgehi=np.stack([cosine(*g)[1] for g in gaps])
    # Choose the farthest pair as poles: the Radon lemma shows that its
    # midpoint satisfies the same bound m^2<=G as the Radon pair itself.
    farlower=2*lo(m,m)-R
    for (i,j),cc in zip(edges,edgehi):
        faceupper=np.maximum(cc,hi(lo(r[i],r[j]),cc))+hi(H[i],H[j])
        outside |= faceupper<farlower
    flat=np.all(umax<=G,axis=0)&np.all(edgehi<=G,axis=0)
    diag=lo(s2,ker(tg,2))-ceildiv(2*ker(umax,1,True)*np.maximum(umax,0),R+r)
    for (i,j),cc in zip(edges,edgehi):
        wt=ker(cc,1,True)
        for k in [i,j]:
            diag[k]-=ceildiv(wt*np.maximum(cc,0),R+r[k])+ceildiv(wt,2)
    flat&=np.all(diag>0,axis=0)
    # A first-order Taylor enclosure of the planar energy, summing its
    # derivative coefficients before splitting intervals. All angular
    # displacements below are in radians.
    cen=(a+b)//2
    rad=np.maximum(cen-a,b-cen)
    rad[1:]=ceildiv(rad[1:]*U(2*pi_hi),N)
    x0=cen[0]
    lb=ker(2*lo(m,m)-R)
    grads=np.zeros_like(cen)
    for k,vec in enumerate([(1,0,0),(1,1,0),(1,1,1),(0,1,0),(0,0,1),(0,1,1)]):
        ang=sum(v*cen[j+1] for j,v in enumerate(vec))
        co,CO=ct[idx(ang%N)],CT[idx(ang%N)]
        sn,SN=ct[idx((ang-N//4)%N)],CT[idx((ang-N//4)%N)]
        rr=sum(v*rad[j+1] for j,v in enumerate(vec))
        if k<3:
            cent=lo(x0,co);coefflo=lo(x0,-SN);coeffhi=hi(x0,-sn)
            rem=hi(hi(M,rr),rr)//2+2+hi(rad[0],rr)
            rep=2
        else:
            cent=co; coefflo=-SN;coeffhi=-sn;rem=ceildiv(hi(rr,rr),2);rep=1
        p=np.minimum(cent,G); fd=ker(p,1);FD=ker(p,1,True)
        lb+=rep*(ker(p)+lo(fd,cent-p)-hi(FD,rem))
        # For interval products, include both endpoints (d>0).
        if k<3:
            dlow=np.minimum(lo(fd,co),lo(FD,co));dhigh=np.maximum(hi(fd,CO),hi(FD,CO))
            dmid=(dlow+dhigh)//2;derr=np.maximum(dhigh-dmid,dmid-dlow)
            grads[0]+=rep*dmid; lb-=rep*hi(derr,rad[0])
        dlow=np.minimum(lo(fd,coefflo),lo(FD,coefflo));dhigh=np.maximum(hi(fd,coeffhi),hi(FD,coeffhi))
        dmid=(dlow+dhigh)//2; derr=np.maximum(dhigh-dmid,dmid-dlow)
        lb-=rep*hi(derr,rr)
        for axis,v in enumerate(vec): grads[axis+1]+=rep*v*dmid
    lb-=np.sum(hi(np.abs(grads),rad),axis=0)
    val=np.where(flat,np.maximum(val,lb),val)
    if not reduce_shape: return val,outside
    # Jensen on the two reflected projected faces. Their unsigned angular
    # intervals from the midpoint direction must contain their full segment.
    alo=np.minimum(N-angles[1][1],angles[2][0]-N)
    ahi=np.maximum(N-angles[1][0],angles[2][1]-N)
    goodwidth=(ahi-alo<=N)
    lowcos,highcos=cosine(alo,np.minimum(ahi,alo+N))
    xl=np.minimum(lo(m,lowcos),lo(M,lowcos));xh=np.maximum(hi(m,highcos),hi(M,highcos))
    sin2=R-hi(np.maximum(np.abs(lowcos),np.abs(highcos)),np.maximum(np.abs(lowcos),np.abs(highcos)))
    goodF=(lo(lo(m,sin2),ker(xl,2)) > hi(np.maximum(highcos,0),ker(xh,1,True)))&(xh<=G)
    goodH=(gaps[0][0]>=N//8)&(gaps[2][0]>=N//8)&(gaps[0][1]<=3*N//8)&(gaps[2][1]<=3*N//8)
    safe=flat&goodwidth&goodF&goodH&(m>0)
    return val,outside,safe

def root():
    # m <= sqrt(1/20)<9/40; cyclic gaps lie in [7/32,9/16] turns.
    return np.array([[[0,U(F(9,40))],[7*N//32,N//2],[7*N//32,9*N//16],[7*N//32,9*N//16]]],dtype=DT)

def run(target,maximum,reduce_shape):
    queue=root(); processed=0; clocks=time.monotonic()
    assert F(target)<=F(8038,1000)
    crit=U(F(target))
    for depth in range(100):
        nextqueue=[]; keepno=0; minval=100*R
        for blocks in np.array_split(queue,(len(queue)+15999)//16000):
            out=bounds(blocks,reduce_shape)
            val,no=out[:2]
            if reduce_shape: no=no|out[2]
            if np.any(~no): minval=min(minval,int(np.min(val[~no])))
            q=blocks[(val<crit)&~no]
            keepno+=len(q)
            if not len(q): continue
            width=q[:,:,1]-q[:,:,0]
            # Increase the scale of angular gaps; f'(cos gap) is often largest.
            scores=width.copy();scores[:,0]*=1;scores[:,1]*=2;scores[:,2:]*=4
            which=np.argmax(scores,axis=1); ix=np.arange(len(q)); mid=(q[ix,which,0]+q[ix,which,1])//2
            if np.any(mid==q[ix,which,0]):
                raise RuntimeError('grid limit reached with unchecked boxes')
            q2=q.copy();q[ix,which,1]=mid;q2[ix,which,0]=mid
            nextqueue.extend((q,q2))
        processed+=len(queue)
        print(depth,len(queue),keepno,minval/R,round(time.monotonic()-clocks,2),flush=True)
        if not keepno: print('CERTIFIED',target,'on',processed,'boxes; symmetry reduction',reduce_shape,flush=True);return
        if keepno*2>maximum:
            q=np.concatenate(nextqueue);np.save('remaining.npy',q[::max(1,len(q)//20000)])
            raise RuntimeError('box budget reached with unchecked boxes')
        queue=np.concatenate(nextqueue)
    raise RuntimeError('depth limit reached with unchecked boxes')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--target',default='7.9');ap.add_argument('--max-boxes',type=int,default=250000)
    ap.add_argument('--reduce',action='store_true');args=ap.parse_args();run(args.target,args.max_boxes,args.reduce)
