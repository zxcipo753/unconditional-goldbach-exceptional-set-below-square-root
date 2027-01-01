#!/usr/bin/env python3
"""Finite inequalities for the Goldbach exceptional set, v1.2.0.

Run python3 -I -B verify.py with Python 3.9+ and assertions enabled.
Sections 5 through 8 of main.tex give the inequalities and error bounds.
No computed zero data, floating-point comparisons, network or external files.
The certificate uses integers. See the comments above CERT for the field order.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute")

S = 10**42
C = 10**9
A = Q(80,33)
cache = lru_cache(None)

def up(n,d):
    return -((-n)//d)

def ceilq(q):
    return up(q.numerator,q.denominator)

def floorq(q):
    return q.numerator//q.denominator

def expq(p,q):
    # Taylor at a point of modulus at most 1/32, then square 14 times.
    assert q>0 and abs(p)<=512*q
    den=q<<14
    l=h=a=b=S
    for i in range(1,19):
        a=a*abs(p)//(den*i)
        b=up(b*abs(p),den*i)
        if p<0 and i%2:
            l,h=l-b,h-a
        else:
            l,h=l+a,h+b
    e=2*up(b*abs(p),19*den)
    l-=e
    h+=e
    assert 0<l<=h
    for _ in range(14):
        l,h=l*l//S,up(h*h,S)
    return l,h

def ex(x):
    return expq(x.numerator,x.denominator)

def pi_bounds():
    def at(d):
        s=sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(60))
        return s,s+Q(1,121*d**121)
    l,h=at(5)
    b,t=at(239)
    return isqrt(floorq(S*S*(16*l-4*t))),1+isqrt(floorq(S*S*(16*h-4*b)))

pi0,pi1=pi_bounds()  # bounds on sqrt(pi)

@cache
def moments(i):
    # Enclose the integral J_1(i/100) between orders 281 and 280.
    assert 0<=i<=900
    v=[(pi0//2,up(pi1,2)),(S*i//200,up(S*i,200))]
    for j in range(2,282):
        l,h=v[-2]
        v.append((l*i*i//(20000*j),up(h*i*i,20000*j)))
    l=sum(p if j%2==0 else -q for j,(p,q) in enumerate(v))
    h=sum(q if j%2==0 else -p for j,(p,q) in enumerate(v[:-1]))
    assert 0<l<=h<=S
    a=[(S,S),(l,h)]
    for j in range(1,6):
        a.append(((100*a[-2][0]-i*a[-1][1])//(200*j),
                  up(100*a[-2][1]-i*a[-1][0],200*j)))
    return a[1:]

@lru_cache(250000)
def J(x,z):
    # J_(x/1000)(z/1000). Evaluate at |z|/x by positive interpolation.
    assert x>0
    i=up(100*abs(z),x)
    v=i*x-100*abs(z)
    a=moments(i)
    l,h=0,0
    for p,q in reversed(a):
        l,h=p+l*v//(100*x),q+up(h*v,100*x)
    # integral t^6 exp(-t^2) dt < 2. Taylor remainder after degree 5.
    h+=up(2*S*v**6,720*(100*x)**6)
    if z<0:
        p,q=expq(z*z,4*x*x)
        l,h=pi0*p//S-h,up(pi1*q,S)-l
    assert 0<l<=h
    return 1000*l//x,up(1000*h,x)

# Exact directed lookups for the quadrature only.
D=1<<19
def powers(q,n):
    v,w=expq(1 if q>0 else -1,abs(q))
    l=h=S
    a=[S]
    b=[S]
    for _ in range(n):
        l,h=l*v//S,up(h*w,S)
        a.append(l)
        b.append(h)
    return a,b

minus,minus_u=powers(-D//4096,400*128)
plus,plus_u=powers(D//4096,400*128)
fine,fine_u=powers(D,4095)

def eu(i):
    a,b=divmod(i,4096)
    return up((minus_u[-a] if a<0 else plus_u[a])*fine_u[b],S)

def el(i):
    a,b=divmod(i,4096)
    return (minus[-a] if a<0 else plus[a])*fine[b]//S

P=3*(1<<25)
T=10*P
cut=P//3
def grid():
    # integer K rounded above, log chord gap <= 1/9000
    nodal={}
    for first,last in [(0,cut),(cut+24,T)]:
        i=first
        while i<last:
            c=0 if i<cut else max(up(4*i,P)+1,4+up(P,i-cut))
            k=7+up(c*c,4)
            h=min(last-i,isqrt((8*P*P)//(9000*k)))
            assert h>0 and k*h*h*9000<=8*P*P
            if i>cut:
                assert c*P>=4*(i+h) and (c-4)*(i-cut)>=P
            nodal[i]=nodal.get(i,0)+h
            i+=h
            nodal[i]=nodal.get(i,0)+h
    return [(i,i*i,w,max(i-cut,0),i+cut) for i,w in nodal.items()]
mesh=grid()

@cache
def integral(h,x,y,m,s):
    assert 0<y<=x<=1300 and 0<=s<=h<=4000 and m>=0
    if not m and x==y:
        return J(x,s-2*h)[1]
    # integrate F / (R+m omega). F rounded up, R rounded down.
    den=(1000*P)**2
    a,b,c,d=x*x*D,h*1000*P*D,(x*x-y*y)*D,(h-s)*1000*P*D
    tot=0
    for i,j,w,p,q in mesh:
        f=eu(-((a*j-b*i)//den))
        g=el((c*j-d*i)//den)+m*p*S//q
        assert g>0
        tot+=up(w*f*S,g)
    v=up(tot*9000,2*P*8999)+up(384*S,P)
    a,b=2*x*x-y*y,1000*(2*h-s)
    assert 20*a>b
    return v+up(10**6*expq(-100*a+10*b,10**6)[1],20*a-b)

@cache
def target(t):
    return expq(-A.numerator*t,1000*A.denominator)[1]

XW=(Q(1,3),Q(1,16),Q(1,6),Q(1,9))
XZ=(Q(1,3),Q(29,1000),Q(84,1000),Q(54,1000))
OLD_Z=(Q(1,3),Q(3,100),Q(17,200),Q(11,200))
XV=(0,Q(1,36),Q(1,12),Q(1,18))

def params(spec):
    b,x,y,z=spec
    d=Q(1,20) if spec==XZ else Q(0)
    energy=(Q(1,2)+(Q(1,3)+x)/y)*(1+d*d)-d/2
    return Q(1,3)+x+y,z,2*(b+Q(1,3)+3*x+y+z),energy/(x*z)

@cache
def det(spec,t):
    r,z,k,c=params(spec)
    u=Q(t,1000)
    def B(v):
        s=ex(-v*u)[0]
        return ceilq((S-ex(-2*v*u)[0])/(6*u)+(S-s)**2/(S*u*u))
    den=ceilq(c*(isqrt(B(r)*B(z))+1))
    return ex(-k*u)[0]*S//den

# Integer keys in the interval loop avoid repeatedly hashing rational tuples.
@cache
def local_det(t):
    return det(XV,t)

@cache
def global_det(t):
    return det(XW,t),det(XZ,t)

def pos(x):
    return max(0,x)

@lru_cache(200000)
def loc(x,h,t):
    if t-h>9*x:
        return 0
    return pos(6*J(x,t-h)[0]-S)**2*S//(6*J(x,-h)[1])**2

@cache
def shift_tail(t):
    return (110*local_det(t)+50*loc(2100,4000,t)+9*loc(2350,5000,t))//1100

# Each penalty line has the lower bound on the minimum, quotient shift,
# y, auxiliary width pair, multiplier and bound (hundredths).
PEN={}
for line in """
100 1200 700 800 650 0 557
100 1200 800 800 650 0 410
100 1200 900 800 650 0 316
100 1200 1000 750 600 0 252
100 1500 700 650 450 2 2092
100 1500 800 650 450 2 1559
100 1500 900 650 450 2 1211
100 1500 1000 650 450 2 970
100 1800 700 600 400 8 6728
100 1800 800 600 400 8 5024
100 1800 900 600 400 8 3910
100 1800 1000 550 400 8 3134
100 2100 700 550 400 32 26927
100 2100 800 550 400 32 20040
100 2100 900 550 400 32 15589
100 2100 1000 550 400 32 12494
250 1200 700 850 750 0 516
250 1200 800 850 750 0 373
250 1200 900 850 750 0 286
250 1200 1000 850 700 0 226
250 1500 700 750 450 1 1787
250 1500 800 750 450 1 1336
250 1500 900 750 600 2 1033
250 1500 1000 750 550 2 818
250 1800 700 700 650 8 5970
250 1800 800 700 550 8 4295
250 1800 900 700 550 8 3282
250 1800 1000 650 500 8 2598
250 2100 700 600 600 32 24416
250 2100 800 650 550 32 17077
250 2100 900 600 500 32 12959
250 2100 1000 600 500 32 10201
400 1200 700 850 800 0 489
400 1200 800 900 800 0 350
400 1200 900 900 800 0 265
400 1200 1000 900 800 0 208
400 1500 700 850 650 1 1466
400 1500 800 850 650 1 1084
400 1500 900 800 600 1 838
400 1500 1000 800 600 1 667
400 1800 700 700 450 4 4778
400 1800 800 700 450 4 3603
400 1800 900 700 450 4 2820
400 1800 1000 700 450 4 2270
400 2100 700 650 550 16 14969
400 2100 800 650 500 16 10956
400 2100 900 650 500 16 8440
400 2100 1000 650 500 16 6721
550 1200 700 950 900 0 465
550 1200 800 950 900 0 333
550 1200 900 950 900 0 251
550 1200 1000 1000 900 0 196
550 1500 700 900 600 0 1177
550 1500 800 900 600 0 875
550 1500 900 900 600 0 680
550 1500 1000 900 600 0 545
550 1800 700 800 650 4 4006
550 1800 800 800 600 4 2930
550 1800 900 800 600 4 2251
550 1800 1000 800 600 4 1789
550 2100 700 700 700 16 13907
550 2100 800 750 650 16 9584
550 2100 900 750 600 16 7259
550 2100 1000 750 600 16 5718
""".strip().splitlines():
    aa,ss,yy,x0,y0,m0,val=map(int,line.split())
    PEN[aa,ss,yy]=x0,y0,m0,val

@cache
def penalty(s,y,a,t0,kind):
    if s==a:return 0
    assert a<s
    if s<=t0:
        assert kind!='H'
        return (1 if kind=='R' else 2)*(J(y,a-s)[1]-J(y,0)[0])
    base=max(i for i in (100,250,400,550) if i<=a)
    x0,y0,m0,v=PEN[base,s,y]
    return validate_penalty(base,s,y,x0,y0,m0,v)

@cache
def validate_penalty(a,s,y,x0,y0,m0,val):
    assert a<s and (s-a)%5==0 and val>=0
    v=Test(('H',a,a,a,a),(a,x0,y0,m0,0,1,a))
    for t in range(a,s,5):
        assert 100*(J(y,t-s)[1]-J(y,0)[0])<=val*v.first(t+5),(a,s,y,t)
    return val*S//100

class Test:
    def __init__(self,head,row):
        kind,a,b,t0,t1,*_=head
        h,x,y,m,mark,w,s=row
        self.h,self.x,self.w,self.mark=h,x,w,mark
        self.I=integral(h,x,y,m,s)
        self.D=J(y,-s)[1]+m*J(x,-h)[1]+penalty(s,y,a,t0,kind)
        assert self.D>=J(x,0)[1] and 3*self.D>=S and w>0
        self.d=6*self.D-S
        self.B=self.I*self.d
        self.C2=6*self.I*S
        self.memo={}
        self.offset=0
        if mark:
            assert mark=={'A':2,'R':1,'T':3}[kind]
            assert h<=(a if kind=='T' else t1)
            mult=1+(1+Q(S,self.d))**2 if mark==3 else Q(mark)
            r=self.resp(b)
            assert r>0 and r*r>self.C2
            den=6*self.B+mult*self.C2
            frac=1-mult*r*r/den
            assert 0<frac<1
            self.offset=ceilq(mult*r*self.C2/den)
            self.C2=ceilq(self.C2*frac*(6*self.B)/den)
            self.B=ceilq(self.B*frac)
        self.cut=self.C2*(self.d+S)**2
        self.den=6*self.B*self.d*self.d
    def resp(self,t):
        v=self.memo.get(t)
        if v is None:
            v=6*J(self.x,t-self.h)[0]-S
            self.memo[t]=v
        return v
    def tilted(self,t,l,z):
        # z/512 in [0,1.5], x in [1.1,1.3].
        assert self.h>l and 1100<=self.x<=1300 and self.x%50==0 and self.h-l<=900
        loss=up(18*S*(self.h-l)*z,10000*512)
        return pos(pos(self.resp(t)-self.offset-loss)**2-self.C2)*S//(6*self.B)
    def first(self,t):
        return pos(pos(self.resp(t)-self.offset)**2-self.C2)*S//(6*self.B)
    def extra(self,t,r0):
        value=self.d*self.resp(t)+S*r0-(self.d+S)*self.offset
        if value<=0:
            return 0
        num=value*value-self.cut
        return num*S//self.den if num>0 else 0

def local_weight(kind,a,l,r,n):
    if kind in ('A','B'):
        x=850 if kind=='A' else 900
        D=J(x,-a)[1]
        z0=6*J(x,r-a)[0]-S
        # R,z0 in units of 1/(6S). Local real-part test.
        B=18*D*D
        c2=3*D*S
        assert z0>0 and z0*z0>c2
        off=up(z0*c2,B+c2)
        den=B-B*z0*z0//(B+c2)
        assert den>0
        sub=up(S*c2,B+c2)
        def fresh(t):
            if t-a>9*x:
                return 0
            z=6*J(x,t-a)[0]-S
            return pos(pos(z-off)**2*S//den-sub)
        initial,low,g,high=(1070 if a<500 else 1290,686,44,270) if kind=='A' else (1440,780,40,180)
        unused=S-loc(initial,l,r)
        assert unused>0
        def ell(t):
            return (low*S*loc(initial,l,t)//unused+g*shift_tail(t)+high*fresh(t))//1000
    elif kind in ('R','T'):
        x,g=(1310,200) if kind=='T' else ((1200,300 if a<90 else 90) if a<190 else (1480,31))
        unused=S-n*loc(x,l,r)
        assert unused>0
        def ell(t):
            return ((1000-g)*S*loc(x,l,t)//unused+g*shift_tail(t))//1000
    elif n and r>805:
        assert n==1 and 750<=l<4200
        x=min(2450,1550+50*((l-750)//100))
        g=35
        d=6*J(x,-l)[1]
        rr=6*J(x,0)[0]-S
        def ell(t,z=0):
            v=pos(6*J(x,t-l)[0]-S)
            return (965*958*v*(512*v+z*rr)*S//(512*d*d)+35000*shift_tail(t))//1000000
    else:
        x=1400 if n==2 else 2450 if not n else 1500 if l<680 else 1340+(3*(l-680)+5)//10
        g=90 if not n else 32 if l<680 else 33
        f=0 if not n or l<680 or n==2 or l>=1650 else 20 if l>=1200 else 45 if l>=750 else 67
        def ell(t):
            return ((1000-f-g)*loc(x,l,t)+g*shift_tail(t)+f*loc(850,l,t))//1000
    return ell,g


nchecks=nbins=nrect=0
def check_case(head,rows):
    global nchecks,nbins
    kind,a,b,t0,t1,step,gap,allow,w,z=head[:10]
    assert min(allow,w,z)>=0 and 0<step<=50 and gap>0 and w+z>0
    assert t0<=t1<=4000 and a<=t0 and a<=b
    cost=allow+w+z+sum(row[5] for row in rows)
    assert cost<999900000 and (kind!='H' or not allow)
    tests=[Test(head,t) for t in rows]
    def band(mode,l,r,n,start):
        global nchecks,nbins
        nbins+=1
        ell,v=local_weight(mode,a,l,r,n)
        active=not mode and n and r>805
        assert 0<l<=r and 0<start<=4200 and n in (0,1,2)
        p=n*target(l)
        leader=mode in ('A','T','R')
        H=0 if not leader else allow*S//(2 if mode=='A' else 1)
        H+=n*(w*det(XW,r)+z*det(XZ,r))
        terms=[]
        tilted=[]
        for j in tests:
            late=active and l<j.h<=l+900 and j.x>=1100
            if late:
                assert 1100<=j.x<=1300 and j.x%50==0
                tilted.append(j)
            elif n and not (j.mark and leader) and j.h<=(start if n==1 else l):
                H+=j.w*j.first(r)
                if n==2:H+=j.w*j.extra(r,j.resp(r))
            if j.h<=l:
                top=4200
                r0=j.resp(r) if n else None
                if n:
                    while top>=start+250 and not j.extra(top-250,r0):
                        top-=250
                terms.append((top,j,r0))
        terms.sort(key=lambda part:-part[0])
        if tilted:
            # Polygon below the charge on the mark. Tangents at midpoints.
            def polygons(parts):
                m=768//parts
                out=[]
                for i in range(parts):
                    z1=i*m;z2=z1+m
                    a1=a2=H
                    for j in tilted:
                        d=up(18*S*(j.h-l),10000*512)
                        W=j.resp(r)-j.offset
                        y=W-d*(z1+z2)//2
                        if y<=0 or y*y<=j.C2:continue
                        c=y*y-j.C2
                        a1+=j.w*((c+y*d*m)*S//(6*j.B))
                        a2+=j.w*((c-y*d*m)*S//(6*j.B))
                    if i:out[-1]=min(out[-1],a1)
                    else:out.append(a1)
                    out.append(a2)
                return [(S-ell(r,i*m),h//C) for i,h in enumerate(out)]
            marks=polygons(8)
        else:
            marks=[(S if mode else S-n*ell(r),H//C)]
        assert all(0<u<=S and S*h>=p*p for u,h in marks),(head,l,'base')
        # Delete vertices dominated in both coordinates.
        marks=[(u,h) for i,(u,h) in enumerate(marks)
               if all(h<h0 for u0,h0 in marks[:i])]
        def good(t1,t2,tail=False):
            global nchecks
            nchecks+=1
            e0=ell(t2) if not tail else v*local_det(t2)//10000
            assert e0>0
            f=target(t1)
            def corners(e,g):
                global nrect
                nrect+=1
                pf=p*e
                for u,h in marks:
                    if (pf+u*f)**2>S*e*(h*e+u*g):return False
                return True
            if corners(e0,0):return True
            if tail and n:return False
            dw,dz=global_det(t2)
            x=w*dw+z*dz
            for top,j,r0 in terms:
                if t2>top:break
                x+=j.w*(j.first(t2) if r0 is None else j.extra(t2,r0))
            if not tilted or t2>4200:return corners(e0,x//C)
            if corners(e0,x//C):return True
            # In z use monotonicity. Only bisect a z interval if its left
            # endpoint passes and the rectangle test has failed.
            def G(z3):
                return (x+sum(j.w*j.tilted(t2,l,z3) for j in tilted))//C
            if not corners(e0,G(0)):return False
            def testz(i,u,e,g):
                if corners(e,g):return True
                if u-i==1:return False
                mid=(i+u)//2
                return testz(i,mid,e,G(mid)) and testz(mid,u,ell(t2,mid),g)
            return testz(0,768,e0,G(768))
        def cover(i,j):
            if good(i,j):return
            if j-i==1:
                raise AssertionError(('interval',head,mode,l,r,start,i,j))
            mid=(i+j)//2
            cover(i,mid)
            cover(mid,j)
        cover(start,14000)
        assert good(14000,14000,True),(head,l,'tail')
    if kind!='H':
        band(kind,a,b,2 if kind=='T' else 1,t1)
    for l in range(t0,4200,step):
        r=min(l+step,4200)
        if r>805:
            band('',l,r,1,l)
            continue
        def excluded(t):
            return 3*J(1450,-r)[1]+S<3*(J(1450,0)[0]+J(1450,t-r)[0])
        lo,hi=l,2000
        while hi-lo>1:
            mid=(lo+hi)//2
            if excluded(mid):lo=mid
            else:hi=mid
        assert lo==l or excluded(lo)
        band('',l,r,1,lo)
        band('',l,r,2,secondary(r))
        if kind!='R' or not reverse(a,b,r):
            band('B',l,r,1,l)
    band('',4200,4200,0,4200)
    return cost

def parse():
    data=[]
    for line in CERT.strip().splitlines():
        fields=line.split()
        if not fields: continue
        if fields[0] in ('H','T','A','R'):
            assert len(fields)==16
            data.append(((fields[0],*map(int,fields[1:])),[]))
        else:
            assert len(fields)==7
            data[-1][1].append(tuple(map(int,fields)))
    return data

def repulsion(x,h,b,same):
    # h in thousandths and b in ten-thousandths
    d=J(x,-h)[1]-10*J(10*x,b-10*h)[0]
    assert d>0
    assert 6*(1+same)*d+(3-same)*S<6*J(x,0)[0],(x,h,b,same)

def first_floor(a,x,v,together):
    # |sum v_i z^i|^2
    c=[(2 if j else 1)*sum(v[i]*v[i+j] for i in range(len(v)-j))
       for j in range(len(v))]
    j,d=J(x,0)[0],J(x,-a)[1]
    cost=sum(c[1::2] if together else c[1:])
    assert c[1]*j>c[0]*d+Q(cost*S,6)
    for i in ([2,4] if together else [3,4]):
        assert (c[i-1]+(c[i+1] if i+1<len(c) else 0))*j>c[i]*d

def poly(kind,local,b,H,x,c,d):
    assert kind in ('A','T') and x>0 and c>0 and d>=0
    v=[d,c,100,c,d]
    den=sum(z*z for z in v)
    p,q,r,s=[2*sum(z*y for z,y in zip(v,v[i:])) for i in range(1,5)]
    J0=J(x,0)[0]
    D=J(x,-b)[1]
    assert p*D<2*den*J0
    assert all(not v or v*D<u*J0 for u,v in ((p,q),(q,r),(r,s)))
    K=2*den+4*(p+q+r+s)
    if kind=='T':
        K-=2*(q+s)
        if local:K-=2*(p+r)
    elif local:K-=p
    assert 12*(den*D-p*J0-den*J(x,H-b)[0])+K*S<0,(kind,local,b,H,x,c,d)
    return H

@cache
def secondary(r):
    for b,H,x,c,d in [(650,1796,1300,64,4),(700,1680,1330,62,3),(750,1580,1360,64,1),
                      (800,1490,1420,62,0),(805,1411,1420,62,0)]:
        if r<=b:return poly('T',True,b,H,x,c,d)
    raise AssertionError(r)

def reverse(a,b,r):
    for x in range(800,1151,50):
        j=J(x,r-a)[0]
        d=J(x,-a)[1]
        w=J(x,b-a)[0]
        for c in (45,50,55,60,65):
            den=10000+2*c*c
            p,q=400*c,2*c*c
            if q*d<p*j and 6*den*d+(den+2*p+2*q)*S<6*(p*j+den*w):return True
    return False

def coverage(data):
    first_floor(286,635,[214,503,634,503,214],False)
    first_floor(448,910,[149,391,570,570,391,149],True)
    # Compare the degree-four tests at the two v1.1.0 endpoints (section 7.4).
    poly('A',False,296,1363,640,66,7)
    poly('A',True,296,1809,700,66,7)
    poly('T',False,452,1167,880,66,3)
    poly('T',True,452,2570,1060,68,10)
    assert [h[:5] for h,_ in data if h[0]=='H']==[('H',650,650,650,650)]
    def tilted(x,b,h,m):
        d=J(x,-h)[1]-J(x,b-h)[0]
        return 6*m*d+(4-m)*S<6*J(x,0)[0]
    for k,start in [('A',286),('T',448),('R',15)]:
        for (mode,a,b,t,h,*rest),_ in (p for p in data if p[0][0]==k):
            assert a==start and b>a and h>=t>=a
            if k=='R':
                assert t==a or any(tilted(x,b,t,1) for x in range(900,1600,50))
                assert any(3*J(x,-b)[1]+S<3*(J(x,0)[0]+J(x,h-b)[0]) for x in range(1000,1501,50)) or any(tilted(x,b,h,2) for x in range(1200,2501,50))
            else:
                poly(k,False,b,t,*rest[-6:-3])
                poly(k,True,b,h,*rest[-3:])
            start=b
        assert start==650
def tiny():
    assert expq(921,100)[1]<10000*S
    for r,g,m in [(Q('1.035'),Q('.94'),1),(Q('.73'),Q('1.3'),2)]:
        L=Q('9.21')
        assert r*g<1
        assert m*ex(-(1-r*g)*L)[1]/(g*L)**2+Q((4-m)*S,6)<r*S/2
    v,z=params(XV)[2],params(XZ)[2]
    assert Q('1.3')*(A-v)>1 and Q('.94')*(2*A-v-z)>1
    assert 11970<=1300*L and 8650<=940*L
    y=Q(target(11970),det(XV,11970))
    d=Q(target(8650)**2,det(XV,8650)*det(XZ,8650))
    assert 2*A*A/10000+(2*y+d)*Q(expq(921,100)[1],S)<2*A-1
    a=1
    for b,t,h in [(2,7050,10420),(4,6630,9760),(8,6190,9060),(15,5760,8390),
                  (30,5270,7610),(60,4730,6760),(90,4400,6230),(120,4160,5840),
                  (150,3960,5530)]:
        assert h>=t>=3000 and h>=5500 and b<=500
        repulsion(1510,t,b,0)
        repulsion(2300,h,b,1)
        def ratio(i,j,pair):
            v=local_det(j)
            if pair:
                l=loc(3500,t,j) if i<j else 0
                return Q(100*target(i)**2,det(XZ,j)*(33*v+67*l))
            x,s,g=(3700,7000,80) if h>=7000 else (3250,5500,40)
            l=loc(x,s,j) if i<j else 0
            return Q(600*target(i),6*g*v+(100-g)*l)
        def bound(h,pair):
            peak=max([ratio(i,i+10,pair) for i in range(h,14000,10)]
                     +[ratio(14000,14000,pair)])
            detonly=Q(target(h),det(XV,h))
            if pair:detonly*=Q(target(h),det(XZ,h))
            return min(peak,detonly)
        p=Q(ex(-A*Q(a,10000))[1],S)
        assert (p+bound(h,False))**2+bound(t,True)<1-Q(a,20000),(a,b)
        a=b
    assert a==150

# 1/M steps on both axes
M=20
K=40*M
@cache
def arm(x,u):
    # ∫t^2 exp(-x²t²-ut) at x,u in milli
    return ceilq(((2*x*x+u*u)*J(x,u)[1]-u*1000*S)*Q(1000000,4*x**4))
@cache
def tr(x,u):
    # J_x((u+i v)/1000) as v increases in steps 1000/M
    assert x>=1100 and -11*x<=5*u and abs(u)<=8000
    f=J(x,u)
    assert f[1]-f[0]<S//10**8
    h=1000//M
    b,c=f[0],0
    tab=[b]
    for v in range(0,40000,h):
        # T_(n+1) = [ ih (u+iv) T_n - h² T_(n-1) ] /(2x²(n+1)).
        # T1 needs -1000*ih/(2x²)
        a0,a1=b,c
        p0,p1=0,0
        for n in range(1,13):
            d=2*x*x*n
            r=(((-v*a0-u*a1)*h-p0*h*h)//d)
            t=(((u*a0-v*a1-(1000*S if n==1 else 0))*h-p1*h*h)//d)
            b+=r;c+=t
            p0,p1,a0,a1=a0,a1,r,t
        tab.append(b)
    return tab
@cache
def err(x,u,i):
    if 1000*i<=M*max(0,-u):return arm(x,u)
    return min(arm(x,u),up(6*S*10**9,(i*(1000//M)+min(u,0))**3))
def balance():
    # Upper bounds for the adverse global response divided by the overshift.
    K0=[0]*K
    for x in range(1100,1301,50):
        B=tr(x,0)
        assert J(x,-900)[1]<2*B[0]
        old=[0]*K
        for u in range(50,901,50):
            R=J(x,-u)[1]-S//6
            tab=tr(x,-u)
            P=[up(R*(f+S//10**7),2*B[0])+S//10**7-g for f,g in zip(B,tab)]
            for i in range(K):
                e=err(x,-u,i)
                vb=up(R*err(x,0,i),2*B[0])+e
                val=max(P[i],P[i+1])+up(vb,8*M*M)
                now=pos(up(1000*val,u))
                more=up(e,2*M) if u==50 else up(1000*e,8*M*M*(u-50))
                K0[i]=max(K0[i],max(now,old[i])+more)
                old[i]=now
    # Row bound with exponential parameter 5, self term removed.
    for i,z in enumerate(K0):
        for p in (Q(23,4),Q(9)):
            assert z*(p+Q(i+1,M)**2/p)*(Q(1,6)+Q(1,5)-Q(5,46))<=Q(45,100)*S,i
    assert 1+24*Q('1.3')**2*40**2/Q('39.1')**4<Q('1.04')
    assert Q('1.04')*(9*Q(1,1600)+Q(4,23))*(Q(1,6)+Q(1,5)-Q(5,46))<Q('.45')
    # Local kernels. l varies by .05. The width changes only at the
    # specified thresholds and is held fixed throughout each rectangle.
    for x in range(1550,2451,50):
        h0=750+(x-1550)*2
        step=50
        R=J(x,0)[1]-S//6
        ulist=list(range(0,901,step))
        g=tr(x,8000)
        for l in range(h0,4200 if x==2450 else h0+100,step):
            d=J(x,-l)[0]-up(3*J(x,8000)[1],5)
            D=J(x,-l-step)[1]-3*J(x,8000)[0]//5
            assert 0<d<=D and 6*J(x,900)[0]>S
            # ID/J_x(-b)^2, where b is the local tilt, only needed
            # at the actual left endpoints. Check all thousandths.
            for b in range(l,l+step):
                j0=J(x,-b)[1]
                f=j0
                for n in range(1,25):
                    t=8000*n+(n-1)*b
                    j=J(x,t)[1] if t<=9*x else up(1000*S,t)
                    f+=up(j*3**n,5**n)
                f+=up(S*3**25*5,5**25*2)
                assert 958*f*(j0-3*J(x,8000)[0]//5)<=1000*J(x,-b)[0]**2,(x,b)
            g1,g2=tr(x,-l),tr(x,-l-step)
            for i in range(K):
                e=err(x,-l-step,i)
                o=max(g1[i],g1[i+1],g2[i],g2[i+1])-3*min(g[i],g[i+1])//5+up(2*e+err(x,8000,i),8*M*M)+S//10**6
                A0=up(S*o,d if o>0 else D)
                mn=10*S
                for u in ulist:
                    H=tr(x,u)
                    U=J(x,u)[1]-S//6 if A0>=0 else J(x,u)[0]-up(S,6)
                    mn=min(mn,2*min(H[i],H[i+1])-up(U*A0,S))
                # Interpolate both coordinates of 2 Re J. The real J
                # multiplied by A0 varies in u, with either sign of A0.
                low=mn-up(4*err(x,0,i)+up(abs(A0)*arm(x,0),S),8*M*M)-S//10**6
                assert 3*low*S>=10*K0[i]*R,(x,l,i,low,K0[i])
            # v >= 40. Bound v² Re G from above by -tail.
            X=Q(x,1000)
            p,q=Q(l,1000),Q(l+step,1000)
            tail=p/(1+(q/40)**2)+Q('4.8')/(1+Q(8,40)**2)-24*X*X*(q*40**2/(40-q)**4+Q('4.8')/1600)
            tail-=Q(1600*J(x,0)[1]*ex(-Q(400)/(X*X))[1],S*S)
            assert 3*(J(x,900)[0]-up(S,6))*tail*S>=10*Q('1.04')*R*D,(x,l)
    print('Shifted global losses, local gains and frequency tails passed.',flush=True)

def uniform(x,h,base,budget,lossmax,single=False):
    # Exponential parameter 10. The earlier range for single is [0,.05].
    D=J(x,-h)[0]
    assert (1+lossmax)**2<=budget
    for s in range(h, h-50 if single else 0,-50):
        T=tr(x,-s)
        U=tr(x,50-s)
        L=base(h-s+50)
        assert L>0
        if not single:
            assert (6*J(x,-s)[1]-S)**2*S<=(budget-(1+lossmax)**2)*L*(6*D)**2,(x,s,'early')
        # factor (h+16+v²/(h+10))*4/15
        den=h+10000
        for i in range(K):
            loss=pos(-min(T[i],T[i+1],U[i],U[i+1])+up(2*err(x,-s,i),8*M*M)+S//10**6)
            m=(h+16000)*den+(50*(i+1))**2
            assert loss**2*S*S*m*4*lossmax.denominator**2 <= (D*L*lossmax.numerator)**2*15*1000*den,(x,s,i)
        loss=up(2*s*S,1000*(40*1000-s)**2)*10**6
        assert loss**2*S*S*((h+16000)*den+40000**2)*4*lossmax.denominator**2 <= (D*L*lossmax.numerator)**2*15*1000*den,(x,s,'far')

def shifted():
    uniform(2100,4000,lambda l:loc(1370,0,l),11,Q(8,5))
    uniform(2350,5000,lambda l:(209*loc(1100,0,l)+loc(2100,4000,l))//220,50,Q(43,10))
    for x,h in ((3250,5500),(3700,7000)):
        uniform(x,h,lambda l:S,6,Q(1),True)
    print('Four local shift estimates and their infinite tails passed.',flush=True)

def scales():
    s=Q(55,100)
    assert A*s*3==4 and 1-s==Q(45,100)<Q(47,100)
    assert [params(k)[2] for k in (XW,XZ,XV)]==[Q(163,72),Q(107,60),Q(10,9)]
    r,z,k,c=params(XZ)
    b,x,y,_=XZ
    assert params(OLD_Z)[2]-k==Q(1,100)
    slopes=[Q(19,20)/y,Q(21,20)/y]
    assert sum(slopes)*y/2==1
    # Integrate (r-t) times the squared slope on each half.
    energy=sum(m*m*y/2*(r-(2*i+1)*y/4) for i,m in enumerate(slopes))
    assert energy/(x*z)==c==Q(302433125,98658)
    assert energy<(r-y/2)/y
    # Taylor propagation and rounding allowances from section 8.4.
    assert M==20 and K==800 and 8**2+40**2<=41**2
    h=Q(1,M)
    assert (h*41+h*h)/(2*Q('1.1')**2)<1
    assert Q('41.25')/(4*Q('1.1')**2)<9
    assert h**13*Q(ex(Q('2.42'))[1],S)*64*720/6227020800<Q('1e-20')
    assert Q(expq(9,1)[1],S)*(2*h)**13/(1-2*h)<Q('1e-8')
    # (1+e)^K <= 1/(1-Ke) for Ke<1, by Bernoulli's inequality.
    assert (Q('1e-8')+K*(Q('1e-20')+Q(156,S)))/(1-K*Q('1e-8'))<Q('1e-7')
    for k in (XW,XZ,XV):
        r,z,a,_=params(k)
        assert r+z<=a and a<A
    assert Q(25,4)+2<9
    assert 2*Q(130,100)**2<Q(4) and 4*Q(130,100)**2<Q(7)
    assert 2*J(900,0)[0]>J(900,-650)[1]
    assert expq(272,100)[1]<16*S
    # Fixed modulus. All the bounds tested against k*d are affine in d.
    k=Q('2.575')
    assert 3/(1+Q('.166'))<=k
    assert 1<k*(Q('.5')-Q('.01'))
    for m,rr in [('.75',['0','.10']),('.855',['.10','.166'])]:
        m,y=Q(m),Q('1.2875')
        for x in rr:
            d=Q(x)
            assert 8*d-2<0
            assert max(2*y*d,1+m*(8*d-2),Q(1,3)+2*m/3+Q(4,3)*y*(d-Q(1,2)),
                       1+2*m/3+Q(8,3)*y*(d-Q(1,2)))<=k*d
    # Moving families. The height is charged only once on quotients.
    cap=Q('.552')
    lam0=Q('.001')
    rows=[('.570','1.140','3.5','.01'),('.280','.558','1.7','.552'),
          ('.140','.278','.86','.00001'),('.140','.002','.31','.00001')]
    for u,v,c,t in rows:
        assert 2*(Q(u)+Q(v)+8*lam0)<Q(c) and Q(v)>Q(t)
    for m,r in [(Q('.57'),2*cap+Q('.01')),(Q('1.14'),4*cap+Q('.01')),
                (Q('.28'),cap),(Q('.558'),2*cap)]:
        assert m>(Q('.5')+Q('.0001'))*r+Q('.0003')+Q('1e-5')
    for r,z in [(cap,Q('.14')),(2*cap,Q('.278')),(Q('.0001'),Q('.002'))]:
        g=(z-r/4)/4
        eps=min(Q('.005'),g/r)
        assert g>0 and z-g>max(z/2,r*(Q(1,4)+eps))
    # Window test at exponent .45, including the spectral discard.
    # b bounds b_star from above. Below, nu, lam and h are ratios to b_star.
    b=Q('1e-7')
    d,a,e,w=map(Q,('.7758','.2248','.45','.0003'))
    assert k*d==Q('1.997685') and k*d+d*Q('.0005')+Q('.0015')<2
    assert 1-a+2*w==d
    assert Q('.28')<2*a<e and e-2*a>w
    nu,lam,h=Q('1e-8'),Q('.0001'),Q('.000001')
    assert 2*lam<Q('.001')<Q('.0015')
    assert 2*Q('1.7')*h+12*nu<lam
    assert Q('.25')*h>10*nu
    assert 2*Q('.72')-e+2*nu*b<1-w
    assert cap+e>1+Q('2e-6')+2*nu*b+w
    assert cap+4*Q('.005')+Q('.0002')+Q('2e-6')<Q('.58')
    assert Q('1.7')*b<Q('1e-6') and (k*d+d*Q('.0005'))*b<Q('1e-6')
    assert cap+Q('.005')+Q('.0001')<Q('.75')
    assert a>w+Q('.0001')+Q('.005')+Q('2e-6')
    assert Q('.005')/4>Q('2e-6') and w>12*nu*b and lam>12*nu
    # Trimming and moving real-zero comparison.
    assert 2*Q('1.7')+Q('.6')<20*Q('.45')
    assert Q('.86')+Q('.31')<2 and 1-Q('.31')>Q('.6')
    assert Q('.58')*Q('1.6')<1 and 4*cap/8<Q('.56')/2
    assert Q('.69')*Q('1.6')>1 and Q('.83')*Q('1.6')>1
    assert Q('.75')*s>Q('.2') and s==1-e<cap
    assert Q(47,100)-(1-s)==Q(2,100)
    print('Density, Fourier and real-zero exponent checks passed.',flush=True)

def precision_examples():
    # Coefficient precision on the entire substituted ball versus
    # the value and derivative at its center. No sampling hypothesis.
    from itertools import combinations_with_replacement
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j]+=u*v
        return out
    def minus(a,b):
        assert len(a)==len(b)
        return [u-v for u,v in zip(a,b)]
    cases=0
    for p,m in [(3,2),(5,1),(5,2),(7,2),(11,1)]:
        base=p**m
        for x in range(base):
            table=[]
            for tup in combinations_with_replacement(range(1,6),3):
                if any((x+u)%p==0 for u in tup):
                    continue
                num,den=[0],[1]
                for v in tup:
                    fac=[x+v,base]
                    num=minus(mul(num,fac),[-u for u in den]+[0])
                    den=mul(den,fac)
                inv=[pow(x+v,-1,base*p) for v in tup]
                table.append((num[:-1],den,sum(inv),sum(v*v for v in inv)))
            for i,(a,b,f,g) in enumerate(table):
                for c,d,h,j in table[:i+1]:
                    diff=minus(mul(a,d),mul(c,b))
                    assert all(v%base==0 for v in diff)==((f-h)%base==0)
                    assert all(v%(base*p)==0 for v in diff)==((f-h)%(base*p)==0 and (g-j)%p==0)
                    cases+=1
    assert cases==28260
    print(cases,'coefficient-precision checks passed.',flush=True)

def lift_examples():
    """Finite checks of the phase and cancellation in §3.4 only."""
    from itertools import combinations_with_replacement
    from collections import Counter
    from math import prod
    tuples=list(combinations_with_replacement(range(1,5),3))
    results=Counter()
    for p,m,odd in [(5,1,0),(5,1,1),(5,2,1),(7,1,1)]:
        base=p**m
        order=base*p**odd
        q=base*order
        half=pow(2,-1,order)
        for x in range(base):
            values={}
            for a in tuples:
                if any((x+b)%p==0 for b in a):
                    continue
                inv0=pow(prod(x+b for b in a),-1,q)
                first=sum(pow(x+b,-1,order) for b in a)
                deriv=-sum(pow(x+b,-1,p)**2 for b in a)
                phases=[]
                for t in range(order):
                    unit=inv0*prod(x+b+base*t for b in a)%q
                    assert (unit-1)%base==0
                    v=(unit-1)//base
                    phase=(v-base*v*v*half)%order
                    assert phase==(t*first+base*t*t*half*deriv)%order
                    phases.append(phase)
                values[a]=(first,deriv,phases)
            for a,b in combinations_with_replacement(values,2):
                r,d,f=values[a]
                u,e,g=values[b]
                freq=Counter((i-j)%order for i,j in zip(f,g))
                # Exact squared norm as a polynomial at a primitive root.
                coeff=[0]*order
                for i,k in freq.items():
                    for j,l in freq.items():
                        coeff[(i-j)%order]+=k*l
                if (r-u)%base:
                    mode,expected='no stationary value',0
                elif odd and (d-e)%p:
                    mode,expected='quadratic',order*order//p
                elif (r-u)%order:
                    mode,expected='last digit cancels',0
                else:
                    mode,expected='constant',order**2
                coeff[0]-=expected
                # Divisibility by 1 + Z^(order/p) + ... + Z^((p-1)order/p).
                assert all(v==coeff[i%(order//p)] for i,v in enumerate(coeff))
                results[mode]+=1
    assert len(results)==4 and sum(results.values())==3860
    print(sum(results.values()),'finite prime-power lift checks passed.',flush=True)

def obstruction(data):
    # Historical fixed coefficients, checked separately from the new case.
    head, rows=next(r for r in data if r[0][:2]==('R',15))
    assert head[3]>=3715 and head[3]<4200
    t=3715
    u=Q(t,1000)
    def upper_det(spec):
        r,z,k,c=params(spec)
        def lower_B(v):
            return ((1-Q(ex(-2*v*u)[1],S))/(6*u)
                    +(1-Q(ex(-v*u)[1],S))**2/u**2)
        root=Q(isqrt(floorq(S*S*lower_B(r)*lower_B(z))),S)
        return Q(ex(-k*u)[1],S)/(c*root)
    def upper_local(x,h):
        return Q(pos(6*J(x,t-h)[1]-S),6*J(x,-h)[0])**2
    l=Q('.91')*upper_local(2450,3000)+Q('.09')*(
          Q('.45')*upper_det(XV)+Q('.55')*upper_local(1800,3000)/9)
    g=Q(27233727,C)*upper_det(OLD_Z)
    low_l=Q(910*loc(2450,3000,t)+90*((405*local_det(t)+55*loc(1800,3000,t))//900),1000*S)
    low_g=Q(27233727*det(OLD_Z,t),C*S)
    assert l*g>=low_l*low_g>0
    for a in (Q(400,159),A):
        lo=Q(ex(-2*a*u)[0],S)/(l*g)
        hi=Q(ex(-2*a*u)[1],S)/(low_l*low_g)
        if a==Q(400,159):
            assert Q('.983781')<lo<=hi<Q('.983782')
        else:
            assert Q('1.941286')<lo<=hi<Q('1.941287')
        print("Ratio at A =",a,"lies between",floorq(lo*1000000),"and",ceilq(hi*1000000),"millionths.")
    # Check the same t with the new mark. Use direct rectangles for the two
    # losses, independent of the polygon optimization in check_case.
    assert head[3]==t and head[5]==12 and not head[8] and len(rows)==3
    right=t+head[5]
    ell,_=local_weight('',head[1],t,right,1)
    tests=[Test(head,o) for o in rows]
    def charge(v,i):
        return (head[9]*det(XZ,v)+sum(j.w*j.tilted(v,t,i) for j in tests))//C
    step=12
    p=target(t)
    pairs=[(ell(t,i),charge(t,i+step)) for i in range(0,768,step)]
    ratio=0
    for i in range(0,768,step):
        u,H=S-ell(right,i),charge(right,i+step)
        assert 0<u<=S and H>0
        ratio=max(ratio,up(10**6*p*p,S*H))
        for e,g in pairs:
            assert e>0 and g>=0
            ratio=max(ratio,up(10**6*(p*e+u*p)**2,S*e*(H*e+u*g)))
    assert ratio==944300
    print('Marked test at t = 3.715, both losses included, at most',ratio,'millionths.')
    assert Q(80,33)*3*Q('.55')==4
    # Historical Fourier parameters for comparison only. The current
    # proof uses k=2.575 and height exponent 0.7758, checked in scales().
    assert 2-Q('2.58')*Q('.771')==Q('.01082')
    assert Q('2.58')*(Q('.770')+Q('.001'))<2
    assert 2*(1-Q(2)/Q('2.58'))==Q(58,129)<Q('.45')
    assert 4*Q(1,2)==2 and 4*Q('.552')>2
    assert Q('.86')+Q('.31')==Q('1.17')
    assert 2*(1-Q(2)/Q('2.575'))==Q(46,103)<Q('.45')
    # At an odd prime cube the odd faithful character gives sign -1
    # on multiples, represented by the exponent phi(q)/2 in the cyclic group.
    for p in (3,5,7,11,13):
        q=p**3
        order=p*p*(p-1)
        for g0 in range(2,q):
            if g0%p==0:
                continue
            logs={pow(g0,i,q):i for i in range(order)}
            if len(logs)==order:
                break
        assert len(logs)==order and logs[q-1]==order//2
        assert logs[1+p*p]!=0
        assert all((logs[a]-logs[-a%q])%order==order//2 for a in logs)
    print('Obstruction checks passed, including the fixed-certificate witness.',flush=True)

def batch(items):
    global nbins,nchecks,nrect
    nchecks=nbins=nrect=0
    costs=[check_case(*row) for row in items]
    return max(costs),nbins,nchecks,nrect

def main():
    from concurrent.futures import ProcessPoolExecutor
    scales()
    precision_examples()
    lift_examples()
    data=parse()
    coverage(data)
    assert len(PEN)==64
    for key,aux in PEN.items():
        validate_penalty(*key,*aux)
    pcells=sum((s-a)//5 for a,s,y in PEN)
    assert pcells==16960
    print(len(PEN),'auxiliary quotient bounds,',pcells,'cells passed.',flush=True)
    obstruction(data)
    tiny()
    print('First-zero comparisons and small real parameters passed.',flush=True)
    # Four independent sublists. No dependence on scheduling or random state.
    with ProcessPoolExecutor(max_workers=4) as pool:
        tasks=[pool.submit(batch,data[i::4]) for i in range(4)]
        balance()
        shifted()
        results=[f.result() for f in tasks]
    cost=max(r[0] for r in results)
    bins,checks,rectangles=(sum(r[i] for r in results) for i in range(1,4))
    nrows=sum(len(r) for _,r in data)
    assert (len(data),nrows,bins,checks,rectangles,cost)==(101,4211,35437,3740720,20349160,998800031)
    assert (sum(bool(h[-4]) for h,_ in data),sum(bool(h[-1]) for h,_ in data))==(7,16)
    assert [sum(row[6]>h[i] for h,rows in data for row in rows) for i in (1,3)]==[3815,3215]
    print(len(data),'records,',nrows,'Gaussian rows,',bins,'packet ranges,',
          checks,'interval tests,',rectangles,'rectangle tests')
    print(f'{checks + rectangles:,} interval and rectangle tests in total.')
    print('Largest cost',cost,'/',C,'< 9999/10000')
    print('PASS at A = 80/33 for the finite inequalities. Analytic arguments require review.')

# Header: type, a, b, global and local floors, bin step, discovery step,
# allowance, W and Z in billionths, two triples (width, c1, c2).
# Row: h, x, y, multiplier, conditioning code, cost in billionths, quotient shift.
CERT="""
H 650 650 650 650 8 3 0 0 39943493 0 0 0 0 0 0
650 800 600 4 0 127614071 650
650 850 600 1 0 35305425 650
650 850 600 2 0 52871517 650
650 900 900 0 0 79037531 650
650 900 700 1 0 48368272 650
650 950 950 0 0 20897857 650
650 950 800 1 0 93976184 650
650 1000 1000 0 0 315116787 650
1802 1150 1000 8 0 17702873 1200
1866 1150 1000 8 0 18678553 1200
1930 1150 1000 8 0 24285936 1200
1994 1150 900 8 0 3991654 1200
1994 1150 1000 8 0 22496067 1200
2058 1150 900 8 0 11841926 1200
2058 1150 1000 16 0 7432165 1500
2058 1200 1000 8 0 11147087 1200
2122 1100 900 16 0 4165829 1500
2122 1100 1000 16 0 2747716 1500
2122 1100 900 32 0 9991880 1500
2122 1150 800 8 0 12741000 1200
2122 1150 1000 16 0 10149826 1500
2186 1100 900 16 0 4205231 1500
2186 1100 1000 32 0 3792116 1800
2378 1100 1000 32 0 2200188 1800
2378 1150 1000 32 0 2177262 1800
2442 1100 1000 32 0 2934764 1800
2530 1100 1000 32 0 34950 1800
2882 1200 1000 32 0 552778 1800
2970 1250 1000 32 0 1080867 1800
3058 1250 1000 32 0 468390 1800
3058 1300 1000 32 0 1328889 1800
3146 1250 900 32 0 30692 1800
3146 1250 1000 64 0 1705628 2100
3146 1300 900 32 0 528984 1800
3146 1300 1000 32 0 168348 1800
3234 1200 900 64 0 740042 2100
3234 1200 1000 64 0 440226 2100
3234 1250 900 32 0 1894249 1800
3234 1250 1000 64 0 644936 2100
3234 1300 900 32 0 670571 1800
3322 1200 900 64 0 1117261 2100
3322 1250 900 64 0 1272550 2100
3410 1250 900 64 0 104388 2100
3586 1300 900 64 0 63656 2100
3674 1300 900 64 0 139403 2100
A 286 302 1338 1777 12 4 718754336 0 39224425 670 66 6 730 64 5
286 750 750 0 2 34228398 286
1338 1050 600 1 2 22827935 286
1458 1100 600 1 2 4708851 286
1518 1100 600 1 2 6648361 286
1578 1100 600 1 2 1130273 286
1777 1100 900 4 2 25136471 1200
1777 1100 800 8 2 5972214 1200
1777 1100 900 8 2 12980495 1200
1777 1100 800 16 2 5511452 1200
1777 1100 900 16 2 7680371 1200
1777 1150 600 1 2 6338580 286
1777 1150 900 2 2 37048894 1200
1777 1250 1000 1 2 25356711 1200
2238 1100 700 16 0 10097330 1200
2238 1100 900 32 0 1727484 1500
2238 1100 1000 32 0 4500131 1500
2670 1200 900 32 0 1530559 1500
2670 1250 900 32 0 2002191 1500
2670 1250 1000 32 0 1370591 1500
2754 1250 1000 16 0 5810677 1500
2754 1250 900 32 0 418114 1500
2838 1200 1000 32 0 1674554 1800
2838 1250 900 32 0 1519989 1500
2838 1250 1000 32 0 1445236 1800
2922 1200 1000 32 0 1328761 1800
2922 1200 900 64 0 2198823 1800
3006 1200 1000 32 0 602313 1800
3006 1200 900 64 0 2464194 1800
3006 1250 900 64 0 341836 1800
3090 1150 1000 64 0 228438 2100
3090 1250 1000 32 0 1580273 1800
3174 1150 1000 64 0 976015 2100
3258 1200 1000 64 0 1208538 2100
3426 1250 1000 64 0 500145 2100
3510 1250 1000 64 0 268908 2100
3594 1300 1000 64 0 730736 2100
3678 1300 1000 64 0 330413 2100
3762 1300 1000 64 0 173393 2100
3846 1300 1000 64 0 170207 2100
3930 1300 1000 64 0 52406 2100
A 302 318 1281 1707 12 4 693924399 0 38911349 700 64 3 790 62 0
302 750 750 0 2 23758143 302
302 800 800 0 2 20008076 302
1401 1100 700 1 2 727116 302
1461 1100 600 1 2 9564839 302
1707 1100 900 2 2 37405229 1200
1707 1100 900 4 2 30874583 1200
1707 1100 800 8 2 6593426 1200
1707 1100 900 8 2 14723215 1200
1707 1100 800 16 2 3795155 1200
1707 1100 900 16 2 9247402 1200
1707 1150 600 1 2 47788157 302
1707 1150 900 1 2 11773926 1200
2181 1100 700 16 0 5337192 1200
2181 1100 800 16 0 2474561 1200
2181 1100 1000 32 0 1450251 1500
2181 1150 800 16 0 4899281 1200
2301 1150 1000 32 0 2694767 1500
2673 1250 800 16 0 3544432 1200
2673 1250 900 32 0 946918 1500
2673 1250 1000 32 0 3621154 1500
2757 1200 900 32 0 859808 1500
2757 1200 1000 32 0 877150 1800
2757 1250 800 16 0 2429790 1200
2757 1250 900 16 0 1901989 1500
2757 1250 1000 16 0 602003 1500
2757 1250 900 32 0 2059092 1500
2841 1200 1000 32 0 1855250 1800
2841 1250 900 32 0 319216 1500
2841 1250 1000 32 0 775919 1800
2925 1200 1000 32 0 1207674 1800
2925 1200 900 64 0 1302878 1800
3009 1200 1000 32 0 934422 1800
3009 1200 900 64 0 2505147 1800
3009 1250 900 64 0 1239154 1800
3093 1250 1000 32 0 1150066 1800
3177 1150 1000 64 0 1593219 2100
3177 1200 1000 64 0 29127 2100
3261 1200 1000 64 0 297992 2100
3345 1200 1000 64 0 684347 2100
3429 1250 1000 64 0 247492 2100
3513 1250 1000 64 0 569207 2100
3597 1300 1000 64 0 549952 2100
3681 1300 1000 64 0 392697 2100
3765 1300 1000 64 0 195818 2100
3849 1300 1000 64 0 146563 2100
3933 1300 1000 64 0 10482 2100
A 318 334 1232 1644 12 4 670522456 0 40223630 730 62 0 820 62 0
318 750 750 0 2 23202166 318
318 800 800 0 2 29334311 318
1644 1100 900 2 2 35949755 1232
1644 1100 900 4 2 28285002 1232
1644 1100 800 8 2 4060550 1232
1644 1100 900 8 2 17902598 1232
1644 1100 900 16 2 13431758 1232
1644 1150 600 1 2 33795983 318
1644 1200 700 1 2 28182117 318
1644 1200 1000 1 2 20060773 1232
2132 1100 700 16 0 2122440 1200
2132 1100 800 16 0 3764374 1200
2132 1150 800 16 0 6491544 1200
2252 1150 800 16 0 771766 1200
2312 1150 800 16 0 2772345 1200
2372 1150 800 16 0 1659954 1200
2600 1200 900 32 0 2392608 1500
2600 1200 1000 32 0 2310279 1500
2684 1200 900 32 0 2606849 1500
2684 1250 800 16 0 3971407 1200
2684 1250 900 16 0 1781143 1500
2684 1250 1000 16 0 804843 1500
2684 1250 1000 32 0 1829103 1500
2768 1200 1000 32 0 2948791 1800
2768 1250 900 16 0 3293957 1500
2852 1200 1000 32 0 1550515 1800
2852 1200 900 64 0 2337034 1800
2936 1200 1000 32 0 1050125 1800
2936 1200 900 64 0 1012039 1800
3020 1200 1000 32 0 1046260 1800
3020 1200 900 64 0 2572095 1800
3104 1150 1000 64 0 28639 2100
3104 1250 1000 32 0 423886 1800
3188 1200 1000 64 0 871168 2100
3272 1200 1000 64 0 634501 2100
3356 1200 1000 64 0 354568 2100
3356 1250 1000 64 0 298482 2100
3440 1250 1000 64 0 131750 2100
3524 1250 1000 64 0 904480 2100
3608 1300 1000 64 0 517133 2100
3692 1300 1000 64 0 360544 2100
3776 1300 1000 64 0 164494 2100
3860 1300 1000 64 0 69805 2100
A 334 350 1189 1586 12 4 645325784 0 41268901 760 62 0 850 60 0
334 750 750 0 2 24662404 334
334 800 800 0 2 36965623 334
1586 1100 900 2 2 35881710 1189
1586 1100 900 4 2 28114426 1189
1586 1100 800 8 2 12144063 1189
1586 1100 900 8 2 16777143 1189
1586 1150 700 1 2 64399863 334
1586 1150 900 1 2 2227936 1189
1586 1200 1000 1 2 21155598 1189
2089 1100 800 16 0 4582181 1200
2089 1150 900 16 0 19831530 1200
2209 1150 800 16 0 1858483 1200
2269 1150 800 16 0 938569 1200
2269 1150 1000 16 0 2653568 1500
2329 1150 1000 16 0 4002787 1500
2533 1200 1000 32 0 1104167 1500
2617 1200 900 32 0 2792176 1500
2617 1200 1000 32 0 4365252 1500
2617 1250 1000 16 0 2085001 1500
2701 1200 900 32 0 1693603 1500
2701 1200 1000 32 0 1240173 1800
2701 1250 900 16 0 4281176 1500
2701 1250 1000 16 0 2450491 1500
2785 1150 1000 32 0 1012075 1800
2785 1200 1000 32 0 1568076 1800
2785 1200 1000 64 0 1044465 1800
2869 1200 1000 32 0 867015 1800
2869 1200 900 64 0 2215884 1800
2953 1200 1000 32 0 1716307 1800
2953 1200 900 64 0 1476643 1800
3037 1200 900 64 0 1603638 1800
3121 1200 900 64 0 591256 1800
3121 1250 900 64 0 121170 1800
3205 1200 1000 64 0 333434 2100
3289 1200 1000 64 0 1015837 2100
3373 1250 1000 64 0 289338 2100
3457 1250 1000 64 0 94329 2100
3541 1300 1000 64 0 974528 2100
3625 1300 1000 64 0 662472 2100
3709 1300 1000 64 0 213659 2100
3793 1300 1000 64 0 151083 2100
3877 1300 1000 64 0 46205 2100
A 350 366 1147 1533 12 4 619872509 0 42027766 760 62 0 850 60 0
350 800 800 0 2 34510590 350
350 850 850 0 2 35530663 350
1447 1150 700 1 2 2627139 350
1533 1100 900 2 2 30750887 1147
1533 1100 900 4 2 27882242 1147
1533 1100 800 8 2 13758919 1147
1533 1100 900 8 2 16062963 1147
1533 1150 700 1 2 67020825 350
1533 1150 900 1 2 32243454 1147
2047 1100 800 16 0 2670237 1200
2047 1100 900 16 0 1916650 1200
2047 1150 900 16 0 22680807 1200
2167 1150 800 16 0 2154941 1200
2227 1150 800 16 0 2797208 1200
2227 1150 1000 16 0 1415744 1500
2287 1150 1000 16 0 5141780 1500
2287 1150 1000 32 0 1480652 1500
2575 1200 1000 16 0 4262728 1500
2575 1200 900 32 0 1156706 1500
2575 1200 1000 32 0 4223281 1500
2659 1200 900 16 0 3292824 1500
2659 1200 1000 16 0 949819 1500
2659 1200 900 32 0 2992572 1500
2659 1200 1000 32 0 1247839 1800
2659 1250 1000 16 0 969740 1500
2743 1150 1000 32 0 1124494 1800
2743 1150 900 64 0 2973382 1800
2743 1200 1000 32 0 1430124 1800
2827 1150 1000 32 0 2928352 1800
2827 1150 900 64 0 578828 1800
2827 1200 900 64 0 345813 1800
2911 1150 900 64 0 751160 1800
2911 1200 900 64 0 566026 1800
2995 1200 900 64 0 1746445 1800
3079 1200 900 64 0 249084 1800
3163 1200 1000 64 0 1027830 2100
3247 1200 1000 64 0 1106359 2100
3331 1250 1000 64 0 376891 2100
3499 1300 1000 64 0 393593 2100
3583 1300 1000 64 0 1085499 2100
3667 1300 1000 64 0 293590 2100
3751 1300 1000 64 0 83669 2100
3835 1300 1000 64 0 97399 2100
A 366 382 1109 1484 12 4 595289363 0 41297761 790 60 0 880 60 0
366 800 800 0 2 29578446 366
366 850 850 0 2 51470952 366
1409 1150 700 1 2 15777061 366
1484 1100 900 2 2 43559358 1109
1484 1100 900 4 2 29952963 1109
1484 1100 800 8 2 17173991 1109
1484 1100 900 8 2 20064058 1109
1484 1150 700 1 2 64241178 366
1484 1150 900 1 2 9296241 1109
2009 1100 800 16 0 3046911 1200
2009 1100 900 16 0 27308561 1200
2129 1100 800 16 0 2831500 1200
2189 1100 800 16 0 1721595 1200
2189 1100 1000 16 0 2584127 1500
2189 1150 800 16 0 1735414 1200
2249 1100 1000 16 0 3995478 1500
2249 1100 1000 32 0 2856543 1500
2309 1150 1000 16 0 1064406 1500
2597 1200 1000 16 0 3552217 1500
2597 1200 900 32 0 1299855 1500
2597 1200 1000 32 0 4318841 1500
2681 1150 1000 32 0 1232635 1800
2681 1200 900 16 0 1548397 1500
2681 1200 900 32 0 2531340 1500
2681 1200 1000 32 0 1149464 1800
2681 1250 1000 16 0 3100432 1500
2765 1150 1000 32 0 922036 1800
2765 1150 900 64 0 1211038 1800
2849 1150 1000 32 0 1120681 1800
2849 1200 1000 32 0 722182 1800
2849 1200 900 64 0 1816781 1800
2933 1150 900 64 0 221723 1800
2933 1200 1000 32 0 1408717 1800
2933 1200 900 64 0 2143542 1800
3017 1200 900 64 0 311867 1800
3101 1200 900 64 0 718794 1800
3185 1200 1000 64 0 1326682 2100
3269 1200 1000 64 0 1268736 2100
3521 1300 1000 64 0 651477 2100
3605 1300 1000 64 0 1007712 2100
3689 1300 1000 64 0 268707 2100
3773 1300 1000 64 0 56580 2100
3857 1300 1000 64 0 43679 2100
A 382 398 1073 1438 12 4 571507514 0 42037625 790 60 0 880 60 0
382 800 800 0 2 62979361 382
382 850 850 0 2 29252215 382
1373 1100 700 1 2 13863433 382
1373 1100 900 1 2 7708146 1073
1433 1100 600 1 2 12358651 382
1433 1100 900 2 2 612713 1073
1433 1150 700 1 2 10856958 382
1438 1100 900 2 2 38780512 1073
1438 1100 800 4 2 15183260 1073
1438 1100 900 4 2 23039465 1073
1438 1100 800 8 2 10276976 1073
1438 1100 900 8 2 14950934 1073
1438 1150 700 1 2 49511214 382
1973 1100 800 8 0 22553403 1200
1973 1100 800 16 0 6607712 1200
1973 1100 900 16 0 17158903 1200
2213 1100 1000 16 0 722840 1500
2213 1150 800 16 0 4482726 1200
2213 1150 1000 16 0 1590523 1500
2273 1150 1000 16 0 3983772 1500
2537 1200 1000 16 0 2919491 1500
2537 1200 1000 32 0 5810546 1500
2621 1150 1000 32 0 364871 1800
2621 1200 900 16 0 4455285 1500
2621 1200 1000 16 0 1281322 1500
2621 1200 900 32 0 2071489 1500
2621 1200 1000 32 0 1112706 1500
2621 1200 1000 32 0 1360630 1800
2621 1250 1000 16 0 1282095 1500
2705 1150 1000 32 0 1655193 1800
2705 1150 900 64 0 1300378 1800
2705 1150 1000 64 0 2353647 1800
2705 1200 1000 32 0 1737479 1800
2789 1150 1000 32 0 2042258 1800
2873 1150 900 64 0 334225 1800
2873 1200 1000 32 0 339966 1800
2873 1200 900 64 0 1192358 1800
2957 1200 900 64 0 1248559 1800
3041 1200 900 64 0 865280 1800
3125 1200 1000 64 0 293415 2100
3125 1250 900 64 0 905919 1800
3209 1200 1000 64 0 1288357 2100
3293 1200 1000 64 0 56739 2100
3377 1250 1000 64 0 415596 2100
3461 1250 1000 64 0 225168 2100
3545 1300 1000 64 0 1052537 2100
3629 1300 1000 64 0 417334 2100
3713 1300 1000 64 0 259015 2100
3797 1300 1000 64 0 125688 2100
3881 1300 1000 64 0 13624 2100
A 398 410 1047 1404 12 4 552028670 0 43407813 820 60 0 880 60 0
398 800 800 0 2 32033071 398
398 850 850 0 2 68683589 398
1347 1100 700 1 2 18183407 398
1404 1100 700 1 2 65342120 398
1404 1100 900 1 2 23164229 1047
1404 1100 800 2 2 4268626 1047
1404 1100 900 2 2 26674626 1047
1404 1100 800 4 2 15857562 1047
1404 1100 900 4 2 19328608 1047
1404 1100 800 8 2 9626012 1047
1404 1100 900 8 2 16594826 1047
1947 1100 800 8 0 13821418 1200
1947 1100 900 8 0 2774860 1200
1947 1100 800 16 0 5589288 1200
1947 1100 900 16 0 19372415 1200
1947 1150 900 8 0 10514607 1200
2187 1100 800 16 0 2636067 1200
2187 1100 1000 16 0 1135191 1500
2187 1150 800 16 0 4681224 1200
2247 1100 1000 32 0 368666 1500
2247 1150 1000 16 0 3753536 1500
2511 1200 1000 16 0 2107574 1500
2511 1200 1000 32 0 6419371 1500
2595 1200 900 16 0 1981984 1500
2595 1200 1000 16 0 4326326 1500
2595 1200 900 32 0 1559980 1500
2595 1200 1000 32 0 1150106 1500
2679 1150 1000 32 0 1808597 1800
2679 1150 900 64 0 1169825 1800
2679 1150 1000 64 0 2629611 1800
2679 1200 900 16 0 940755 1500
2679 1200 900 32 0 1850348 1500
2679 1200 1000 32 0 1586386 1800
2763 1150 1000 32 0 2221109 1800
2763 1150 900 64 0 774224 1800
2847 1200 900 64 0 594256 1800
2931 1200 1000 32 0 52582 1800
2931 1200 900 64 0 1061826 1800
3015 1200 900 64 0 1065025 1800
3099 1200 900 64 0 86539 1800
3099 1250 900 64 0 1430928 1800
3183 1200 1000 64 0 1553133 2100
3267 1200 1000 64 0 307929 2100
3351 1250 1000 64 0 368155 2100
3519 1300 1000 64 0 929595 2100
3603 1300 1000 64 0 567707 2100
3687 1300 1000 64 0 272246 2100
3771 1300 1000 64 0 106827 2100
3855 1300 1000 64 0 36652 2100
A 410 425 1018 1366 10 4 535466146 0 42978118 820 60 0 910 60 0
410 800 800 0 2 34323074 410
410 850 850 0 2 78513233 410
1318 1100 700 1 2 32031086 410
1366 1100 700 1 2 47156670 410
1366 1100 900 1 2 26308500 1018
1366 1100 800 2 2 17127426 1018
1366 1100 900 2 2 15251566 1018
1366 1100 800 4 2 17106346 1018
1366 1100 900 4 2 17550918 1018
1366 1100 900 8 2 25053899 1018
1918 1100 800 8 0 14004414 1200
1918 1100 900 8 0 4653886 1200
1918 1100 900 16 0 19189707 1200
1918 1100 1000 16 0 8274792 1500
1918 1150 900 8 0 14424520 1200
2098 1100 1000 16 0 2297391 1500
2158 1100 900 16 0 4048615 1500
2158 1100 1000 16 0 1673023 1500
2158 1150 1000 16 0 2457953 1500
2338 1150 900 16 0 588032 1500
2458 1200 900 16 0 3695745 1500
2548 1200 900 16 0 2915556 1500
2548 1200 900 32 0 6923053 1500
2638 1150 900 32 0 1395377 1800
2638 1150 1000 32 0 800573 1800
2638 1150 900 64 0 183545 1800
2638 1150 1000 64 0 1683215 2100
2638 1200 900 16 0 4119768 1500
2638 1200 900 32 0 2410022 1500
2638 1200 1000 32 0 1459193 1800
2728 1150 900 32 0 1690689 1800
2728 1150 1000 64 0 1469354 2100
2908 1200 900 32 0 13459 1800
2908 1200 1000 64 0 2495066 2100
2998 1200 900 32 0 1099481 1800
2998 1200 1000 64 0 450139 2100
3088 1250 900 32 0 1236491 1800
3178 1200 1000 64 0 1538728 2100
3268 1250 1000 64 0 626213 2100
3358 1250 1000 64 0 310891 2100
3448 1250 1000 64 0 178949 2100
3538 1300 1000 64 0 1057873 2100
3628 1300 1000 64 0 353941 2100
3718 1300 1000 64 0 149299 2100
3808 1300 1000 64 0 64089 2100
A 425 440 989 1329 10 4 516121942 0 42781651 820 60 0 910 60 0
425 850 850 0 2 97286089 425
425 900 900 0 2 24838749 425
1289 1100 700 1 2 34040179 425
1329 1100 700 1 2 50573087 425
1329 1100 900 1 2 24678472 989
1329 1100 800 2 2 33569711 989
1329 1100 800 4 2 27181643 989
1329 1100 900 4 2 13653337 989
1889 1100 800 8 0 14972725 1200
1889 1100 900 8 0 5137914 1200
1889 1100 900 16 0 19041186 1200
1889 1100 1000 16 0 8240220 1500
1889 1150 900 8 0 36621382 1200
2129 1100 900 16 0 2702860 1500
2129 1100 1000 16 0 4650602 1500
2129 1150 1000 16 0 2134260 1500
2309 1150 900 16 0 4757641 1500
2309 1150 900 32 0 371084 1500
2429 1200 900 16 0 358204 1500
2519 1200 900 16 0 3155702 1500
2519 1200 900 32 0 6170287 1500
2609 1150 1000 32 0 1593938 1800
2609 1150 900 64 0 487042 1800
2609 1200 900 16 0 4903818 1500
2609 1200 900 32 0 1979901 1500
2609 1200 1000 32 0 1498310 1800
2699 1150 900 32 0 1834221 1800
2699 1150 1000 64 0 2104797 2100
2789 1150 900 32 0 172106 1800
2879 1200 900 32 0 1592658 1800
2879 1200 1000 64 0 2922532 2100
2969 1200 900 32 0 1384232 1800
2969 1200 1000 64 0 205230 2100
3149 1200 1000 64 0 855825 2100
3149 1250 900 32 0 257511 1800
3239 1200 1000 64 0 1815665 2100
3329 1250 1000 64 0 1031908 2100
3419 1250 1000 64 0 35607 2100
3509 1300 1000 64 0 470374 2100
3599 1300 1000 64 0 341204 2100
3689 1300 1000 64 0 210781 2100
3779 1300 1000 64 0 63434 2100
A 440 455 961 1294 10 4 497147517 0 43346153 820 60 0 940 60 0
440 850 850 0 2 78261202 440
440 900 900 0 2 57180126 440
1201 1100 700 1 2 8574321 440
1261 1100 700 1 2 30675375 440
1294 1100 700 1 2 40903130 440
1294 1100 800 1 2 106766 961
1294 1100 900 1 2 28030740 961
1294 1100 800 2 2 33574824 961
1294 1100 800 4 2 41536423 961
1861 1100 800 8 0 14639736 1200
1861 1100 900 8 0 9080422 1200
1861 1100 900 16 0 20175618 1200
1861 1100 1000 16 0 7862468 1500
1861 1150 900 8 0 36273007 1200
2101 1100 1000 16 0 6071909 1500
2101 1150 1000 16 0 3759944 1500
2281 1150 900 16 0 5720696 1500
2281 1150 1000 16 0 1158823 1500
2281 1150 900 32 0 1382862 1500
2491 1200 900 16 0 689425 1500
2491 1200 900 32 0 5016885 1500
2581 1200 900 16 0 6276548 1500
2581 1200 900 32 0 2518878 1500
2671 1150 900 32 0 1077499 1800
2671 1150 1000 32 0 703764 1800
2671 1150 1000 64 0 1701501 2100
2671 1200 900 32 0 1417009 1500
2671 1200 1000 32 0 1610968 1800
2851 1200 900 32 0 2152077 1800
2851 1200 1000 64 0 2393548 2100
2941 1200 900 32 0 554829 1800
2941 1200 1000 64 0 1294826 2100
3031 1200 900 32 0 470369 1800
3121 1250 900 32 0 880703 1800
3211 1200 1000 64 0 1823140 2100
3211 1250 1000 64 0 108189 2100
3301 1250 1000 64 0 1700545 2100
3481 1250 1000 64 0 277968 2100
3571 1300 1000 64 0 266850 2100
3661 1300 1000 64 0 259906 2100
3751 1300 1000 64 0 108169 2100
3841 1300 1000 64 0 34365 2100
A 455 470 936 1262 10 4 479672946 0 43115595 850 60 0 940 60 0
455 850 850 0 2 75563623 455
455 900 900 0 2 71837188 455
1236 1100 700 1 2 19189509 455
1262 1100 700 1 2 67065996 455
1262 1100 800 1 2 24543453 936
1262 1100 900 1 2 3563266 936
1262 1100 800 2 2 25992978 936
1262 1100 800 4 2 43439933 936
1836 1100 800 8 0 15388856 1200
1836 1100 900 8 0 48694193 1200
1836 1100 900 16 0 24558127 1200
2076 1100 1000 16 0 5184038 1500
2076 1150 1000 16 0 6738008 1500
2256 1100 900 16 0 2013869 1500
2256 1100 900 32 0 3029039 1500
2256 1150 900 16 0 2200252 1500
2256 1150 1000 16 0 4449855 1500
2256 1150 900 32 0 3076544 1500
2316 1150 900 16 0 110904 1500
2436 1150 900 32 0 135891 1500
2526 1200 900 16 0 3334711 1500
2526 1200 900 32 0 2997533 1500
2616 1150 900 32 0 1374392 1800
2616 1150 1000 32 0 721007 1800
2616 1150 900 64 0 775718 1800
2616 1200 900 16 0 2735704 1500
2616 1200 900 32 0 2164583 1500
2616 1200 1000 32 0 1227312 1800
2706 1150 900 32 0 723572 1800
2796 1150 900 32 0 1509681 1800
2796 1150 1000 64 0 536916 2100
2796 1200 1000 64 0 1602883 2100
2886 1200 900 32 0 564203 1800
2886 1200 1000 64 0 2164850 2100
2976 1200 900 32 0 1075006 1800
2976 1200 1000 64 0 93175 2100
3156 1250 900 32 0 988146 1800
3246 1200 1000 64 0 1549067 2100
3246 1250 1000 64 0 1316206 2100
3336 1250 1000 64 0 920455 2100
3426 1250 1000 64 0 92814 2100
3516 1300 1000 64 0 187370 2100
3606 1300 1000 64 0 399783 2100
3696 1300 1000 64 0 179253 2100
3786 1300 1000 64 0 1621 2100
A 470 485 911 1230 10 4 460459462 0 43707821 850 60 0 940 60 0
470 850 850 0 2 75654264 470
470 850 700 1 2 7277012 470
470 900 900 0 2 82628618 470
1211 1100 700 1 2 18085330 470
1230 1100 700 1 2 65991319 470
1230 1100 800 1 2 25099710 911
1230 1100 800 2 2 23172554 911
1230 1100 800 4 2 45926118 911
1811 1100 800 8 0 15630614 1200
1811 1100 900 8 0 52281918 1200
1811 1100 900 16 0 28935451 1200
2051 1100 1000 16 0 1710692 1500
2171 1150 1000 16 0 2966479 1500
2231 1100 900 16 0 2553709 1500
2231 1100 900 32 0 9244758 1500
2231 1150 900 16 0 1255175 1500
2231 1150 1000 16 0 7771717 1500
2291 1150 900 16 0 2934176 1500
2501 1200 900 16 0 1979218 1500
2501 1200 900 32 0 990019 1500
2591 1150 1000 32 0 1828434 1800
2591 1200 900 16 0 1297974 1500
2591 1200 900 32 0 2777103 1500
2591 1200 1000 32 0 1186071 1800
2681 1150 1000 32 0 1550468 1800
2681 1150 1000 64 0 171713 2100
2771 1150 900 32 0 319243 1800
2771 1150 1000 32 0 753146 1800
2771 1150 1000 64 0 2426361 2100
2861 1200 900 32 0 1429200 1800
2861 1200 1000 64 0 1787007 2100
2951 1200 900 32 0 745317 1800
2951 1200 1000 64 0 622930 2100
3131 1250 900 32 0 1028632 1800
3221 1200 1000 64 0 1691590 2100
3221 1250 1000 64 0 572734 2100
3311 1250 1000 64 0 1596482 2100
3401 1250 1000 64 0 91921 2100
3491 1300 1000 64 0 294980 2100
3581 1300 1000 64 0 125707 2100
3671 1300 1000 64 0 235257 2100
3761 1300 1000 64 0 11619 2100
A 485 500 886 1199 10 4 430827457 0 42777102 880 60 0 970 60 0
485 850 850 0 2 33990333 485
485 850 700 1 2 78523593 485
485 900 900 0 2 127828695 485
1186 1100 700 1 2 20763746 485
1199 1100 700 1 2 13903902 485
1199 1100 800 1 2 22768854 886
1199 1100 800 2 2 27029278 886
1199 1100 800 4 2 46701202 886
1786 1100 800 8 0 11256301 1200
1786 1100 900 8 0 5691705 1200
1786 1100 1000 8 0 49503386 1200
1786 1100 900 16 0 16049542 1200
2146 1150 800 8 0 2975746 1200
2146 1150 900 16 0 8791056 1200
2146 1150 1000 16 0 4175007 1500
2206 1100 900 16 0 2765507 1500
2206 1100 1000 16 0 430489 1500
2206 1100 900 32 0 494330 1500
2206 1150 1000 16 0 4537697 1500
2206 1200 900 8 0 8267415 1200
2266 1100 900 16 0 3601819 1500
2266 1100 900 32 0 2384175 1500
2266 1150 900 32 0 6761419 1500
2386 1150 900 16 0 2239870 1500
2446 1150 900 16 0 987996 1500
2446 1150 900 32 0 3221205 1500
2446 1150 1000 32 0 1423640 1800
2536 1100 1000 32 0 988129 1800
2536 1150 1000 32 0 1665118 1800
2626 1150 1000 32 0 1226211 1800
2716 1150 900 32 0 1720453 1800
2716 1150 1000 32 0 829395 1800
2806 1150 1000 64 0 1405439 2100
2806 1200 1000 64 0 544907 2100
2896 1200 900 32 0 729756 1800
2896 1200 1000 64 0 2056715 2100
3166 1250 900 32 0 2506396 1800
3166 1250 1000 64 0 27760 2100
3256 1200 1000 64 0 842057 2100
3256 1250 1000 64 0 2130224 2100
3346 1250 1000 64 0 324564 2100
3436 1250 1000 64 0 189137 2100
3526 1300 1000 64 0 358427 2100
3616 1300 1000 64 0 471580 2100
3706 1300 1000 64 0 111289 2100
A 500 515 864 1171 10 4 399128468 0 43308100 880 58 0 970 60 0
500 850 850 0 2 33493799 500
500 850 700 1 2 81800232 500
500 900 900 0 2 36898418 500
500 950 950 0 2 108691334 500
1164 1100 700 1 2 10542833 500
1171 1100 700 1 2 22163751 500
1171 1100 800 1 2 22659372 864
1171 1100 800 2 2 27533386 864
1171 1100 800 4 2 51950639 864
1764 1100 800 8 0 10512670 1200
1764 1100 900 8 0 6255769 1200
1764 1100 1000 8 0 52732749 1200
1764 1100 900 16 0 11656343 1200
2064 1150 900 16 0 222590 1200
2124 1150 800 8 0 5484094 1200
2124 1150 900 16 0 12973679 1200
2184 1100 900 16 0 1507035 1500
2184 1100 1000 16 0 923869 1500
2184 1150 1000 16 0 6196532 1500
2184 1200 900 8 0 10016218 1200
2244 1100 900 16 0 5187158 1500
2244 1100 900 32 0 9055533 1500
2244 1150 900 16 0 333405 1500
2244 1150 1000 16 0 519535 1500
2364 1150 900 16 0 906314 1500
2364 1150 900 32 0 39996 1500
2424 1150 900 16 0 2236339 1500
2424 1150 900 32 0 2381412 1500
2514 1100 1000 32 0 937785 1800
2514 1150 900 32 0 2207411 1500
2514 1150 1000 32 0 1226562 1800
2514 1200 900 16 0 426695 1500
2604 1150 1000 32 0 1481764 1800
2694 1150 900 32 0 1743861 1800
2694 1150 1000 32 0 995301 1800
2694 1150 1000 64 0 1109981 2100
2784 1150 1000 64 0 448551 2100
2874 1200 900 32 0 748492 1800
2874 1200 1000 64 0 2560088 2100
2964 1200 1000 64 0 69034 2100
3144 1250 900 32 0 2307895 1800
3144 1250 1000 64 0 109419 2100
3234 1200 1000 64 0 2613969 2100
3234 1250 900 32 0 289260 1800
3234 1250 1000 64 0 762920 2100
3324 1250 1000 64 0 478677 2100
3414 1250 1000 64 0 256086 2100
3504 1300 1000 64 0 49921 2100
3594 1300 1000 64 0 447395 2100
3684 1300 1000 64 0 208355 2100
3774 1300 1000 64 0 9032 2100
A 515 530 840 1143 10 4 382195208 0 43654563 910 58 0 970 60 0
515 850 850 0 2 33859904 515
515 850 700 1 2 81935938 515
515 900 900 0 2 44514156 515
515 950 950 0 2 115120548 515
1140 1100 700 1 2 9830260 515
1143 1100 700 1 2 22193978 515
1143 1100 800 1 2 19418670 840
1143 1100 800 2 2 27827468 840
1143 1100 800 4 2 43582286 840
1680 1100 700 4 0 22175922 840
1740 1100 800 8 0 10486703 1200
1740 1100 900 8 0 7605279 1200
1740 1100 1000 8 0 43979281 1200
1740 1100 900 16 0 129231 1200
2040 1150 900 16 0 746603 1200
2100 1150 800 8 0 5590669 1200
2100 1150 900 16 0 14619787 1200
2160 1150 800 8 0 4786497 1200
2160 1150 900 16 0 3098309 1200
2160 1150 1000 16 0 2511936 1500
2160 1200 900 8 0 8526507 1200
2220 1100 900 16 0 6854656 1500
2220 1100 900 32 0 9139018 1500
2220 1150 1000 16 0 5787236 1500
2220 1200 900 8 0 1794861 1200
2280 1100 900 32 0 1862636 1500
2400 1150 900 16 0 1895322 1500
2400 1150 900 32 0 1882179 1500
2490 1100 1000 32 0 2007510 1800
2490 1150 900 32 0 1804018 1500
2490 1150 1000 32 0 1236094 1800
2490 1200 900 16 0 205299 1500
2580 1150 1000 32 0 265823 1800
2670 1150 900 32 0 1322137 1800
2670 1150 1000 32 0 1360349 1800
2670 1150 1000 64 0 738995 2100
2760 1150 1000 64 0 1131966 2100
2850 1200 900 32 0 1405971 1800
2850 1200 1000 64 0 1712880 2100
2940 1200 1000 64 0 388412 2100
3120 1250 900 32 0 1863627 1800
3120 1250 1000 64 0 167736 2100
3210 1200 1000 64 0 1991262 2100
3210 1250 900 32 0 792938 1800
3210 1250 1000 64 0 756322 2100
3300 1250 1000 64 0 852419 2100
3390 1250 1000 64 0 334350 2100
3570 1300 1000 64 0 586449 2100
3660 1300 1000 64 0 241919 2100
3750 1300 1000 64 0 27941 2100
A 530 545 818 1117 10 4 366233501 0 42577032 910 56 0 1000 58 0
530 850 850 0 2 34629966 530
530 850 700 1 2 83596722 530
530 900 900 0 2 32258118 530
530 950 950 0 2 140525197 530
1117 1100 700 1 2 27502287 530
1117 1100 800 1 2 18199452 818
1117 1100 800 2 2 28334928 818
1117 1100 800 4 2 36336988 818
1658 1100 700 4 0 45037834 818
1718 1100 900 8 0 14312325 1200
1718 1100 1000 8 0 35174906 1200
2078 1150 900 8 0 10536857 1200
2078 1150 900 16 0 4979738 1200
2138 1150 800 8 0 9613881 1200
2138 1150 900 16 0 11066622 1200
2198 1100 900 16 0 2544344 1500
2198 1100 1000 16 0 2328896 1500
2198 1100 900 32 0 9263993 1500
2198 1150 1000 16 0 6775770 1500
2198 1200 900 8 0 5311464 1200
2258 1100 900 16 0 5798864 1500
2258 1100 900 32 0 2340843 1500
2438 1150 900 32 0 3261676 1500
2438 1150 1000 32 0 1634321 1800
2528 1100 1000 32 0 594199 1800
2528 1150 1000 32 0 2574443 1800
2708 1150 900 32 0 1807464 1800
2708 1150 1000 32 0 1548625 1800
2708 1150 1000 64 0 1840731 2100
2888 1200 900 32 0 107224 1800
2888 1200 1000 64 0 2671589 2100
2978 1200 900 32 0 996408 1800
3068 1250 900 32 0 43039 1800
3158 1200 1000 64 0 518266 2100
3158 1250 900 32 0 1824093 1800
3248 1200 1000 64 0 377325 2100
3248 1250 1000 64 0 1674321 2100
3338 1250 1000 64 0 674888 2100
3428 1250 1000 64 0 124392 2100
3518 1300 1000 64 0 442200 2100
3608 1300 1000 64 0 639621 2100
3698 1300 1000 64 0 164668 2100
A 545 560 795 1092 10 4 338029779 0 41837905 940 56 0 1000 58 0
545 800 600 1 2 28166667 545
545 850 700 1 2 63125468 545
545 900 900 0 2 71157486 545
545 900 700 1 2 31657612 545
545 950 950 0 2 132858748 545
795 850 700 4 2 75093376 795
795 900 700 1 2 27575804 795
795 900 700 2 2 32161020 795
1695 1100 1000 8 0 33377974 1200
2055 1200 1000 8 0 16613909 1200
2115 1200 900 8 0 4062804 1200
2115 1200 1000 8 0 20737434 1200
2175 1150 800 8 0 5076359 1200
2175 1150 900 16 0 16928796 1200
2175 1150 1000 16 0 2257943 1500
2175 1200 900 8 0 7357033 1200
2235 1100 900 16 0 6290635 1500
2235 1100 900 32 0 9583367 1500
2235 1150 1000 16 0 5908806 1500
2235 1200 800 8 0 754284 1200
2235 1200 900 8 0 4212756 1200
2295 1100 900 32 0 347918 1500
2355 1150 900 16 0 267090 1500
2415 1150 900 16 0 2099491 1500
2415 1150 900 32 0 2463135 1500
2505 1100 1000 32 0 2287660 1800
2505 1150 900 32 0 1514450 1500
2505 1150 1000 32 0 1206663 1800
2595 1150 1000 32 0 746531 1800
2685 1150 1000 32 0 288152 1800
2865 1200 900 32 0 984850 1800
2865 1200 1000 32 0 1643090 1800
2955 1200 1000 64 0 16372 2100
3045 1250 1000 32 0 445065 1800
3045 1250 1000 64 0 51097 2100
3135 1250 900 32 0 688234 1800
3135 1250 1000 32 0 752677 1800
3135 1250 1000 64 0 1676052 2100
3225 1250 900 32 0 2062862 1800
3225 1250 1000 64 0 1031471 2100
3315 1250 1000 64 0 2318981 2100
3405 1250 1000 64 0 243053 2100
3585 1300 1000 64 0 543242 2100
3675 1300 1000 64 0 295922 2100
A 560 575 773 1067 10 4 318639412 0 41882598 940 54 0 1000 58 0
560 800 600 2 2 40734628 560
560 850 600 1 2 24514133 560
560 900 900 0 2 47359222 560
560 900 700 1 2 100647525 560
560 950 950 0 2 163091298 560
773 850 700 4 2 86125373 773
773 900 700 2 2 15353684 773
1673 1100 1000 8 0 34836858 1200
2033 1200 1000 8 0 9327922 1200
2093 1200 1000 8 0 25639022 1200
2153 1150 1000 16 0 18195430 1500
2153 1200 900 8 0 6987086 1200
2153 1250 1000 8 0 5183299 1200
2213 1100 900 16 0 3340552 1500
2213 1100 900 32 0 6852865 1500
2213 1100 1000 32 0 2344595 1800
2213 1150 900 16 0 2257793 1500
2213 1150 1000 16 0 2979368 1500
2213 1200 800 8 0 1003139 1200
2213 1200 900 8 0 13937218 1200
2273 1100 800 16 0 2244024 1500
2273 1100 900 16 0 408958 1500
2273 1100 1000 32 0 2091764 1800
2393 1150 900 16 0 1940238 1500
2453 1100 900 32 0 1070040 1800
2453 1100 1000 32 0 786203 1800
2453 1150 900 16 0 1555759 1500
2453 1150 1000 32 0 2382864 1800
2543 1100 900 32 0 2261254 1800
2633 1150 900 32 0 188770 1800
2813 1200 900 32 0 2523585 1800
2903 1200 1000 64 0 61556 2100
2993 1250 900 32 0 365043 1800
2993 1250 1000 64 0 455 2100
3083 1250 1000 64 0 1388213 2100
3173 1250 900 32 0 2507181 1800
3173 1250 1000 64 0 866500 2100
3263 1250 1000 64 0 1926539 2100
3263 1300 900 32 0 742389 1800
3353 1250 1000 64 0 1443788 2100
3443 1300 1000 64 0 45009 2100
3623 1300 1000 64 0 571886 2100
3713 1300 1000 64 0 194984 2100
A 575 590 751 1043 10 4 299675604 0 43000065 970 54 0 1030 58 0
575 800 600 2 2 37933795 575
575 800 600 4 2 50524255 575
575 850 600 1 2 22775751 575
575 900 900 0 2 44095819 575
575 900 700 1 2 102915321 575
575 950 950 0 2 172052959 575
751 800 600 4 2 65698037 751
1651 1100 1000 8 0 38459593 1200
2071 1200 1000 8 0 20446201 1200
2131 1150 1000 16 0 6481773 1500
2131 1200 900 8 0 4517762 1200
2131 1200 1000 8 0 3130532 1200
2131 1250 1000 8 0 13882494 1200
2191 1150 1000 16 0 4969260 1500
2191 1200 800 8 0 8861610 1200
2191 1200 900 8 0 6939472 1200
2191 1200 1000 16 0 11004088 1500
2251 1100 800 16 0 2621906 1500
2251 1100 900 16 0 3310898 1500
2251 1100 900 32 0 8216232 1500
2251 1100 1000 32 0 2677401 1800
2251 1150 900 16 0 1956449 1500
2251 1150 1000 16 0 599923 1500
2311 1150 900 16 0 120419 1500
2371 1150 900 16 0 743377 1500
2431 1150 900 16 0 1665649 1500
2431 1150 1000 32 0 2228444 1800
2521 1100 900 32 0 1876684 1800
2521 1100 1000 32 0 665566 1800
2521 1150 1000 32 0 1509243 1800
2521 1200 900 16 0 14758 1500
2791 1200 900 32 0 2932028 1800
2881 1200 1000 64 0 602529 2100
2971 1200 1000 64 0 292801 2100
3061 1250 1000 64 0 1195286 2100
3151 1250 900 32 0 2709123 1800
3151 1250 1000 64 0 328299 2100
3241 1250 900 32 0 800544 1800
3241 1250 1000 64 0 1856926 2100
3331 1250 1000 64 0 1691856 2100
3421 1250 1000 64 0 157813 2100
3601 1300 1000 64 0 434814 2100
3691 1300 1000 64 0 205158 2100
3781 1300 1000 64 0 21502 2100
A 590 600 735 1029 8 3 290112291 0 42149114 970 52 0 1030 58 0
590 800 600 2 2 37128323 590
590 800 600 4 2 60156249 590
590 850 600 1 2 21987585 590
590 900 900 0 2 44818244 590
590 900 700 1 2 102114264 590
590 950 950 0 2 182845214 590
735 800 600 4 2 51491974 735
1695 1100 900 8 0 30267968 1200
2015 1200 1000 8 0 17758466 1200
2079 1200 1000 8 0 21151865 1200
2143 1150 800 8 0 2146579 1200
2143 1150 900 8 0 471915 1200
2143 1150 1000 16 0 13932424 1500
2143 1200 900 8 0 6322455 1200
2143 1200 1000 8 0 9558149 1200
2207 1100 900 16 0 6101681 1500
2207 1100 900 32 0 8886784 1500
2207 1100 1000 32 0 919189 1800
2207 1150 800 8 0 13333850 1200
2207 1150 1000 16 0 6951785 1500
2207 1200 900 8 0 1670898 1200
2271 1100 800 16 0 2906400 1500
2271 1100 1000 32 0 3012649 1800
2335 1150 900 16 0 19362 1500
2399 1150 900 16 0 1139355 1500
2463 1100 900 32 0 2214307 1800
2463 1100 1000 32 0 911639 1800
2463 1150 900 16 0 166988 1500
2463 1150 1000 32 0 2231288 1800
2551 1100 900 32 0 1968515 1800
2815 1200 900 32 0 405274 1800
2903 1200 900 32 0 240267 1800
2991 1250 900 32 0 350141 1800
3079 1250 900 32 0 234586 1800
3079 1250 1000 64 0 1377633 2100
3167 1250 900 32 0 813755 1800
3167 1250 1000 64 0 768408 2100
3167 1300 900 32 0 1884223 1800
3255 1250 900 32 0 1749342 1800
3255 1250 1000 64 0 1562367 2100
3343 1250 1000 64 0 1714072 2100
3431 1300 1000 64 0 143137 2100
3607 1300 1000 64 0 437550 2100
3695 1300 1000 64 0 271497 2100
A 600 610 722 1012 8 3 274755779 0 41990167 1000 54 0 1030 56 0
600 750 600 8 2 42926938 600
600 800 600 2 2 40685187 600
600 800 600 4 2 81891709 600
600 850 600 1 2 19706249 600
600 900 900 0 2 42480317 600
600 900 700 1 2 96375843 600
600 950 950 0 2 23002394 600
600 1000 1000 0 2 172702785 600
1874 1150 900 8 0 12060923 1200
1938 1150 900 8 0 18277368 1200
2002 1150 900 8 0 20413851 1200
2066 1200 1000 8 0 22230401 1200
2130 1150 900 8 0 5275208 1200
2130 1150 1000 16 0 13395680 1500
2130 1200 900 8 0 4392357 1200
2130 1200 1000 8 0 2055982 1200
2194 1100 800 16 0 2550946 1500
2194 1100 900 16 0 4585675 1500
2194 1100 900 32 0 9062139 1500
2194 1100 1000 32 0 2176520 1800
2194 1150 800 8 0 12932408 1200
2194 1150 1000 16 0 8665935 1500
2258 1100 800 16 0 2326570 1500
2258 1100 1000 32 0 2474473 1800
2450 1100 1000 32 0 1192487 1800
2450 1150 1000 32 0 2095927 1800
2538 1100 900 32 0 2487666 1800
2538 1100 1000 32 0 1346770 1800
2538 1150 1000 32 0 528753 1800
2626 1150 900 32 0 8953 1800
2890 1200 900 32 0 367125 1800
2978 1250 900 32 0 504796 1800
3066 1250 900 32 0 621186 1800
3154 1250 900 32 0 511986 1800
3154 1250 1000 64 0 1793644 2100
3154 1300 900 32 0 1246166 1800
3242 1250 900 32 0 1976933 1800
3242 1250 1000 64 0 988399 2100
3242 1300 900 32 0 373904 1800
3330 1250 1000 64 0 2559284 2100
3418 1250 1000 64 0 185846 2100
3594 1300 1000 64 0 376986 2100
3682 1300 1000 64 0 239316 2100
3770 1300 1000 64 0 92 2100
A 610 620 707 998 8 3 270370071 0 41908040 1000 52 0 1060 58 0
610 750 600 8 2 14644923 610
610 800 600 2 2 50511674 610
610 800 600 4 2 92845079 610
610 900 900 0 2 45325782 610
610 900 700 1 2 104747707 610
610 950 950 0 2 7617604 610
610 1000 1000 0 2 198496845 610
1795 1150 1000 8 0 4405674 1200
1859 1150 1000 8 0 10696103 1200
1923 1150 900 8 0 19098197 1200
1987 1150 900 8 0 23020267 1200
2051 1200 1000 8 0 22188688 1200
2115 1150 900 8 0 8040482 1200
2115 1150 1000 16 0 10531148 1500
2115 1200 900 8 0 7118034 1200
2179 1100 900 16 0 2331479 1500
2179 1100 1000 16 0 1171234 1500
2179 1100 900 32 0 6562267 1500
2179 1150 800 8 0 14028730 1200
2179 1150 1000 16 0 9808052 1500
2243 1100 800 16 0 6322871 1500
2243 1100 900 16 0 1335858 1500
2243 1100 900 32 0 2936924 1500
2243 1100 1000 32 0 3944484 1800
2435 1100 1000 32 0 941078 1800
2523 1100 900 32 0 1882773 1800
2523 1100 1000 32 0 1687712 1800
2523 1150 1000 32 0 2141010 1800
2875 1200 1000 32 0 39762 1800
2963 1250 1000 32 0 960097 1800
3051 1250 1000 32 0 871589 1800
3139 1250 1000 64 0 1532740 2100
3139 1300 1000 32 0 1076869 1800
3227 1250 900 32 0 1886724 1800
3227 1250 1000 64 0 586344 2100
3227 1300 900 32 0 684989 1800
3227 1300 1000 32 0 187980 1800
3227 1300 1000 64 0 323058 2100
3315 1250 900 64 0 1435490 2100
3315 1250 1000 64 0 1565146 2100
3315 1300 900 32 0 127071 1800
3403 1250 900 64 0 334920 2100
3579 1300 1000 64 0 187435 2100
3667 1300 1000 64 0 337380 2100
3755 1300 900 64 0 1640 2100
A 620 630 692 983 8 3 265548115 0 42113942 1030 54 0 1060 56 0
620 800 600 2 2 50675974 620
620 800 600 4 2 97289817 620
620 850 600 1 2 6228577 620
620 900 900 0 2 46450288 620
620 900 700 1 2 94821229 620
620 950 950 0 2 4060770 620
620 1000 1000 0 2 214171491 620
1844 1150 1000 8 0 15995986 1200
1908 1150 1000 8 0 20118215 1200
1972 1150 1000 8 0 23310719 1200
2036 1200 1000 8 0 22736183 1200
2100 1150 900 8 0 9659156 1200
2100 1150 1000 16 0 10303695 1500
2100 1200 900 8 0 3488922 1200
2100 1200 1000 8 0 3477262 1200
2164 1100 900 16 0 2683571 1500
2164 1100 1000 16 0 954181 1500
2164 1100 900 32 0 1376272 1500
2164 1150 800 8 0 14306213 1200
2164 1150 1000 16 0 10242686 1500
2228 1100 800 16 0 6942956 1500
2228 1100 900 16 0 1402418 1500
2228 1100 900 32 0 7237965 1500
2228 1100 1000 32 0 4146429 1800
2292 1100 1000 32 0 84034 1800
2508 1100 900 32 0 1242344 1800
2508 1100 1000 32 0 2188716 1800
2508 1150 1000 32 0 2962397 1800
2596 1150 1000 32 0 248294 1800
2948 1250 1000 32 0 624659 1800
3036 1250 1000 32 0 1003128 1800
3124 1250 1000 64 0 1205361 2100
3124 1300 1000 32 0 1262262 1800
3212 1250 900 32 0 1811538 1800
3212 1250 1000 64 0 630885 2100
3212 1300 900 32 0 539106 1800
3212 1300 1000 32 0 363935 1800
3212 1300 1000 64 0 685785 2100
3300 1200 900 64 0 1056064 2100
3300 1250 1000 64 0 2078914 2100
3300 1300 900 32 0 234331 1800
3388 1250 1000 64 0 435649 2100
3652 1300 1000 64 0 399588 2100
A 630 640 681 967 8 3 258556890 0 42111614 1000 50 0 1090 58 0
630 800 600 2 2 52128979 630
630 800 600 4 2 97928294 630
630 900 900 0 2 43151608 630
630 900 700 1 2 100195556 630
630 950 950 0 2 7956963 630
630 1000 1000 0 2 220997226 630
1769 1150 1000 8 0 6498780 1200
1897 1150 1000 8 0 20281139 1200
1961 1150 1000 8 0 23808020 1200
2025 1150 900 8 0 6011890 1200
2025 1200 1000 8 0 17491842 1200
2089 1150 900 8 0 10433754 1200
2089 1150 1000 16 0 4267153 1500
2089 1200 1000 8 0 11853956 1200
2153 1150 800 8 0 15292591 1200
2153 1150 1000 16 0 12848328 1500
2217 1100 800 16 0 4439686 1500
2217 1100 900 16 0 5190120 1500
2217 1100 900 32 0 8877974 1500
2217 1100 1000 32 0 3287415 1800
2217 1150 1000 16 0 4991048 1500
2281 1100 1000 32 0 1524760 1800
2497 1100 900 32 0 915739 1800
2497 1100 1000 32 0 1628715 1800
2497 1150 1000 32 0 2541494 1800
2585 1150 900 32 0 1537504 1800
2937 1250 1000 32 0 339652 1800
3025 1250 1000 32 0 896467 1800
3113 1250 1000 64 0 702081 2100
3113 1300 1000 32 0 1059221 1800
3201 1250 900 32 0 1212470 1800
3201 1250 1000 64 0 1109686 2100
3201 1300 900 32 0 419492 1800
3201 1300 1000 32 0 771527 1800
3201 1300 1000 64 0 535409 2100
3289 1200 1000 64 0 847757 2100
3289 1250 1000 64 0 1949779 2100
3289 1300 900 32 0 933392 1800
3377 1250 1000 64 0 763726 2100
3465 1250 1000 64 0 4166 2100
3641 1300 1000 64 0 485492 2100
3729 1300 1000 64 0 20665 2100
A 640 650 664 954 8 3 251179856 0 42055254 1030 50 0 1090 56 0
640 800 600 2 2 1610 640
640 800 600 4 2 95917154 640
640 850 600 2 2 49192584 640
640 900 900 0 2 41487719 640
640 900 700 1 2 103084671 640
640 950 950 0 2 9405188 640
640 1000 1000 0 2 231710031 640
1752 1150 1000 8 0 4701811 1200
1816 1150 1000 8 0 6481333 1200
1880 1150 1000 8 0 4478266 1200
1944 1150 1000 8 0 22825832 1200
2008 1150 900 8 0 2849680 1200
2008 1150 1000 8 0 21754698 1200
2072 1150 900 8 0 4511243 1200
2072 1200 1000 8 0 21601320 1200
2136 1150 800 8 0 5842101 1200
2136 1150 900 8 0 7658969 1200
2136 1150 1000 16 0 15319084 1500
2136 1200 900 8 0 762097 1200
2200 1100 800 16 0 7001151 1500
2200 1100 900 16 0 2342374 1500
2200 1100 900 32 0 9072080 1500
2200 1100 1000 32 0 2104546 1800
2200 1150 800 8 0 8482580 1200
2200 1150 1000 16 0 5766726 1500
2264 1100 1000 32 0 3332562 1800
2456 1100 1000 32 0 636543 1800
2544 1150 1000 32 0 4274174 1800
2808 1200 1000 32 0 1043383 1800
2984 1250 1000 32 0 804735 1800
3072 1300 1000 32 0 1215933 1800
3160 1250 900 32 0 408841 1800
3160 1250 1000 64 0 1788853 2100
3160 1300 900 32 0 404959 1800
3160 1300 1000 32 0 575844 1800
3248 1200 1000 64 0 935672 2100
3248 1250 900 32 0 1992986 1800
3248 1250 1000 64 0 611588 2100
3248 1300 900 32 0 398513 1800
3336 1250 1000 64 0 2221058 2100
3424 1250 1000 64 0 156439 2100
3600 1300 1000 64 0 226163 2100
3688 1300 1000 64 0 181816 2100
T 448 458 1153 2538 12 4 513670749 0 39934440 880 66 3 1060 68 10
448 800 600 1 3 78166286 448
448 850 850 0 3 25858197 448
448 850 700 1 3 25998608 448
448 900 900 0 3 36688514 448
1693 1150 900 4 0 84052568 1153
1693 1200 900 2 0 42233420 1153
2053 1100 800 8 0 14181903 1200
2053 1100 900 16 0 17162913 1200
2053 1100 900 16 0 6298297 1500
2053 1100 1000 16 0 4286395 1500
2053 1100 900 32 0 12105519 1500
2053 1150 900 8 0 10385352 1200
2053 1150 1000 8 0 24142537 1200
2053 1200 900 4 0 31604489 1200
2233 1100 900 16 0 2635322 1500
2233 1100 900 32 0 2375163 1500
2293 1100 900 16 0 577497 1500
2293 1100 900 32 0 7548219 1500
2833 1250 1000 32 0 4033330 1800
2917 1200 1000 32 0 1013161 1800
2917 1200 1000 64 0 1116824 2100
2917 1250 1000 32 0 2156976 1800
3001 1200 900 32 0 2054156 1800
3001 1250 1000 64 0 3006939 2100
3085 1250 900 32 0 561209 1800
3169 1200 900 64 0 1066218 2100
3253 1200 900 64 0 1314639 2100
3337 1200 900 64 0 400978 2100
3337 1250 900 64 0 833492 2100
3421 1250 900 64 0 7719 2100
3505 1250 900 64 0 227816 2100
3589 1300 1000 64 0 602619 2100
3673 1300 1000 64 0 92733 2100
3757 1300 1000 64 0 207905 2100
3841 1300 1000 64 0 183482 2100
3925 1300 900 64 0 13434 2100
T 458 468 1130 2481 12 4 497245390 0 41058249 880 66 2 1090 68 10
458 800 600 1 3 54612898 458
458 850 850 0 3 20738272 458
458 850 700 1 3 50523699 458
458 900 900 0 3 48078693 458
1430 1150 900 2 0 4389927 1130
1670 1150 900 4 0 58135859 1130
1670 1200 900 2 0 55813232 1130
2030 1100 800 8 0 14457106 1200
2030 1100 900 8 0 2244798 1200
2030 1100 900 16 0 16356158 1200
2030 1100 900 16 0 6058268 1500
2030 1100 1000 16 0 4501144 1500
2030 1100 900 32 0 3974194 1500
2030 1100 1000 32 0 5912976 1500
2030 1150 900 8 0 6421146 1200
2030 1150 1000 8 0 27405358 1200
2030 1200 900 4 0 44494828 1200
2210 1100 900 16 0 2184943 1500
2210 1100 900 32 0 4074425 1500
2270 1100 900 16 0 3592079 1500
2270 1100 900 32 0 4871504 1500
2330 1100 900 32 0 1949957 1500
2786 1250 900 32 0 1332273 1500
2786 1250 1000 32 0 2547606 1800
2870 1200 1000 32 0 1054576 1800
2870 1200 1000 64 0 274466 2100
2870 1250 1000 32 0 2368431 1800
2954 1200 900 32 0 755266 1800
2954 1200 1000 32 0 457538 1800
2954 1200 1000 64 0 3857934 2100
3038 1200 900 32 0 1783406 1800
3122 1250 900 32 0 661338 1800
3206 1200 1000 64 0 1216442 2100
3290 1200 900 64 0 126 2100
3290 1200 1000 64 0 1495954 2100
3374 1250 1000 64 0 492583 2100
3542 1300 1000 64 0 560076 2100
3626 1300 1000 64 0 368754 2100
3710 1300 1000 64 0 252248 2100
3794 1300 1000 64 0 163260 2100
3878 1300 1000 64 0 62644 2100
T 468 478 1108 2424 12 4 482032530 0 41432132 910 66 2 1120 68 10
468 800 600 1 3 55736024 468
468 850 850 0 3 22140536 468
468 850 700 1 3 53497140 468
468 900 900 0 3 54451533 468
1648 1150 900 4 0 56173259 1108
1648 1200 900 2 0 53757706 1108
2008 1100 800 8 0 13516263 1200
2008 1100 900 8 0 2313562 1200
2008 1100 900 16 0 18258501 1200
2008 1100 900 16 0 4478655 1500
2008 1100 1000 16 0 4214529 1500
2008 1100 900 32 0 6855393 1500
2008 1150 900 8 0 8404910 1200
2008 1150 1000 8 0 28063754 1200
2008 1200 900 4 0 37392488 1200
2008 1200 1000 4 0 14785021 1200
2188 1100 900 16 0 2555186 1500
2188 1100 900 32 0 5790692 1500
2248 1100 900 16 0 5601100 1500
2248 1100 900 32 0 1708997 1500
2308 1100 900 32 0 5164023 1500
2308 1150 900 16 0 653047 1500
2764 1250 900 32 0 2269317 1500
2848 1200 1000 32 0 441490 1800
2848 1250 900 32 0 1829124 1500
2848 1250 1000 32 0 1585646 1800
2932 1200 1000 32 0 611623 1800
2932 1200 1000 64 0 3942577 2100
2932 1250 1000 32 0 773558 1800
3016 1200 900 32 0 1778369 1800
3016 1250 900 32 0 474526 1800
3016 1250 1000 32 0 188055 1800
3016 1250 1000 64 0 69909 2100
3100 1150 1000 64 0 478743 2100
3100 1250 900 32 0 650152 1800
3184 1200 900 64 0 1076986 2100
3268 1200 900 64 0 1651320 2100
3352 1250 1000 64 0 669596 2100
3520 1250 900 64 0 535927 2100
3604 1300 1000 64 0 524068 2100
3688 1300 1000 64 0 15009 2100
3772 1300 1000 64 0 150173 2100
3856 1300 1000 64 0 63622 2100
3940 1300 1000 64 0 43256 2100
T 478 488 1089 2378 12 4 467945490 0 41652154 910 64 2 1120 66 10
478 800 600 1 3 57339155 478
478 850 850 0 3 23222519 478
478 850 700 1 3 55524726 478
478 900 900 0 3 61120218 478
1689 1100 800 4 0 8329926 1089
1689 1150 900 4 0 65758889 1089
1689 1200 900 2 0 52564812 1089
1989 1100 800 8 0 13574128 1200
1989 1100 900 8 0 6224189 1200
1989 1100 900 16 0 18566875 1200
1989 1100 900 16 0 4743734 1500
1989 1100 1000 16 0 4642457 1500
1989 1100 900 32 0 2073931 1500
1989 1150 900 8 0 5650661 1200
1989 1150 1000 8 0 28910898 1200
1989 1200 900 4 0 34403555 1200
2169 1100 900 16 0 2067634 1500
2169 1100 900 32 0 6926028 1500
2229 1100 900 16 0 6100544 1500
2229 1100 900 32 0 1950102 1500
2289 1100 900 16 0 3441536 1500
2289 1100 900 32 0 5199612 1500
2745 1250 900 32 0 1229655 1500
2829 1250 900 32 0 3347174 1500
2829 1250 1000 32 0 1454163 1800
2913 1200 1000 32 0 711781 1800
2913 1200 1000 64 0 2665235 2100
2913 1250 1000 32 0 1513612 1800
2997 1200 900 32 0 1884952 1800
2997 1200 1000 32 0 91861 1800
2997 1200 1000 64 0 1622567 2100
2997 1250 1000 32 0 382303 1800
3081 1250 900 32 0 861662 1800
3165 1200 900 64 0 1197980 2100
3249 1200 900 64 0 1570489 2100
3333 1200 900 64 0 1069970 2100
3501 1250 900 64 0 42635 2100
3585 1300 1000 64 0 608614 2100
3669 1300 1000 64 0 289618 2100
3753 1300 1000 64 0 170413 2100
3837 1300 1000 64 0 81929 2100
3921 1300 1000 64 0 69636 2100
T 488 494 1077 2347 12 4 455336549 0 42147272 910 64 1 1120 68 9
488 800 600 1 3 57886126 488
488 850 850 0 3 24218063 488
488 850 700 1 3 57502897 488
488 900 900 0 3 6499171 488
488 950 950 0 3 58673893 488
1677 1150 900 4 0 67206398 1077
1677 1200 900 2 0 49265844 1077
1977 1100 800 8 0 14666396 1200
1977 1100 900 8 0 4672013 1200
1977 1100 900 16 0 17696108 1200
1977 1100 900 16 0 4878363 1500
1977 1100 1000 16 0 5448566 1500
1977 1100 900 32 0 3443302 1500
1977 1150 900 8 0 5221804 1200
1977 1150 1000 8 0 31788282 1200
1977 1200 900 4 0 27962061 1200
1977 1200 1000 4 0 17357306 1200
2157 1100 900 16 0 1583772 1500
2157 1100 900 32 0 6803423 1500
2217 1100 900 16 0 6447803 1500
2217 1100 900 32 0 2638199 1500
2277 1100 900 16 0 2898242 1500
2277 1100 900 32 0 4978535 1500
2793 1250 900 32 0 4056387 1500
2793 1250 1000 32 0 1560643 1800
2877 1200 1000 32 0 1118725 1800
2877 1200 1000 64 0 1086253 2100
2877 1250 1000 32 0 1761282 1800
2961 1200 900 32 0 2002337 1800
2961 1200 1000 32 0 162216 1800
2961 1200 1000 64 0 3475631 2100
3045 1200 900 32 0 1283670 1800
3129 1150 900 64 0 382157 2100
3213 1200 900 64 0 1523327 2100
3297 1200 900 64 0 1695486 2100
3381 1250 900 64 0 56934 2100
3549 1300 1000 64 0 626989 2100
3633 1300 1000 64 0 337177 2100
3717 1300 1000 64 0 264911 2100
3801 1300 1000 64 0 101281 2100
3885 1300 1000 64 0 84225 2100
T 494 510 1047 2275 12 4 442301663 0 41861103 910 64 0 1150 68 9
494 800 600 1 3 56555459 494
494 850 850 0 3 26049103 494
494 850 700 1 3 60459582 494
494 900 900 0 3 7561476 494
494 950 950 0 3 66176590 494
1647 1150 800 2 0 1478933 1047
1647 1150 900 4 0 44006621 1047
1647 1200 900 2 0 56597952 1047
1947 1100 800 8 0 14135081 1200
1947 1100 900 8 0 5799060 1200
1947 1100 900 16 0 17731602 1200
1947 1100 1000 16 0 8941388 1500
1947 1150 900 8 0 5456588 1200
1947 1150 1000 8 0 28621709 1200
1947 1200 900 4 0 26763068 1200
1947 1200 1000 4 0 35869977 1200
2127 1100 900 16 0 1473615 1500
2127 1100 1000 16 0 4432402 1500
2127 1100 900 32 0 325077 1500
2187 1100 900 16 0 3285757 1500
2187 1100 900 32 0 9564067 1500
2247 1100 900 16 0 6123823 1500
2247 1100 900 32 0 5387349 1500
2679 1200 900 32 0 663018 1500
2679 1200 1000 32 0 907201 1800
2763 1200 1000 32 0 83876 1800
2763 1250 900 32 0 3117661 1500
2763 1250 1000 32 0 944644 1800
2847 1200 1000 32 0 1231524 1800
2847 1250 1000 32 0 1613305 1800
2931 1200 900 32 0 131906 1800
2931 1200 1000 32 0 669574 1800
2931 1200 1000 64 0 4560320 2100
2931 1250 1000 32 0 9594 1800
3015 1200 900 32 0 1917225 1800
3015 1250 900 32 0 434606 1800
3015 1250 1000 32 0 87910 1800
3099 1250 900 32 0 571699 1800
3183 1200 900 64 0 1327623 2100
3267 1200 900 64 0 1708055 2100
3351 1250 900 64 0 323270 2100
3519 1250 900 64 0 669169 2100
3603 1300 1000 64 0 332229 2100
3687 1300 1000 64 0 291601 2100
3771 1300 1000 64 0 85845 2100
3855 1300 1000 64 0 78259 2100
3939 1300 900 64 0 80866 2100
T 510 526 1019 2208 12 4 420904014 0 42052704 940 64 0 1150 66 8
510 800 600 1 3 62199586 510
510 850 850 0 3 28124262 510
510 850 700 1 3 63983208 510
510 900 900 0 3 5169952 510
510 950 950 0 3 78853167 510
1679 1150 800 4 0 62195364 1019
1679 1200 900 2 0 42076059 1019
1919 1100 800 8 0 15101627 1200
1919 1100 900 8 0 4723172 1200
1919 1100 900 16 0 18172256 1200
1919 1100 1000 16 0 9143112 1500
1919 1150 900 8 0 2710551 1200
1919 1150 1000 8 0 34564209 1200
1919 1200 900 4 0 24624494 1200
1919 1200 1000 4 0 30609313 1200
2099 1100 1000 16 0 1154335 1500
2159 1100 900 16 0 1759970 1500
2159 1100 1000 16 0 4720206 1500
2159 1100 900 32 0 4364933 1500
2219 1100 900 16 0 7173654 1500
2219 1100 900 32 0 5838585 1500
2279 1100 900 16 0 1604130 1500
2279 1100 900 32 0 4805354 1500
2711 1250 900 32 0 1885050 1500
2795 1250 900 32 0 3426471 1500
2795 1250 1000 32 0 142174 1800
2879 1200 1000 32 0 1137071 1800
2879 1200 1000 64 0 240776 2100
2879 1250 1000 32 0 2649250 1800
2963 1200 900 32 0 1617145 1800
2963 1200 1000 64 0 4588366 2100
3047 1200 900 32 0 1934786 1800
3131 1150 900 64 0 3736 2100
3215 1200 900 64 0 1564893 2100
3299 1200 900 64 0 1233279 2100
3383 1250 900 64 0 120880 2100
3551 1250 900 64 0 706859 2100
3551 1300 900 64 0 32815 2100
3635 1300 900 64 0 371867 2100
3719 1300 900 64 0 327463 2100
3803 1300 900 64 0 57354 2100
3887 1300 900 64 0 131570 2100
T 526 542 990 2141 12 4 399790127 0 43438527 970 64 0 1180 64 8
526 800 600 1 3 61376848 526
526 850 850 0 3 29457775 526
526 850 700 1 3 67079331 526
526 900 900 0 3 4985166 526
526 950 950 0 3 91487717 526
1650 1150 800 2 0 51935027 990
1650 1150 800 4 0 27892954 990
1890 1100 800 8 0 14635717 1200
1890 1100 900 8 0 10454418 1200
1890 1100 900 16 0 18659130 1200
1890 1100 1000 16 0 8897202 1500
1890 1150 600 4 0 10879951 526
1890 1150 900 4 0 33089594 1200
1890 1150 1000 8 0 30384998 1200
1890 1200 700 4 0 37278001 526
2130 1100 1000 16 0 6827935 1500
2190 1100 900 16 0 2996405 1500
2190 1100 1000 16 0 2217359 1500
2190 1100 900 32 0 9854374 1500
2190 1150 1000 16 0 1133760 1500
2250 1100 900 16 0 6184486 1500
2250 1100 900 32 0 6671007 1500
2682 1200 1000 32 0 580438 1800
2766 1250 1000 32 0 3261356 1800
2850 1200 1000 32 0 1169768 1800
2850 1200 1000 64 0 1282037 2100
2850 1250 1000 32 0 2575944 1800
2934 1200 900 32 0 1742790 1800
2934 1200 1000 64 0 3646042 2100
3018 1200 900 32 0 1468626 1800
3102 1250 900 32 0 315904 1800
3186 1200 900 64 0 1324895 2100
3186 1200 1000 64 0 47930 2100
3270 1200 900 64 0 2234013 2100
3354 1250 1000 64 0 270555 2100
3522 1250 1000 64 0 820660 2100
3606 1300 1000 64 0 152898 2100
3690 1300 1000 64 0 86885 2100
3774 1300 1000 64 0 74983 2100
3858 1300 1000 64 0 76384 2100
3942 1300 1000 64 0 60104 2100
T 542 558 962 2084 12 4 379942708 0 43789918 970 60 0 1180 64 7
542 800 600 1 3 17606951 542
542 850 600 1 3 44795778 542
542 900 900 0 3 33635790 542
542 900 700 1 3 72683498 542
542 950 950 0 3 105030257 542
1682 1150 800 4 0 19072782 962
1682 1200 800 2 0 54717525 962
1862 1100 800 8 0 15473703 1200
1862 1100 900 8 0 11037241 1200
1862 1100 900 16 0 22382052 1200
1862 1100 1000 16 0 4742127 1500
1862 1150 600 4 0 31626394 542
1862 1150 900 4 0 33833398 1200
1862 1150 1000 8 0 29871613 1200
1862 1200 700 4 0 18586173 542
2162 1100 900 16 0 1590735 1500
2162 1100 1000 16 0 2464989 1500
2162 1100 900 32 0 2474951 1500
2162 1150 1000 16 0 8833842 1500
2222 1100 900 16 0 8683813 1500
2222 1100 900 32 0 9063133 1500
2282 1100 900 32 0 4263947 1500
2282 1100 1000 32 0 2267929 1800
2738 1200 1000 32 0 1277299 1800
2822 1200 1000 32 0 1678306 1800
2822 1250 1000 32 0 3642955 1800
2906 1200 900 32 0 272482 1800
2906 1200 1000 32 0 421913 1800
2906 1200 1000 64 0 4304988 2100
2990 1200 900 32 0 2622261 1800
2990 1200 1000 32 0 39616 1800
2990 1200 1000 64 0 267931 2100
3074 1250 900 32 0 404914 1800
3158 1200 1000 64 0 952149 2100
3242 1200 1000 64 0 2317181 2100
3326 1200 1000 64 0 492395 2100
3326 1250 1000 64 0 143905 2100
3494 1250 1000 64 0 733651 2100
3578 1300 1000 64 0 278777 2100
3662 1300 1000 64 0 179898 2100
3746 1300 1000 64 0 136532 2100
3830 1300 1000 64 0 41829 2100
3914 1300 1000 64 0 119796 2100
T 558 574 935 2028 12 4 361626386 0 43381382 1000 60 0 1210 66 6
558 850 600 1 3 65798161 558
558 900 900 0 3 34913701 558
558 900 700 1 3 75895277 558
558 950 950 0 3 7325875 558
558 1000 1000 0 3 110346888 558
1655 1200 800 2 0 36611740 935
1835 1100 800 8 0 17294283 1200
1835 1100 900 8 0 13260025 1200
1835 1100 1000 8 0 927222 1200
1835 1100 1000 16 0 26305601 1500
1835 1150 600 4 0 81326260 558
1835 1150 900 4 0 36235525 1200
1835 1150 1000 8 0 27234575 1200
2135 1100 900 16 0 1399996 1500
2135 1100 1000 16 0 2730824 1500
2135 1150 1000 16 0 7571234 1500
2195 1100 800 16 0 6167521 1500
2195 1100 900 16 0 3208345 1500
2195 1100 900 32 0 10831496 1500
2195 1100 1000 32 0 184972 1800
2195 1150 1000 16 0 442804 1500
2255 1100 800 16 0 937087 1500
2255 1100 1000 32 0 6893976 1800
2771 1250 1000 32 0 2839534 1800
2855 1200 900 32 0 653181 1800
2855 1200 1000 32 0 642458 1800
2855 1200 1000 64 0 94636 2100
2855 1250 1000 32 0 2526192 1800
2939 1200 900 32 0 1448324 1800
2939 1200 1000 64 0 4287793 2100
3023 1200 900 32 0 2015388 1800
3107 1250 900 32 0 130377 1800
3191 1200 900 64 0 1854602 2100
3275 1200 900 64 0 1991588 2100
3359 1250 900 64 0 50779 2100
3527 1250 900 64 0 886837 2100
3611 1300 900 64 0 235704 2100
3695 1300 900 64 0 113045 2100
3779 1300 900 64 0 41639 2100
3863 1300 900 64 0 80438 2100
3947 1300 900 64 0 56351 2100
T 574 590 907 1976 12 4 343529279 0 44203996 1030 60 0 1240 66 6
574 900 900 0 3 36767720 574
574 900 700 1 3 125476507 574
574 950 950 0 3 7123636 574
574 1000 1000 0 3 124876516 574
1687 1150 800 4 0 84549755 907
1687 1200 800 2 0 53567960 907
1807 1100 800 8 0 17198616 1200
1807 1100 900 8 0 13233796 1200
1807 1100 1000 8 0 27877174 1200
1807 1100 1000 16 0 29303071 1500
1807 1150 900 4 0 31160979 1200
2107 1150 1000 16 0 44946 1500
2167 1100 900 16 0 4286841 1500
2167 1100 900 32 0 6350182 1500
2167 1150 1000 16 0 9990428 1500
2227 1100 800 16 0 6763419 1500
2227 1100 900 16 0 1545114 1500
2227 1100 900 32 0 3702750 1500
2227 1100 1000 32 0 6841778 1800
2743 1200 1000 32 0 1279772 1800
2743 1250 1000 32 0 32434 1800
2827 1200 1000 32 0 1372404 1800
2827 1250 1000 32 0 3824902 1800
2911 1200 900 32 0 962033 1800
2911 1200 1000 32 0 349914 1800
2911 1200 1000 64 0 4303358 2100
2995 1200 900 32 0 2590404 1800
2995 1250 1000 64 0 261818 2100
3079 1250 900 32 0 9074 1800
3163 1200 900 64 0 1205849 2100
3163 1200 1000 64 0 111974 2100
3247 1200 900 64 0 2477158 2100
3331 1200 900 64 0 365361 2100
3499 1250 900 64 0 498338 2100
3583 1300 900 64 0 314930 2100
3667 1300 900 64 0 186374 2100
3751 1300 900 64 0 148607 2100
3835 1300 900 64 0 27277 2100
3919 1300 900 64 0 83579 2100
T 590 606 880 1927 12 4 325920548 0 44451389 1060 62 0 1240 66 5
590 900 900 0 3 38404410 590
590 900 700 1 3 123204026 590
590 950 950 0 3 6573895 590
590 1000 1000 0 3 141345850 590
1660 1100 700 4 0 12017617 880
1660 1200 800 2 0 63053377 880
1780 1100 800 8 0 14965473 1200
1780 1100 900 8 0 10820001 1200
1780 1100 1000 8 0 30513774 1200
1780 1100 1000 16 0 23413922 1500
1780 1150 700 4 0 66109514 590
1780 1150 900 4 0 28547435 1200
2140 1150 800 8 0 6937826 1200
2140 1150 1000 16 0 10066271 1500
2200 1100 800 16 0 5017622 1500
2200 1100 900 16 0 4057965 1500
2200 1100 900 32 0 10149608 1500
2200 1100 1000 32 0 1613546 1800
2200 1150 900 16 0 1451145 1500
2200 1150 1000 16 0 2815200 1500
2260 1100 800 16 0 1298657 1500
2260 1100 1000 32 0 5788742 1800
2776 1150 900 32 0 28406 1800
2776 1200 900 32 0 781483 1800
2776 1200 1000 32 0 1169966 1800
2776 1250 1000 32 0 3867572 1800
2860 1200 900 32 0 1059554 1800
2860 1200 1000 64 0 3324609 2100
2944 1200 900 32 0 2492653 1800
2944 1200 1000 64 0 1839560 2100
3028 1200 900 32 0 163815 1800
3196 1200 900 64 0 1212529 2100
3196 1200 1000 64 0 802914 2100
3196 1250 900 32 0 303638 1800
3280 1200 900 64 0 1761948 2100
3364 1250 900 64 0 193445 2100
3448 1250 900 64 0 131508 2100
3532 1300 900 64 0 557309 2100
3616 1300 900 64 0 309195 2100
3700 1300 900 64 0 122895 2100
3784 1300 900 64 0 13693 2100
3868 1300 900 64 0 125515 2100
T 606 622 856 1882 12 4 310455754 0 44661992 1060 58 0 1270 66 5
606 900 900 0 3 39695289 606
606 900 700 1 3 125547913 606
606 950 950 0 3 7063771 606
606 1000 1000 0 3 160424243 606
1696 1100 700 4 0 41387880 856
1696 1150 800 4 0 57403725 856
1696 1200 800 2 0 62267327 856
1756 1100 900 8 0 18914219 1200
1756 1100 1000 8 0 32692333 1200
2056 1150 800 8 0 2428367 1200
2056 1150 1000 16 0 15962712 1500
2116 1150 800 8 0 13813359 1200
2116 1150 1000 16 0 3637863 1500
2176 1100 900 16 0 3075695 1500
2176 1100 900 32 0 6370743 1500
2176 1150 900 16 0 1240245 1500
2176 1150 1000 16 0 4150903 1500
2176 1200 900 8 0 7979022 1200
2236 1100 800 16 0 6761320 1500
2236 1100 900 16 0 1975470 1500
2236 1100 900 32 0 4078173 1500
2236 1100 1000 32 0 6661894 1800
2668 1200 1000 32 0 1189957 1800
2752 1200 1000 32 0 3226675 1800
2836 1200 900 32 0 688587 1800
2836 1200 1000 32 0 602474 1800
2836 1200 1000 64 0 1360418 2100
2836 1250 1000 32 0 1071890 1800
2920 1200 900 32 0 1291323 1800
2920 1200 1000 64 0 2918637 2100
3004 1200 900 32 0 1456669 1800
3172 1200 1000 64 0 1353905 2100
3172 1250 900 32 0 985019 1800
3256 1200 900 64 0 2202388 2100
3340 1250 900 64 0 502520 2100
3424 1250 900 64 0 258422 2100
3508 1250 900 64 0 144799 2100
3592 1300 900 64 0 647711 2100
3676 1300 900 64 0 154828 2100
3760 1300 900 64 0 1883 2100
3844 1300 900 64 0 37684 2100
3928 1300 900 64 0 54022 2100
T 622 638 828 1838 12 4 294746953 0 43347904 1090 58 0 1270 64 4
622 900 900 0 3 40901317 622
622 900 700 1 3 128392317 622
622 950 950 0 3 7538422 622
622 1000 1000 0 3 175386603 622
1668 1100 700 4 0 104065569 828
1668 1200 800 2 0 51450264 828
1728 1100 900 8 0 17450843 1200
1728 1100 1000 8 0 35813922 1200
2028 1150 900 8 0 3339253 1200
2088 1150 900 8 0 6985755 1200
2088 1150 1000 16 0 15483484 1500
2148 1150 800 8 0 12780380 1200
2148 1150 1000 16 0 4032899 1500
2148 1200 900 8 0 2618876 1200
2208 1100 800 16 0 6160808 1500
2208 1100 900 16 0 2890363 1500
2208 1100 900 32 0 9585986 1500
2208 1100 1000 32 0 2659091 1800
2208 1150 900 16 0 1427111 1500
2208 1150 1000 16 0 2751176 1500
2208 1200 900 8 0 2659629 1200
2268 1100 800 16 0 806283 1500
2268 1100 1000 32 0 5591021 1800
2700 1200 1000 32 0 1487256 1800
2784 1200 1000 32 0 1011930 1800
2784 1250 1000 32 0 2243655 1800
2868 1200 900 32 0 681726 1800
2868 1200 1000 32 0 637061 1800
2868 1200 1000 64 0 2030740 2100
2868 1250 1000 32 0 886445 1800
2952 1200 900 32 0 1920173 1800
2952 1200 1000 64 0 2421583 2100
3036 1200 900 32 0 845052 1800
3204 1200 900 64 0 437886 2100
3204 1200 1000 64 0 1857712 2100
3204 1250 900 32 0 488138 1800
3288 1200 900 64 0 1079751 2100
3372 1250 900 64 0 601830 2100
3540 1250 900 64 0 492895 2100
3624 1300 900 64 0 554239 2100
3708 1300 900 64 0 68234 2100
3792 1300 900 64 0 42466 2100
3876 1300 900 64 0 145024 2100
T 638 650 809 1806 12 4 280555067 0 44244591 1090 56 0 1300 64 4
638 900 900 0 3 41484254 638
638 900 700 1 3 129848638 638
638 950 950 0 3 5608190 638
638 1000 1000 0 3 191100415 638
1649 1100 700 4 0 52693457 809
1649 1150 700 2 0 50472806 809
1709 1100 900 8 0 17841339 1200
1709 1100 1000 8 0 35931384 1200
1709 1150 700 4 0 47325369 638
2069 1150 900 8 0 11732296 1200
2069 1150 1000 16 0 3617538 1500
2129 1150 800 8 0 9137199 1200
2129 1150 1000 16 0 13895404 1500
2189 1100 900 16 0 3649227 1500
2189 1100 900 32 0 8338301 1500
2189 1150 1000 16 0 5871023 1500
2189 1200 900 8 0 8612121 1200
2249 1100 800 16 0 6576588 1500
2249 1100 900 16 0 1560025 1500
2249 1100 1000 32 0 9236086 1800
2681 1200 1000 32 0 130450 1800
2765 1200 1000 32 0 3762414 1800
2849 1200 900 32 0 641791 1800
2849 1200 1000 32 0 716777 1800
2849 1200 1000 64 0 1761812 2100
2849 1250 1000 32 0 1109445 1800
2933 1200 900 32 0 1628390 1800
2933 1200 1000 64 0 2630563 2100
3017 1200 900 32 0 765333 1800
3185 1200 900 64 0 1662950 2100
3185 1250 900 32 0 1123737 1800
3269 1200 900 64 0 1605254 2100
3353 1250 900 64 0 692043 2100
3437 1250 900 64 0 71227 2100
3521 1300 900 64 0 294361 2100
3605 1300 900 64 0 604837 2100
3689 1300 900 64 0 215873 2100
3941 1300 900 64 0 51445 2100
R 15 20 3715 4000 12 4 980221678 0 15800679 0 0 0 0 0 0
3888 1300 800 32 1 247843 2100
3900 1250 800 64 1 806028 2100
3900 1300 800 64 1 1723774 2100
R 20 25 3519 4000 12 4 978404483 0 16287137 0 0 0 0 0 0
3519 1200 800 64 1 436330 2100
3519 1250 800 32 1 1107175 2100
3855 1300 900 32 1 1043673 2100
3939 1250 800 64 1 562419 2100
3939 1300 800 64 1 958787 2100
R 25 30 3354 4000 12 4 976102152 0 16648984 0 0 0 0 0 0
3354 1200 800 32 1 514649 2100
3354 1200 800 64 1 1043329 2100
3354 1250 900 32 1 1020355 2100
3858 1300 900 32 1 1632496 2100
3942 1250 800 64 1 550928 2100
3942 1300 800 64 1 1287111 2100
R 30 40 3086 4000 12 4 916000000 0 45722203 0 0 0 0 0 0
3086 1150 900 32 1 1301865 2100
3086 1150 800 64 1 3832547 2100
3086 1200 900 32 1 1629054 2100
3086 1250 1000 16 1 2666051 2100
3086 1250 900 32 1 707927 2100
3170 1250 1000 16 1 3632139 2100
3170 1250 900 32 1 336939 2100
3254 1250 1000 16 1 229242 2100
3422 1300 900 16 1 352300 2100
3422 1300 1000 16 1 5445962 2100
3506 1150 800 64 1 888736 2100
3506 1300 900 32 1 242808 2100
3842 1300 900 32 1 2056123 2100
3926 1250 800 64 1 1870096 2100
3926 1300 800 64 1 3097927 2100
R 40 55 2787 3740 12 4 958716316 0 21577502 0 0 0 0 0 0
2787 1100 900 32 1 125918 2100
2787 1150 900 16 1 516175 2100
2787 1150 900 32 1 700975 2100
2787 1200 1000 16 1 300634 2100
2787 1200 900 32 1 1289765 2100
2787 1200 1000 32 1 629185 2100
2787 1250 1000 16 1 4748319 2100
2871 1150 900 32 1 158295 2100
2955 1150 900 32 1 234994 2100
3039 1150 900 32 1 238621 2100
3123 1300 1000 16 1 218127 2100
3207 1200 900 32 1 131831 2100
3207 1300 1000 16 1 749434 2100
3459 1300 900 16 1 662437 2100
3459 1300 1000 16 1 3245063 2100
3627 1150 800 64 1 581961 2100
3627 1200 800 32 1 644794 2100
3627 1200 800 64 1 1233972 2100
3627 1250 800 32 1 83329 2100
3627 1250 900 32 1 130802 2100
3627 1250 800 64 1 708833 2100
3627 1300 900 32 1 1172730 2100
R 55 70 2555 3383 12 4 935790026 0 34074632 0 0 0 0 0 0
2555 1100 900 16 1 1302845 2100
2555 1150 900 16 1 292337 2100
2555 1150 1000 16 1 1086855 2100
2555 1150 900 32 1 1494514 2100
2555 1150 1000 32 1 810642 2100
2555 1200 1000 8 1 5901780 2100
2555 1200 1000 16 1 1696019 2100
2807 1200 1000 16 1 48037 2100
2975 1150 900 32 1 383730 2100
2975 1250 1000 16 1 347499 2100
2975 1300 1000 8 1 1556460 2100
3059 1300 1000 8 1 6347293 2100
3383 1150 800 32 1 1006966 2100
3383 1200 800 32 1 287822 2100
3383 1200 800 64 1 2539703 2100
3383 1250 900 16 1 1139313 2100
3383 1250 900 32 1 474683 2100
3383 1300 900 16 1 196268 2100
3383 1300 1000 16 1 1480814 2100
3383 1300 900 32 1 541775 2100
R 70 90 2314 3008 12 4 908199559 0 41377240 0 0 0 0 0 0
2314 1100 1000 16 1 4665328 2100
2314 1150 1000 8 1 3479296 2100
2314 1200 1000 8 1 13462641 2100
2938 1300 1000 8 1 2662752 2100
3008 1100 800 64 1 3656885 2100
3008 1150 900 32 1 1564611 2100
3008 1150 800 64 1 671384 2100
3008 1200 900 16 1 1713653 2100
3008 1200 900 32 1 2471622 2100
3008 1250 1000 16 1 646358 2100
3008 1300 1000 8 1 10861910 2100
3008 1300 1000 16 1 2725457 2100
3946 1300 800 64 0 641312 2100
R 90 110 2119 2707 12 4 882082909 0 45289218 0 0 0 0 0 0
2119 1150 1000 8 1 8241918 2100
2119 1200 1000 4 1 4592451 2100
2299 1200 1000 4 1 31017145 2100
2707 1100 800 32 1 1566948 2100
2707 1100 900 32 1 350719 2100
2707 1150 900 16 1 2358578 2100
2707 1150 900 32 1 2912972 2100
2707 1200 1000 16 1 5027525 2100
2707 1250 1000 8 1 5419357 2100
2707 1300 1000 8 1 3147649 2100
3007 1200 800 64 0 3865479 2100
3427 1300 800 64 0 363052 2100
3511 1300 800 64 0 1699047 2100
3595 1300 800 64 0 287996 2100
3679 1300 800 64 0 322374 2100
3763 1300 800 64 0 170670 2100
3847 1300 800 64 0 84004 2100
R 110 130 1958 2455 12 4 837555396 0 51595588 0 0 0 0 0 0
1958 1150 1000 4 1 8795695 1800
1958 1200 1000 2 1 33169950 1800
2258 1200 1000 4 1 7196423 1800
2258 1250 1000 4 1 14188812 1800
2455 1100 900 16 1 4127897 1800
2455 1100 800 32 1 740806 1800
2455 1100 900 32 1 4185837 1800
2455 1150 900 8 1 4321331 1800
2455 1150 900 16 1 1759267 1800
2455 1150 1000 16 1 803464 1800
2455 1200 1000 8 1 2817204 1800
2455 1200 1000 16 1 4665336 1800
2455 1250 1000 8 1 8738688 1800
2858 1150 800 32 0 2346923 1800
2858 1200 800 32 0 940949 1800
2858 1200 800 64 0 5089704 1800
3194 1200 700 64 0 193053 1800
3194 1250 800 64 0 1031204 1800
3278 1250 700 64 0 1409440 1800
3362 1250 700 64 0 1189287 1800
3446 1300 700 64 0 882688 1800
3530 1300 700 64 0 300996 1800
3614 1300 700 64 0 472948 1800
3698 1300 700 64 0 281126 1800
R 130 150 1819 2238 12 4 799583101 0 51726456 0 0 0 0 0 0
1819 1200 1000 1 1 50962369 1800
1819 1200 1000 2 1 12490133 1800
2238 1100 900 16 1 8221517 1800
2238 1150 900 8 1 5962337 1800
2238 1150 1000 8 1 2366660 1800
2238 1150 1000 16 1 6978659 1800
2238 1200 1000 4 1 17397540 1800
2238 1200 1000 8 1 9009991 1800
2238 1250 1000 2 1 10005392 1800
2671 1150 800 32 0 2112682 1800
2671 1200 800 32 0 780617 1800
2671 1200 900 32 0 7598521 1800
3007 1250 800 32 0 2072804 1800
3007 1250 800 64 0 2182103 1800
3091 1250 800 32 0 1172843 1800
3091 1250 800 64 0 2104704 1800
3175 1250 800 32 0 1354060 1800
3259 1200 700 64 0 787825 1800
3343 1250 700 64 0 1575157 1800
3427 1250 700 64 0 1031078 1800
3511 1300 700 64 0 302076 1800
3595 1300 700 64 0 429348 1800
3679 1300 700 64 0 196733 1800
3763 1300 700 64 0 205686 1800
3847 1300 700 64 0 181134 1800
3931 1300 700 64 0 8486 1800
R 150 170 1696 2050 12 4 746609609 0 50488580 0 0 0 0 0 0
1696 1200 1000 1 1 68663879 1500
1696 1200 1000 2 1 1955537 1500
1756 1200 1000 2 1 3629974 1500
2050 1100 900 8 1 11398149 1500
2050 1100 900 16 1 12389250 1500
2050 1150 900 4 1 14622559 1500
2050 1150 1000 8 1 11455749 1500
2050 1200 1000 4 1 14558059 1500
2050 1250 1000 2 1 19690389 1500
2584 1100 700 32 0 2778257 1500
2584 1150 700 32 0 975134 1500
2584 1150 800 32 0 2047488 1500
2584 1200 800 16 0 7700775 1500
2584 1200 800 32 0 8128902 1500
2584 1250 900 16 0 4130161 1500
2920 1200 700 32 0 3346298 1500
2920 1200 900 64 0 4544215 1800
3004 1200 900 64 0 804101 1800
3088 1250 700 32 0 1588069 1500
3088 1250 900 64 0 548883 1800
3172 1250 700 32 0 617604 1500
3256 1200 800 64 0 2467414 1800
3256 1250 900 64 0 45337 1800
3340 1200 800 64 0 923154 1800
3340 1200 1000 64 0 182647 2100
3424 1250 800 64 0 650599 1800
3508 1250 800 64 0 680262 1800
3592 1300 800 64 0 368954 1800
3676 1300 800 64 0 448391 1800
3760 1300 800 64 0 318089 1800
3844 1300 800 64 0 43548 1800
R 170 190 1590 1882 12 4 708844561 0 50369131 0 0 0 0 0 0
1590 1200 1000 1 1 69769630 1500
1882 1100 900 4 1 10905661 1500
1882 1100 900 8 1 24194318 1500
1882 1150 900 4 1 5455437 1500
1882 1150 1000 4 1 14800730 1500
1882 1200 1000 2 1 20740355 1500
1882 1250 1000 1 1 31642456 1500
2430 1150 800 16 0 7595478 1500
2430 1150 800 32 0 12468350 1500
2430 1200 800 16 0 2123040 1500
2430 1200 900 16 0 2875200 1500
2430 1250 900 16 0 14686962 1500
2850 1200 700 32 0 1946225 1500
2850 1200 1000 64 0 26988 1800
2850 1250 800 32 0 4441921 1500
2934 1200 700 32 0 3090104 1500
2934 1200 900 64 0 3467958 1800
2934 1200 1000 64 0 2299288 1800
3018 1200 900 64 0 302685 1800
3102 1250 700 32 0 190325 1500
3102 1250 900 64 0 709212 1800
3186 1200 800 64 0 758090 1800
3270 1200 800 64 0 1894296 1800
3354 1250 800 64 0 513204 1800
3438 1250 800 64 0 836480 1800
3522 1250 800 64 0 352078 1800
3606 1300 800 64 0 361993 1800
3690 1300 800 64 0 674953 1800
3774 1300 800 64 0 398933 1800
3858 1300 800 64 0 18032 1800
3942 1300 800 64 0 45945 1800
R 190 210 1494 1731 12 4 714265437 0 40758268 0 0 0 0 0 0
1494 1200 1000 1 1 45222650 1200
1731 1100 800 4 1 11505522 1200
1731 1100 900 4 1 17168740 1200
1731 1100 900 8 1 15754819 1200
1731 1150 900 2 1 21939597 1200
1731 1200 900 1 1 53045807 1200
1731 1250 1000 1 1 5701255 1200
2394 1100 900 32 0 4851406 1500
2394 1150 700 16 0 7153604 1200
2394 1150 800 16 0 1388929 1200
2394 1150 1000 32 0 9066680 1500
2394 1200 800 8 0 9402523 1200
2394 1200 800 16 0 13740567 1200
2394 1250 800 8 0 2892235 1200
2394 1250 900 8 0 6822577 1200
2790 1200 900 32 0 3380319 1500
2790 1200 1000 32 0 968327 1800
2790 1200 1000 64 0 2502922 1800
2874 1200 1000 32 0 2216866 1800
2874 1200 900 64 0 1121985 1800
2874 1200 1000 64 0 1063925 1800
2958 1200 900 64 0 596220 1800
3042 1200 900 64 0 662379 1800
3126 1250 1000 32 0 68628 1800
3126 1250 900 64 0 1179940 1800
3210 1200 1000 64 0 1407698 2100
3294 1200 1000 64 0 999844 2100
3378 1250 1000 64 0 751768 2100
3462 1250 1000 64 0 278601 2100
3546 1250 1000 64 0 208688 2100
3630 1300 800 64 0 347487 1800
3714 1300 800 64 0 351939 1800
3798 1300 800 64 0 4549 1800
3882 1300 1000 64 0 7318 2100
R 210 230 1406 1673 12 4 670440143 0 42444151 0 0 0 0 0 0
1406 1200 1000 1 1 60912693 1200
1673 1100 800 4 1 15778859 1200
1673 1100 900 4 1 17980650 1200
1673 1100 900 8 1 2930742 1200
1673 1150 900 2 1 22422097 1200
1673 1200 900 1 1 32286529 1200
1673 1250 1000 1 1 42678619 1200
2306 1100 700 16 0 7885095 1200
2306 1100 900 32 0 4066042 1500
2306 1100 1000 32 0 9193920 1500
2306 1150 700 16 0 1440531 1200
2306 1150 800 16 0 3075752 1200
2306 1200 800 8 0 12868880 1200
2306 1200 800 16 0 12879961 1200
2306 1250 900 8 0 18535216 1200
2762 1150 1000 32 0 1166127 1800
2762 1150 900 64 0 251577 1800
2762 1150 1000 64 0 2975606 1800
2762 1200 900 32 0 2883394 1500
2762 1200 1000 32 0 933855 1800
2762 1250 900 32 0 2497926 1500
2846 1150 1000 32 0 2320079 1800
2846 1150 900 64 0 1085462 1800
2846 1200 900 64 0 286856 1800
2930 1200 900 64 0 88430 1800
3014 1200 900 64 0 999837 1800
3098 1250 900 64 0 1470480 1800
3182 1200 800 64 0 284771 1800
3266 1200 800 64 0 947802 1800
3350 1200 1000 64 0 364646 2100
3350 1250 800 64 0 596606 1800
3434 1250 800 64 0 557230 1800
3518 1250 800 64 0 220888 1800
3602 1300 800 64 0 335395 1800
3686 1300 800 64 0 612797 1800
3770 1300 800 64 0 78193 1800
3938 1300 1000 64 0 22179 2100
R 230 250 1328 1628 12 4 623740194 0 43926537 0 0 0 0 0 0
1328 1150 1000 1 1 72058675 1200
1628 1100 800 4 1 16385305 1200
1628 1100 900 4 1 19855813 1200
1628 1150 900 2 1 24398937 1200
1628 1200 900 1 1 20816791 1200
1628 1250 1000 1 1 77668565 1200
2228 1100 700 16 0 8345700 1200
2228 1100 1000 32 0 12448931 1500
2228 1150 800 16 0 17548381 1200
2228 1200 800 8 0 18274750 1200
2228 1250 900 8 0 18500622 1200
2744 1150 1000 32 0 1045383 1800
2744 1150 1000 64 0 2903609 1800
2744 1200 900 32 0 2629925 1500
2744 1200 1000 32 0 971192 1800
2744 1250 700 16 0 1279026 1200
2744 1250 900 32 0 721685 1500
2744 1250 1000 32 0 3983817 1500
2828 1150 1000 32 0 2692415 1800
2828 1150 900 64 0 1157929 1800
2828 1200 1000 64 0 527544 1800
2912 1200 900 64 0 108664 1800
2996 1200 900 64 0 1491999 1800
3080 1200 900 64 0 464151 1800
3080 1250 900 64 0 739643 1800
3164 1250 900 64 0 328695 1800
3248 1200 800 64 0 812321 1800
3332 1200 800 64 0 498441 1800
3332 1250 800 64 0 546595 1800
3416 1250 800 64 0 536516 1800
3584 1300 800 64 0 527659 1800
3668 1300 800 64 0 725598 1800
3752 1300 800 64 0 58531 1800
3836 1300 800 64 0 33549 1800
3920 1300 800 64 0 45930 1800
R 250 270 1256 1587 12 4 585602185 0 44456432 0 0 0 0 0 0
1256 1150 1150 0 1 111982307 1200
1556 1150 900 1 1 9835824 1200
1556 1200 1000 1 1 5738017 1200
1587 1100 800 4 1 17594151 1200
1587 1100 900 4 1 21752967 1200
1587 1150 900 1 1 6175343 1200
1587 1150 900 2 1 33803687 1200
1587 1200 1000 1 1 52890714 1200
2156 1100 700 16 0 11009712 1200
2156 1100 900 32 0 5231523 1500
2156 1100 1000 32 0 11249853 1500
2156 1150 800 8 0 14700204 1200
2156 1150 800 16 0 16384840 1200
2156 1200 800 8 0 4030882 1200
2156 1200 900 8 0 21931102 1200
2624 1200 900 32 0 3571651 1500
2708 1150 1000 32 0 19805 1800
2708 1200 900 32 0 1699429 1500
2708 1200 1000 32 0 1714267 1800
2708 1250 900 32 0 1601790 1500
2792 1150 1000 32 0 1972897 1800
2792 1200 1000 32 0 1047059 1800
2792 1200 900 64 0 699606 1800
2792 1200 1000 64 0 2437556 1800
2876 1200 1000 32 0 104689 1800
2876 1200 900 64 0 1206448 1800
2960 1200 1000 32 0 808303 1800
2960 1200 900 64 0 1586366 1800
3044 1200 900 64 0 1196815 1800
3128 1250 900 64 0 669099 1800
3212 1200 1000 64 0 774032 2100
3296 1200 1000 64 0 320356 2100
3296 1250 1000 64 0 905487 2100
3380 1250 1000 64 0 1037184 2100
3464 1250 1000 64 0 5198 2100
3548 1300 1000 64 0 273377 2100
3632 1300 1000 64 0 506927 2100
3716 1300 1000 64 0 100136 2100
3800 1300 1000 64 0 51510 2100
3884 1300 1000 64 0 120293 2100
R 270 290 1188 1548 12 4 546386407 0 45558365 0 0 0 0 0 0
1188 1100 1100 0 1 34634980 1188
1188 1150 1150 0 1 106099332 1188
1548 1100 800 2 1 15942855 1188
1548 1100 800 4 1 14319752 1188
1548 1100 900 4 1 17594293 1188
1548 1100 800 8 1 8914563 1188
1548 1100 900 8 1 15577801 1188
1548 1150 900 1 1 16390273 1188
1548 1150 900 2 1 18755297 1188
1548 1200 1000 1 1 58276194 1188
2088 1100 800 16 0 3823941 1200
2088 1100 900 16 0 1860690 1200
2088 1100 1000 16 0 9658627 1500
2088 1100 1000 32 0 15196540 1500
2088 1150 800 8 0 12902151 1200
2088 1150 900 8 0 10511648 1200
2088 1150 900 16 0 16919551 1200
2388 1150 900 32 0 2039981 1500
2388 1150 1000 32 0 3890201 1500
2616 1200 900 32 0 3172745 1500
2700 1150 1000 32 0 1158052 1800
2700 1150 900 64 0 2242378 1800
2700 1200 900 32 0 1678168 1500
2700 1200 1000 32 0 1668388 1800
2700 1250 900 32 0 154873 1500
2784 1150 1000 32 0 3034188 1800
2784 1150 900 64 0 802073 1800
2784 1200 900 64 0 316770 1800
2784 1200 1000 64 0 1059978 1800
2868 1200 900 64 0 734791 1800
2952 1200 900 64 0 792211 1800
3036 1200 900 64 0 1280120 1800
3120 1250 900 64 0 1487449 1800
3204 1200 1000 64 0 1493234 2100
3288 1200 1000 64 0 822170 2100
3372 1250 1000 64 0 311162 2100
3540 1300 1000 64 0 362295 2100
3624 1300 1000 64 0 670427 2100
3708 1300 1000 64 0 69807 2100
3792 1300 1000 64 0 133291 2100
3876 1300 1000 64 0 102007 2100
R 290 310 1127 1510 12 4 503436728 0 45054882 0 0 0 0 0 0
1127 1100 1100 0 1 38954135 1127
1127 1150 1150 0 1 124899211 1127
1487 1200 1000 1 1 10489798 1127
1510 1100 800 2 1 31896903 1127
1510 1100 800 4 1 18743752 1127
1510 1100 900 4 1 18404404 1127
1510 1100 800 8 1 26158855 1127
1510 1150 900 1 1 40822437 1127
1510 1200 1000 1 1 35808759 1127
2027 1100 800 8 0 7538168 1200
2027 1100 800 16 0 2435329 1200
2027 1100 900 16 0 20785390 1200
2027 1100 1000 16 0 6585632 1500
2027 1100 1000 32 0 4000907 1500
2027 1150 900 8 0 19566989 1200
2327 1150 1000 16 0 3614411 1500
2327 1150 1000 32 0 5359020 1500
2387 1150 1000 16 0 124758 1500
2387 1150 1000 32 0 2902025 1500
2447 1150 900 32 0 150172 1500
2447 1200 1000 16 0 4845076 1500
2615 1200 900 16 0 165019 1500
2615 1200 1000 16 0 1015558 1500
2615 1200 900 32 0 3451835 1500
2699 1150 1000 32 0 1471354 1800
2699 1150 900 64 0 3024680 1800
2699 1200 900 32 0 1753969 1500
2699 1200 1000 32 0 1544758 1800
2699 1250 1000 16 0 1349638 1500
2783 1150 1000 32 0 2274053 1800
2783 1150 900 64 0 1332859 1800
2951 1200 1000 32 0 656848 1800
2951 1200 900 64 0 1244353 1800
3035 1200 900 64 0 1579347 1800
3119 1250 1000 32 0 306209 1800
3119 1250 900 64 0 999182 1800
3203 1200 1000 64 0 1597183 2100
3287 1200 1000 64 0 549839 2100
3371 1250 1000 64 0 222634 2100
3539 1300 1000 64 0 671841 2100
3623 1300 1000 64 0 675957 2100
3707 1300 1000 64 0 196899 2100
3791 1300 1000 64 0 119331 2100
3875 1300 1000 64 0 18936 2100
R 310 330 1070 1475 12 4 461358936 0 44978585 0 0 0 0 0 0
1070 1050 1050 0 1 42532802 1070
1070 1100 1100 0 1 8838095 1070
1070 1150 1150 0 1 143830490 1070
1475 1100 800 1 1 607442 1070
1475 1100 800 2 1 36545210 1070
1475 1100 800 4 1 43856623 1070
1475 1150 900 1 1 84111419 1070
1970 1100 800 8 0 14188306 1200
1970 1100 900 8 0 2592246 1200
1970 1100 800 16 0 3170686 1200
1970 1100 900 16 0 19610441 1200
1970 1100 1000 16 0 6107564 1500
1970 1150 900 8 0 36532963 1200
2270 1150 1000 16 0 5643574 1500
2270 1150 1000 32 0 6999921 1500
2330 1150 900 16 0 5503311 1500
2330 1150 1000 16 0 1739471 1500
2330 1150 1000 32 0 1913496 1500
2390 1150 1000 16 0 28242 1500
2390 1150 900 32 0 2182897 1500
2390 1150 1000 32 0 931961 1500
2618 1200 1000 16 0 232186 1500
2618 1200 900 32 0 3237679 1500
2702 1150 1000 32 0 1131296 1800
2702 1150 900 64 0 853554 1800
2702 1150 1000 64 0 2892965 1800
2702 1200 900 32 0 1884389 1500
2702 1200 1000 32 0 1636301 1800
2702 1250 1000 16 0 1146521 1500
2786 1150 1000 32 0 2668965 1800
2786 1150 900 64 0 190380 1800
2870 1200 900 64 0 1114880 1800
2954 1200 1000 32 0 155941 1800
2954 1200 900 64 0 1492926 1800
3038 1200 900 64 0 1415122 1800
3122 1250 900 64 0 615869 1800
3206 1200 1000 64 0 1157969 2100
3290 1200 1000 64 0 1213717 2100
3290 1250 1000 64 0 328667 2100
3374 1250 1000 64 0 300335 2100
3542 1300 1000 64 0 612831 2100
3626 1300 1000 64 0 403343 2100
3710 1300 1000 64 0 247155 2100
3794 1300 1000 64 0 24563 2100
3878 1300 1000 64 0 37790 2100
R 330 350 1016 1440 12 4 420308952 0 45153113 0 0 0 0 0 0
1016 1050 1050 0 1 46981559 1016
1016 1100 1100 0 1 8337554 1016
1016 1150 1150 0 1 163582634 1016
1436 1150 900 1 1 20606306 1016
1440 1100 800 1 1 13280337 1016
1440 1100 800 2 1 37402089 1016
1440 1100 800 4 1 46481674 1016
1440 1150 900 1 1 58177618 1016
1916 1100 800 8 0 15529145 1200
1916 1100 900 8 0 5126324 1200
1916 1100 800 16 0 7114685 1200
1916 1100 900 16 0 20622218 1200
1916 1150 900 8 0 35495539 1200
2216 1150 800 16 0 5767303 1200
2216 1150 1000 16 0 1953932 1500
2276 1100 900 32 0 2213477 1500
2276 1150 900 16 0 930069 1500
2276 1150 1000 16 0 6330880 1500
2276 1150 1000 32 0 7548401 1500
2396 1150 1000 16 0 227598 1500
2396 1150 900 32 0 3409199 1500
2540 1200 1000 16 0 2152387 1500
2624 1200 1000 16 0 522698 1500
2624 1200 900 32 0 3804168 1500
2624 1200 1000 32 0 748660 1800
2708 1150 1000 32 0 3239847 1800
2708 1150 900 64 0 3335480 1800
2708 1150 1000 64 0 1383260 1800
2708 1200 1000 32 0 2064411 1800
2792 1150 900 64 0 624837 1800
2876 1200 900 64 0 517406 1800
2960 1200 900 64 0 1908330 1800
3044 1200 900 64 0 793349 1800
3128 1250 900 64 0 754084 1800
3212 1200 1000 64 0 1380557 2100
3296 1200 1000 64 0 839082 2100
3296 1250 1000 64 0 617351 2100
3380 1250 1000 64 0 177960 2100
3548 1300 1000 64 0 861322 2100
3632 1300 1000 64 0 294686 2100
3716 1300 1000 64 0 148444 2100
3884 1300 1000 64 0 51096 2100
R 350 370 965 1408 12 4 382843665 0 44992215 0 0 0 0 0 0
965 1050 1050 0 1 51396934 965
965 1100 1100 0 1 191999595 965
1385 1150 900 1 1 43197942 965
1408 1100 800 1 1 24299900 965
1408 1100 800 2 1 33064179 965
1408 1100 800 4 1 47735490 965
1408 1150 900 1 1 31867505 965
1865 1100 800 8 0 15419140 1200
1865 1100 900 8 0 48680177 1200
1865 1100 800 16 0 1027516 1200
1865 1100 900 16 0 27341936 1200
2225 1100 1000 16 0 2884876 1500
2225 1100 1000 32 0 2135136 1500
2225 1150 800 16 0 8586501 1200
2225 1150 1000 16 0 1823267 1500
2345 1150 900 16 0 2768795 1500
2345 1150 1000 16 0 3334907 1500
2345 1150 1000 32 0 7065795 1500
2573 1200 1000 16 0 1218855 1500
2573 1200 900 32 0 2875575 1500
2657 1150 1000 32 0 1775708 1800
2657 1150 1000 64 0 643395 1800
2657 1200 900 32 0 2290917 1500
2657 1200 1000 32 0 1225771 1800
2657 1250 1000 16 0 1302164 1500
2741 1150 1000 32 0 1155003 1800
2825 1150 1000 32 0 1920707 1800
2825 1200 1000 32 0 183042 1800
2825 1200 900 64 0 2580780 1800
2909 1200 1000 32 0 462073 1800
2909 1200 900 64 0 1343939 1800
2993 1200 900 64 0 2013229 1800
3161 1200 1000 64 0 314387 2100
3161 1250 1000 32 0 341094 1800
3161 1250 900 64 0 527771 1800
3245 1200 1000 64 0 1718088 2100
3329 1250 1000 64 0 1422562 2100
3497 1250 1000 64 0 320362 2100
3581 1300 1000 64 0 231646 2100
3665 1300 1000 64 0 385824 2100
3749 1300 1000 64 0 81658 2100
R 370 380 941 1393 12 4 355239644 0 45242222 0 0 0 0 0 0
370 850 850 0 1 30256439 370
941 1050 1050 0 1 51739665 941
941 1100 1100 0 1 174926160 941
1361 1150 900 1 1 47394795 941
1393 1100 800 1 1 26079530 941
1393 1100 800 2 1 30377749 941
1393 1100 800 4 1 54701175 941
1393 1150 900 1 1 30808080 941
1841 1100 800 8 0 15321344 1200
1841 1100 900 8 0 10291378 1200
1841 1100 1000 8 0 39534061 1200
1841 1100 800 16 0 7411684 1200
1841 1100 900 16 0 23403059 1200
2141 1150 800 16 0 1278152 1200
2201 1100 1000 16 0 3303541 1500
2201 1100 1000 32 0 3395342 1500
2201 1150 800 16 0 6579892 1200
2201 1150 1000 16 0 2170679 1500
2321 1150 1000 16 0 4400224 1500
2321 1150 1000 32 0 4976638 1500
2381 1150 900 32 0 1214951 1500
2525 1200 1000 16 0 1148506 1500
2609 1200 1000 16 0 3561651 1500
2609 1200 900 32 0 4913090 1500
2693 1150 1000 32 0 1341261 1800
2693 1150 900 64 0 3045680 1800
2693 1200 900 32 0 201633 1500
2693 1200 1000 32 0 2208168 1800
2777 1150 1000 32 0 441635 1800
2861 1200 1000 32 0 1700754 1800
2861 1200 900 64 0 1316375 1800
2945 1200 1000 32 0 875162 1800
2945 1200 900 64 0 1771191 1800
3029 1200 900 64 0 369324 1800
3113 1250 1000 32 0 27430 1800
3113 1250 900 64 0 1163963 1800
3197 1200 1000 64 0 1720976 2100
3281 1200 1000 64 0 1589288 2100
3365 1250 1000 64 0 66489 2100
3449 1250 1000 64 0 132609 2100
3533 1300 1000 64 0 583028 2100
3617 1300 1000 64 0 358667 2100
3701 1300 1000 64 0 193509 2100
3785 1300 1000 64 0 8178 2100
3869 1300 1000 64 0 15050 2100
R 380 390 919 1377 10 3 335481830 0 44346373 0 0 0 0 0 0
380 900 900 0 1 104800307 380
919 1000 1000 0 1 44514750 919
919 1050 1050 0 1 12920048 919
919 1100 1100 0 1 108701306 919
1339 1150 900 1 1 6565034 919
1377 1100 800 1 1 25886897 919
1377 1100 800 2 1 32089407 919
1377 1100 800 4 1 53856141 919
1377 1150 900 1 1 73548626 919
1819 1100 800 8 0 16195007 1200
1819 1100 900 8 0 10717797 1200
1819 1100 1000 8 0 41884480 1200
1819 1100 800 16 0 6671356 1200
1819 1100 900 16 0 21919688 1200
2119 1100 800 16 0 2741622 1200
2119 1100 1000 16 0 2033386 1500
2119 1150 800 16 0 6881929 1200
2179 1100 1000 16 0 5978090 1500
2179 1100 1000 32 0 4816921 1500
2239 1100 900 32 0 2643061 1500
2239 1100 1000 32 0 1182662 1500
2359 1150 1000 16 0 1904313 1500
2359 1150 1000 32 0 741484 1500
2509 1200 1000 16 0 1646547 1500
2599 1200 1000 16 0 3827827 1500
2599 1200 900 32 0 4495331 1500
2689 1150 1000 32 0 1345955 1800
2689 1200 900 32 0 1878738 1500
2689 1200 1000 32 0 1324392 1800
2779 1150 1000 32 0 934011 1800
2779 1200 900 64 0 730734 1800
2779 1200 1000 64 0 2411189 1800
2869 1200 1000 32 0 1785106 1800
2869 1200 900 64 0 1304875 1800
2959 1200 1000 32 0 346040 1800
2959 1200 900 64 0 1810212 1800
3139 1200 1000 64 0 329181 2100
3139 1250 900 64 0 1308721 1800
3229 1200 1000 64 0 2179608 2100
3319 1250 1000 64 0 854954 2100
3409 1250 1000 64 0 74822 2100
3499 1250 1000 64 0 448022 2100
3589 1300 1000 64 0 437714 2100
3679 1300 1000 64 0 231462 2100
3769 1300 1000 64 0 52676 2100
3859 1300 1000 64 0 19390 2100
R 390 400 897 1362 10 3 319589299 0 44310776 0 0 0 0 0 0
390 900 900 0 1 137397328 390
897 1000 1000 0 1 47910070 897
897 1050 1050 0 1 8911038 897
897 1100 1100 0 1 83534053 897
1317 1150 900 1 1 16012030 897
1362 1100 800 1 1 26685643 897
1362 1100 800 2 1 33859252 897
1362 1100 800 4 1 54436193 897
1362 1150 900 1 1 68636836 897
1797 1100 800 8 0 15697272 1200
1797 1100 900 8 0 9855242 1200
1797 1100 1000 8 0 42990915 1200
1797 1100 900 16 0 29730225 1200
2097 1100 800 16 0 7815873 1200
2157 1100 800 16 0 2695039 1200
2157 1100 1000 16 0 4038643 1500
2157 1100 1000 32 0 4919465 1500
2157 1150 900 16 0 3039519 1200
2337 1150 1000 16 0 2858618 1500
2337 1150 1000 32 0 3172331 1500
2397 1150 1000 32 0 505058 1500
2457 1200 1000 16 0 1476675 1500
2547 1200 1000 16 0 2282082 1500
2547 1200 900 32 0 1106660 1500
2547 1200 1000 32 0 1690763 1500
2637 1150 1000 32 0 1552321 1800
2637 1150 1000 64 0 57399 1800
2637 1200 1000 16 0 1151917 1500
2637 1200 900 32 0 2828848 1500
2637 1200 1000 32 0 1194909 1800
2637 1250 1000 16 0 1247370 1500
2727 1150 1000 32 0 915902 1800
2817 1150 1000 32 0 1252586 1800
2817 1200 1000 32 0 667054 1800
2817 1200 900 64 0 2506313 1800
2907 1200 1000 32 0 1244248 1800
2907 1200 900 64 0 1474017 1800
2997 1200 900 64 0 646737 1800
3087 1250 1000 32 0 108392 1800
3087 1250 900 64 0 1270414 1800
3177 1200 1000 64 0 1171852 2100
3177 1250 1000 32 0 560054 1800
3267 1200 1000 64 0 1019631 2100
3267 1250 1000 64 0 1617529 2100
3447 1250 1000 64 0 229490 2100
3537 1300 1000 64 0 263609 2100
3627 1300 1000 64 0 538160 2100
3717 1300 1000 64 0 119096 2100
3807 1300 1000 64 0 5277 2100
R 400 410 875 1347 10 3 304650579 0 43677156 0 0 0 0 0 0
400 900 900 0 1 166953825 400
875 1000 1000 0 1 47199679 875
875 1050 1050 0 1 8085743 875
875 1100 1100 0 1 62853352 875
1295 1150 900 1 1 7953926 875
1347 1100 800 1 1 26014209 875
1347 1100 800 2 1 36035792 875
1347 1100 800 4 1 56870404 875
1347 1150 900 1 1 79895555 875
1775 1100 800 8 0 16891923 1200
1775 1100 900 8 0 6977054 1200
1775 1100 1000 8 0 47245157 1200
1775 1100 900 16 0 27540327 1200
1775 1100 1000 16 0 1781267 1500
2135 1100 900 16 0 6940081 1500
2135 1100 1000 16 0 1710487 1500
2135 1100 900 32 0 3167781 1500
2135 1150 1000 16 0 11344230 1500
2315 1150 900 32 0 1459571 1500
2375 1150 900 32 0 416518 1500
2435 1150 900 32 0 1926580 1500
2525 1200 900 16 0 3702496 1500
2525 1200 900 32 0 2306350 1500
2615 1150 1000 32 0 1373791 1800
2615 1200 900 16 0 3957032 1500
2615 1200 900 32 0 2681514 1500
2615 1200 1000 32 0 1241146 1800
2705 1150 900 32 0 642582 1800
2705 1150 1000 32 0 852517 1800
2795 1150 900 32 0 905188 1800
2795 1150 1000 64 0 1128315 2100
2795 1200 900 32 0 370503 1800
2795 1200 1000 64 0 2436849 2100
2885 1200 900 32 0 1691062 1800
2885 1200 1000 64 0 1078348 2100
2975 1200 900 32 0 329762 1800
2975 1200 1000 64 0 819692 2100
3155 1200 1000 64 0 713426 2100
3155 1250 900 32 0 814707 1800
3245 1200 1000 64 0 2577379 2100
3245 1250 1000 64 0 495087 2100
3335 1250 1000 64 0 172886 2100
3425 1250 1000 64 0 150595 2100
3515 1300 1000 64 0 84192 2100
3605 1300 1000 64 0 468146 2100
3695 1300 1000 64 0 208359 2100
3785 1300 1000 64 0 6904 2100
R 410 420 854 1332 10 3 289758524 0 43489960 0 0 0 0 0 0
410 900 900 0 1 194155043 410
854 1000 1000 0 1 49380443 854
854 1050 1050 0 1 9497463 854
854 1100 1100 0 1 41853666 854
1274 1150 900 1 1 52591261 854
1332 1100 800 1 1 28699079 854
1332 1100 800 2 1 34793960 854
1332 1100 700 4 1 8932255 854
1332 1100 800 4 1 48097418 854
1332 1150 900 1 1 36198058 854
1754 1100 800 8 0 16962736 1200
1754 1100 900 8 0 7618944 1200
1754 1100 1000 8 0 46809964 1200
1754 1100 900 16 0 29415254 1200
2114 1100 900 16 0 6735896 1500
2114 1100 1000 16 0 2245174 1500
2114 1100 900 32 0 5202351 1500
2114 1150 1000 16 0 11877060 1500
2294 1150 900 16 0 1375786 1500
2294 1150 900 32 0 3643674 1500
2414 1150 900 32 0 1194863 1500
2504 1200 900 16 0 1721160 1500
2504 1200 900 32 0 2178483 1500
2594 1150 1000 32 0 1102607 1800
2594 1200 900 16 0 3059546 1500
2594 1200 900 32 0 2273434 1500
2594 1200 1000 32 0 1380622 1800
2684 1150 1000 32 0 1310431 1800
2684 1200 1000 32 0 719671 1800
2774 1150 900 32 0 1035984 1800
2774 1150 1000 32 0 281066 1800
2774 1150 1000 64 0 3121528 2100
2864 1200 900 32 0 1827755 1800
2864 1200 1000 64 0 888124 2100
2954 1200 1000 64 0 1273977 2100
3134 1250 900 32 0 1261331 1800
3134 1250 1000 64 0 2278 2100
3224 1200 1000 64 0 2899785 2100
3224 1250 1000 64 0 591232 2100
3314 1250 1000 64 0 348597 2100
3404 1250 1000 64 0 154392 2100
3494 1300 1000 64 0 130674 2100
3584 1300 1000 64 0 385006 2100
3674 1300 1000 64 0 292640 2100
3854 1300 1000 64 0 30868 2100
R 420 430 833 1318 10 3 275846367 0 42539487 0 0 0 0 0 0
420 900 900 0 1 216641953 420
833 1000 1000 0 1 49619531 833
833 1050 1050 0 1 38312786 833
1253 1150 900 1 1 84846227 833
1318 1100 800 1 1 30042814 833
1318 1100 700 2 1 2583578 833
1318 1100 800 2 1 35623318 833
1318 1100 700 4 1 22740585 833
1318 1100 800 4 1 28243703 833
1673 1100 700 4 0 12956078 833
1733 1100 800 8 0 16576935 1200
1733 1100 900 8 0 7129163 1200
1733 1100 1000 8 0 44993478 1200
1733 1100 900 16 0 26739758 1200
2093 1100 900 16 0 7008797 1500
2093 1100 1000 16 0 3033205 1500
2093 1100 900 32 0 5552891 1500
2093 1150 900 16 0 9604516 1200
2093 1150 1000 16 0 2507416 1500
2153 1100 900 16 0 960292 1500
2153 1100 900 32 0 3115014 1500
2333 1150 900 32 0 2274327 1500
2453 1200 900 16 0 872258 1500
2453 1200 900 32 0 1031776 1500
2543 1200 900 16 0 3750943 1500
2543 1200 900 32 0 2422317 1500
2633 1150 1000 32 0 545272 1800
2633 1200 900 32 0 2108855 1500
2633 1200 1000 32 0 1932057 1800
2723 1150 900 32 0 776860 1800
2723 1150 1000 32 0 651257 1800
2723 1150 1000 64 0 2665749 2100
2723 1200 1000 32 0 998399 1800
2813 1150 900 32 0 965909 1800
2813 1150 1000 64 0 2029308 2100
2813 1200 1000 64 0 758712 2100
2903 1200 900 32 0 2097660 1800
2903 1200 1000 64 0 436832 2100
3173 1200 1000 64 0 1674864 2100
3173 1250 900 32 0 87813 1800
3173 1250 1000 64 0 443546 2100
3263 1200 1000 64 0 2019798 2100
3443 1250 1000 64 0 195816 2100
3533 1300 1000 64 0 133467 2100
3623 1300 1000 64 0 503605 2100
3713 1300 1000 64 0 110188 2100
3803 1300 1000 64 0 70455 2100
3893 1300 1000 64 0 24093 2100
R 430 440 813 1305 10 3 261357208 0 42405600 0 0 0 0 0 0
430 850 850 0 1 31291060 430
430 900 900 0 1 208741292 430
813 1000 1000 0 1 76327624 813
1233 1100 800 1 1 1758917 813
1233 1150 900 1 1 83929852 813
1293 1100 800 1 1 27788957 813
1305 1100 800 1 1 1941609 813
1305 1100 700 2 1 6148054 813
1305 1100 800 2 1 34149692 813
1305 1100 700 4 1 9942423 813
1305 1100 800 4 1 27746428 813
1653 1100 700 4 0 34935571 813
1713 1100 800 8 0 13091539 1200
1713 1100 900 8 0 7964890 1200
1713 1100 1000 8 0 36319245 1200
1713 1100 900 16 0 18430100 1200
2013 1150 800 8 0 569578 1200
2013 1150 900 16 0 7972424 1200
2073 1100 900 16 0 2250093 1500
2073 1100 1000 16 0 4337607 1500
2073 1100 900 32 0 1677687 1500
2073 1150 800 8 0 7167095 1200
2073 1150 900 16 0 4633667 1200
2073 1150 1000 16 0 2637010 1500
2133 1100 900 16 0 4874179 1500
2133 1100 900 32 0 5353670 1500
2313 1150 900 16 0 1489804 1500
2313 1150 900 32 0 3304930 1500
2433 1150 900 32 0 1349743 1500
2523 1200 900 16 0 3777259 1500
2523 1200 900 32 0 1502212 1500
2613 1150 1000 32 0 1542383 1800
2613 1200 900 16 0 326460 1500
2613 1200 900 32 0 2617295 1500
2613 1200 1000 32 0 1514320 1800
2703 1150 900 32 0 785628 1800
2703 1150 1000 32 0 884010 1800
2703 1150 1000 64 0 143642 2100
2793 1150 900 32 0 929858 1800
2793 1150 1000 64 0 1202555 2100
2793 1200 1000 64 0 2437236 2100
2883 1200 900 32 0 1880067 1800
2883 1200 1000 64 0 901864 2100
2973 1200 900 32 0 14006 1800
2973 1200 1000 64 0 863006 2100
3153 1200 1000 64 0 1315808 2100
3153 1250 900 32 0 791633 1800
3243 1200 1000 64 0 2160915 2100
3333 1250 1000 64 0 122539 2100
3423 1250 1000 64 0 109938 2100
3513 1300 1000 64 0 342961 2100
3603 1300 1000 64 0 549840 2100
3693 1300 1000 64 0 131612 2100
3783 1300 1000 64 0 53674 2100
3873 1300 1000 64 0 11762 2100
R 440 450 793 1291 10 3 241322395 0 40728879 0 0 0 0 0 0
440 850 850 0 1 21217203 440
440 900 900 0 1 207999330 440
793 800 600 4 1 52740877 793
793 800 700 8 1 17854519 793
793 850 700 4 1 37791191 793
793 900 700 1 1 33990989 793
793 900 700 2 1 32948324 793
793 950 950 0 1 5353957 793
793 950 800 1 1 92256117 793
793 1000 1000 0 1 67557427 793
1693 1100 1000 8 0 23205127 1200
1993 1200 1000 8 0 18997100 1200
2053 1150 900 8 0 1683843 1200
2053 1200 900 8 0 2497221 1200
2053 1200 1000 8 0 16546698 1200
2113 1150 800 8 0 5989172 1200
2113 1150 900 16 0 16448836 1200
2113 1200 900 8 0 3303923 1200
2173 1100 900 16 0 1241932 1500
2173 1100 1000 16 0 1901756 1500
2173 1100 900 32 0 5639799 1500
2173 1150 900 16 0 2387614 1200
2173 1150 1000 16 0 5011080 1500
2173 1200 900 8 0 8273472 1200
2233 1100 900 16 0 1981730 1500
2233 1100 900 32 0 4502608 1500
2293 1100 900 32 0 561001 1500
2293 1150 900 16 0 4091882 1500
2413 1150 900 32 0 1669735 1500
2503 1150 900 32 0 1590544 1500
2503 1150 1000 32 0 1146716 1800
2503 1200 900 16 0 1307829 1500
2503 1200 900 32 0 446649 1500
2593 1100 900 32 0 2003880 1800
2593 1100 1000 32 0 631877 1800
2593 1150 1000 32 0 1699908 1800
2593 1200 1000 32 0 373553 1800
2863 1200 900 32 0 1018938 1800
2863 1200 1000 64 0 2302490 2100
2953 1200 1000 64 0 285807 2100
3043 1250 1000 64 0 619870 2100
3133 1250 900 32 0 2058227 1800
3133 1250 1000 64 0 106549 2100
3223 1200 1000 64 0 1138621 2100
3223 1250 900 32 0 1115232 1800
3223 1250 1000 64 0 661327 2100
3313 1250 1000 64 0 1688956 2100
3403 1250 1000 64 0 190644 2100
3583 1300 1000 64 0 601360 2100
3673 1300 1000 64 0 102522 2100
3763 1300 1000 64 0 12792 2100
R 450 460 774 1278 10 3 234301702 0 40756193 0 0 0 0 0 0
450 850 850 0 1 19169093 450
450 900 900 0 1 210575071 450
774 800 600 4 1 53278933 774
774 800 700 8 1 20247808 774
774 850 700 4 1 33965322 774
774 900 700 1 1 31603350 774
774 900 700 2 1 40915812 774
774 950 950 0 1 42839087 774
774 950 800 1 1 91954299 774
774 1000 1000 0 1 30245841 774
1674 1100 1000 8 0 18222374 1200
1974 1200 1000 8 0 17015501 1200
2034 1200 1000 8 0 19818445 1200
2094 1150 800 8 0 1276532 1200
2094 1150 900 16 0 12383031 1200
2094 1200 900 8 0 4744198 1200
2094 1200 1000 8 0 6705459 1200
2154 1100 900 16 0 1683550 1500
2154 1100 1000 16 0 2386836 1500
2154 1100 900 32 0 3229674 1500
2154 1150 800 8 0 12911156 1200
2154 1150 900 16 0 2364803 1200
2154 1150 1000 16 0 5915088 1500
2154 1200 900 8 0 3852692 1200
2214 1100 900 16 0 1844236 1500
2214 1100 900 32 0 4646696 1500
2274 1100 900 16 0 3211413 1500
2274 1100 900 32 0 2855499 1500
2274 1150 900 16 0 1104263 1500
2394 1150 900 16 0 650258 1500
2454 1150 900 16 0 1487801 1500
2454 1150 900 32 0 1763544 1500
2544 1100 900 32 0 891672 1800
2544 1100 1000 32 0 1188730 1800
2544 1150 900 32 0 1313271 1500
2544 1150 1000 32 0 1133122 1800
2544 1200 900 32 0 912018 1500
2634 1150 900 32 0 523436 1800
2814 1200 900 32 0 2165239 1800
2814 1200 1000 32 0 447662 1800
2814 1200 1000 64 0 334040 2100
2904 1200 1000 64 0 809372 2100
2994 1200 1000 64 0 935609 2100
3084 1250 900 32 0 138926 1800
3084 1250 1000 64 0 888768 2100
3174 1250 900 32 0 2687660 1800
3264 1200 1000 64 0 661364 2100
3264 1250 900 32 0 244402 1800
3264 1250 1000 64 0 1997340 2100
3354 1250 1000 64 0 862281 2100
3444 1250 1000 64 0 38710 2100
3534 1300 1000 64 0 227721 2100
3624 1300 1000 64 0 403278 2100
3714 1300 1000 64 0 69019 2100
3804 1300 1000 64 0 829 2100
R 460 470 756 1264 10 3 223832232 0 40659476 0 0 0 0 0 0
460 850 850 0 1 17795511 460
460 850 700 1 1 13076774 460
460 900 900 0 1 217578890 460
756 800 600 4 1 63795318 756
756 800 700 8 1 1295128 756
756 850 700 4 1 33707861 756
756 900 700 1 1 33555290 756
756 900 700 2 1 40428864 756
756 950 950 0 1 49923968 756
756 950 800 1 1 86498260 756
756 1000 1000 0 1 18282502 756
1656 1100 1000 8 0 18480748 1200
1956 1200 1000 8 0 15789838 1200
2016 1200 1000 8 0 20066888 1200
2076 1150 900 16 0 169932 1200
2076 1200 900 8 0 5381449 1200
2076 1200 1000 8 0 16775230 1200
2136 1150 800 8 0 12248999 1200
2136 1150 900 16 0 15802539 1200
2136 1150 1000 16 0 2432029 1500
2136 1200 900 8 0 5521104 1200
2196 1100 900 16 0 1972247 1500
2196 1100 1000 16 0 1582187 1500
2196 1100 900 32 0 8033309 1500
2196 1150 1000 16 0 4636412 1500
2256 1100 900 16 0 3813063 1500
2256 1100 900 32 0 2218725 1500
2316 1150 900 16 0 1019263 1500
2376 1150 900 16 0 950135 1500
2436 1150 900 16 0 571483 1500
2436 1150 900 32 0 3270276 1500
2526 1100 1000 32 0 2224237 1800
2526 1150 1000 32 0 2112103 1800
2796 1150 900 32 0 1035729 1800
2796 1200 1000 32 0 1910446 1800
2886 1200 900 32 0 535361 1800
2886 1200 1000 64 0 50941 2100
2976 1200 1000 64 0 41486 2100
3066 1250 1000 64 0 1176344 2100
3156 1250 900 32 0 1976677 1800
3156 1250 1000 32 0 203536 1800
3156 1250 1000 64 0 881040 2100
3246 1200 1000 64 0 865323 2100
3246 1250 900 32 0 1202324 1800
3246 1250 1000 64 0 1242699 2100
3336 1250 1000 64 0 1508936 2100
3426 1250 1000 64 0 81253 2100
3606 1300 1000 64 0 484778 2100
3696 1300 1000 64 0 100885 2100
R 470 476 746 1257 7 3 216755260 0 41238984 0 0 0 0 0 0
470 850 850 0 1 16813748 470
470 850 700 1 1 33554897 470
470 900 900 0 1 212710016 470
746 800 600 4 1 57011614 746
746 800 700 8 1 18692539 746
746 850 700 4 1 35820173 746
746 900 700 1 1 32379174 746
746 900 700 2 1 41460338 746
746 950 950 0 1 44816002 746
746 950 800 1 1 75142302 746
746 1000 1000 0 1 17143993 746
1691 1100 900 8 0 91763 1200
1691 1100 1000 8 0 28831942 1200
2006 1200 1000 8 0 19376608 1200
2069 1200 900 8 0 2500120 1200
2069 1200 1000 8 0 21356837 1200
2132 1150 800 8 0 11860283 1200
2132 1150 900 16 0 15772815 1200
2132 1150 1000 16 0 2345023 1500
2132 1200 900 8 0 6623355 1200
2195 1100 900 16 0 2022367 1500
2195 1100 1000 16 0 1253024 1500
2195 1100 900 32 0 6945369 1500
2195 1150 1000 16 0 4471025 1500
2195 1200 900 8 0 703986 1200
2258 1100 900 16 0 3244057 1500
2258 1100 900 32 0 3046771 1500
2321 1150 900 16 0 615737 1500
2384 1150 900 16 0 2905295 1500
2447 1150 900 16 0 102071 1500
2447 1150 900 32 0 2491125 1500
2447 1150 1000 32 0 1387391 1800
2538 1100 1000 32 0 1079169 1800
2538 1150 1000 32 0 2113678 1800
2629 1150 1000 32 0 284667 1800
2811 1150 900 32 0 1319239 1800
2811 1150 1000 64 0 1128380 2100
2811 1200 900 32 0 441047 1800
2811 1200 1000 32 0 1722686 1800
2902 1200 1000 64 0 401219 2100
2993 1200 1000 64 0 737824 2100
3084 1250 900 32 0 454097 1800
3084 1250 1000 64 0 499172 2100
3175 1250 900 32 0 2435611 1800
3175 1250 1000 64 0 464374 2100
3266 1200 1000 64 0 1352446 2100
3266 1250 1000 64 0 1659898 2100
3357 1250 1000 64 0 782526 2100
3448 1250 1000 64 0 7331 2100
3630 1300 1000 64 0 380271 2100
3721 1300 1000 64 0 50383 2100
R 476 482 735 1249 7 3 211705434 0 40713141 0 0 0 0 0 0
476 850 700 1 1 48149041 476
476 900 900 0 1 225178904 476
735 800 600 4 1 68219347 735
735 850 700 4 1 36010143 735
735 900 700 1 1 33438582 735
735 900 700 2 1 42588180 735
735 950 950 0 1 39564551 735
735 950 800 1 1 71671384 735
735 1000 1000 0 1 19761382 735
1680 1100 1000 8 0 23384546 1200
1995 1200 1000 8 0 19006575 1200
2058 1200 1000 8 0 28773868 1200
2121 1150 800 8 0 6136204 1200
2121 1150 900 16 0 17560189 1200
2121 1200 900 8 0 6332508 1200
2121 1200 1000 8 0 6139341 1200
2184 1100 900 16 0 1519465 1500
2184 1100 1000 16 0 1278189 1500
2184 1100 900 32 0 4221295 1500
2184 1150 1000 16 0 6129019 1500
2184 1200 900 8 0 7223890 1200
2247 1100 900 16 0 2121871 1500
2247 1100 900 32 0 4877812 1500
2310 1150 900 16 0 1579573 1500
2373 1150 900 16 0 3329171 1500
2436 1150 900 16 0 1116646 1500
2436 1150 900 32 0 2506861 1500
2436 1150 1000 32 0 1567435 1800
2527 1100 1000 32 0 1157034 1800
2527 1150 1000 32 0 1894098 1800
2618 1150 1000 32 0 405418 1800
2800 1150 900 32 0 802151 1800
2800 1200 900 32 0 855102 1800
2800 1200 1000 32 0 1614587 1800
2982 1200 1000 64 0 411442 2100
3073 1250 1000 32 0 582233 1800
3073 1250 1000 64 0 629482 2100
3164 1250 900 32 0 1434535 1800
3164 1250 1000 32 0 708042 1800
3164 1250 1000 64 0 1203898 2100
3255 1200 1000 64 0 1386591 2100
3255 1250 900 32 0 1035574 1800
3255 1250 1000 64 0 1032162 2100
3346 1250 1000 64 0 1293196 2100
3437 1250 1000 64 0 37993 2100
3619 1300 1000 64 0 437833 2100
3710 1300 1000 64 0 74109 2100
R 482 488 725 1241 7 3 206533288 0 41279835 0 0 0 0 0 0
482 850 700 1 1 57201113 482
482 900 900 0 1 223366272 482
725 800 600 4 1 68891925 725
725 850 700 4 1 36165267 725
725 900 700 1 1 33880007 725
725 900 700 2 1 43406537 725
725 950 950 0 1 40677448 725
725 950 800 1 1 62637986 725
725 1000 1000 0 1 21725350 725
1670 1100 1000 8 0 21330138 1200
1985 1200 1000 8 0 21146996 1200
2048 1200 1000 8 0 24514129 1200
2111 1150 800 8 0 2789522 1200
2111 1150 900 16 0 16669158 1200
2111 1200 900 8 0 4553250 1200
2111 1200 1000 8 0 11608608 1200
2174 1100 900 16 0 1441305 1500
2174 1100 1000 16 0 1455831 1500
2174 1100 900 32 0 3574845 1500
2174 1150 800 8 0 5820501 1200
2174 1150 1000 16 0 6383983 1500
2174 1200 900 8 0 6882449 1200
2237 1100 900 16 0 2449164 1500
2237 1100 900 32 0 5720090 1500
2300 1150 900 16 0 1843636 1500
2363 1150 900 16 0 3069306 1500
2426 1100 1000 32 0 1010602 1800
2426 1150 900 16 0 718235 1500
2426 1150 900 32 0 2515778 1500
2426 1150 1000 32 0 1321324 1800
2517 1100 1000 32 0 978191 1800
2517 1150 1000 32 0 1600452 1800
2790 1150 900 32 0 272424 1800
2790 1200 1000 32 0 2754329 1800
2972 1200 1000 32 0 299163 1800
3063 1250 1000 32 0 1030937 1800
3154 1250 900 32 0 1103206 1800
3154 1250 1000 32 0 638636 1800
3154 1250 1000 64 0 1898793 2100
3245 1200 1000 64 0 663437 2100
3245 1250 900 32 0 1366905 1800
3245 1250 1000 64 0 1388384 2100
3336 1250 1000 64 0 1621870 2100
3427 1250 1000 64 0 68601 2100
3609 1300 1000 64 0 441709 2100
3700 1300 1000 64 0 89111 2100
R 488 494 715 1233 7 3 201610903 0 40830721 0 0 0 0 0 0
488 850 700 1 1 68915843 488
488 900 900 0 1 154139378 488
488 950 950 0 1 65105100 488
715 800 600 4 1 70176585 715
715 850 700 4 1 38079562 715
715 900 700 1 1 38762431 715
715 900 700 2 1 43440764 715
715 950 950 0 1 42723138 715
715 950 800 1 1 47248219 715
715 1000 1000 0 1 23836584 715
1660 1100 1000 8 0 20063590 1200
1975 1200 1000 8 0 21053730 1200
2038 1200 1000 8 0 21671445 1200
2101 1150 900 16 0 14668823 1200
2101 1200 900 8 0 4790815 1200
2101 1200 1000 8 0 15893476 1200
2164 1100 900 16 0 1313196 1500
2164 1100 1000 16 0 1840932 1500
2164 1150 800 8 0 10576241 1200
2164 1150 900 16 0 2338239 1200
2164 1150 1000 16 0 5365243 1500
2164 1200 900 8 0 5791847 1200
2227 1100 900 16 0 2584653 1500
2227 1100 900 32 0 7925956 1500
2227 1150 1000 16 0 24767 1500
2290 1100 900 16 0 812921 1500
2290 1100 900 32 0 1627332 1500
2290 1150 900 16 0 565706 1500
2353 1150 900 16 0 2637250 1500
2416 1100 1000 32 0 1068135 1800
2416 1150 900 16 0 2053124 1500
2416 1150 900 32 0 1473194 1500
2416 1150 1000 32 0 1341017 1800
2507 1100 1000 32 0 1584713 1800
2507 1150 1000 32 0 830028 1800
2598 1150 1000 32 0 676195 1800
2780 1200 1000 32 0 2503202 1800
2962 1200 1000 32 0 355189 1800
3053 1250 1000 32 0 998244 1800
3144 1250 900 32 0 779979 1800
3144 1250 1000 32 0 803809 1800
3144 1250 1000 64 0 1853844 2100
3235 1200 1000 64 0 1100991 2100
3235 1250 900 32 0 1683917 1800
3235 1250 1000 64 0 697549 2100
3326 1250 1000 64 0 1959136 2100
3417 1250 1000 64 0 110432 2100
3599 1300 1000 64 0 468244 2100
3690 1300 1000 64 0 43696 2100
R 494 500 705 1226 7 3 196095429 0 40890411 0 0 0 0 0 0
494 850 700 1 1 90746201 494
494 900 900 0 1 145753806 494
494 950 950 0 1 66683281 494
705 800 600 4 1 71218439 705
705 850 600 2 1 5230975 705
705 850 700 4 1 38540187 705
705 900 700 1 1 35001577 705
705 900 700 2 1 40247429 705
705 950 950 0 1 68156691 705
705 950 800 1 1 35557604 705
1650 1100 1000 8 0 15305910 1200
1965 1200 1000 8 0 20297582 1200
2028 1200 1000 8 0 25607006 1200
2091 1150 900 16 0 7176839 1200
2091 1200 900 8 0 4441340 1200
2091 1200 1000 8 0 18307600 1200
2154 1100 1000 16 0 1012556 1500
2154 1150 800 8 0 12298380 1200
2154 1150 900 16 0 8421279 1200
2154 1150 1000 16 0 5542341 1500
2154 1200 900 8 0 5288513 1200
2217 1100 900 16 0 246569 1500
2217 1100 1000 16 0 1328142 1500
2217 1100 900 32 0 6742295 1500
2217 1150 1000 16 0 1591267 1500
2280 1100 900 16 0 1319149 1500
2280 1100 900 32 0 1978060 1500
2280 1150 900 16 0 1082778 1500
2280 1150 900 32 0 536003 1500
2343 1150 900 16 0 2692531 1500
2406 1100 1000 32 0 2479725 1800
2406 1150 900 16 0 2905618 1500
2406 1150 900 32 0 2168562 1500
2497 1100 1000 32 0 1600949 1800
2588 1150 1000 32 0 848050 1800
2770 1200 1000 32 0 2397091 1800
2861 1200 1000 32 0 191586 1800
2952 1250 1000 32 0 349483 1800
3043 1250 1000 32 0 855461 1800
3134 1250 900 32 0 256009 1800
3134 1250 1000 32 0 949051 1800
3134 1250 1000 64 0 1836208 2100
3225 1200 1000 64 0 580995 2100
3225 1250 900 32 0 2000929 1800
3225 1250 1000 64 0 624276 2100
3225 1300 900 32 0 277693 1800
3316 1250 1000 64 0 2406840 2100
3407 1250 1000 64 0 165845 2100
3589 1300 1000 64 0 457992 2100
3680 1300 1000 64 0 109495 2100
R 500 506 695 1218 7 3 191655194 0 40805708 0 0 0 0 0 0
500 850 700 1 1 95990618 500
500 900 900 0 1 143620017 500
500 950 950 0 1 68132506 500
695 800 600 4 1 70959831 695
695 800 600 8 1 10573747 695
695 850 600 2 1 27808085 695
695 850 700 2 1 26415725 695
695 850 700 4 1 25543680 695
695 900 700 1 1 41990729 695
695 950 950 0 1 71334328 695
695 950 800 1 1 21708646 695
1640 1100 1000 8 0 11542874 1200
1892 1150 1000 8 0 1131772 1200
1955 1200 1000 8 0 20129592 1200
2018 1200 1000 8 0 22924138 1200
2081 1150 900 8 0 5336715 1200
2081 1150 900 16 0 1304878 1200
2081 1200 900 8 0 7382597 1200
2081 1200 1000 8 0 16429050 1200
2144 1150 800 8 0 13831882 1200
2144 1150 900 16 0 12761380 1200
2144 1150 1000 16 0 5562349 1500
2207 1100 900 16 0 1531237 1500
2207 1100 1000 16 0 1281181 1500
2207 1100 900 32 0 8149509 1500
2207 1150 1000 16 0 3504856 1500
2270 1100 900 16 0 3006602 1500
2270 1100 900 32 0 2240508 1500
2333 1150 900 16 0 2329784 1500
2396 1100 900 32 0 701270 1500
2396 1100 1000 32 0 1491595 1800
2396 1150 900 16 0 1053744 1500
2396 1150 900 32 0 1742557 1500
2459 1100 1000 32 0 3517906 1800
2459 1150 900 32 0 427812 1500
2823 1200 1000 32 0 1691939 1800
2914 1200 1000 32 0 430912 1800
3005 1250 1000 32 0 593723 1800
3096 1250 1000 32 0 1272623 1800
3096 1250 1000 64 0 480625 2100
3187 1250 900 32 0 1386042 1800
3187 1250 1000 64 0 1889475 2100
3187 1300 1000 32 0 469752 1800
3278 1250 1000 64 0 2283816 2100
3278 1300 900 32 0 904141 1800
3369 1250 1000 64 0 662759 2100
3460 1300 1000 64 0 24716 2100
3551 1300 1000 64 0 477540 2100
3642 1300 1000 64 0 364444 2100
3733 1300 1000 64 0 12919 2100
R 506 512 685 1211 7 3 185927891 0 40527905 0 0 0 0 0 0
506 850 700 1 1 120304752 506
506 900 900 0 1 134196556 506
506 950 950 0 1 69649162 506
685 750 600 8 1 20216120 685
685 800 600 4 1 90260383 685
685 850 600 2 1 32445460 685
685 850 700 2 1 28162626 685
685 900 700 1 1 52104700 685
685 950 950 0 1 65792162 685
1693 1100 1000 8 0 15448955 1200
1945 1150 900 8 0 6067245 1200
2008 1200 1000 8 0 26367113 1200
2071 1200 900 8 0 6015763 1200
2071 1200 1000 8 0 23541104 1200
2134 1150 800 8 0 10858903 1200
2134 1150 900 8 0 117609 1200
2134 1150 900 16 0 16875211 1200
2134 1200 900 8 0 4459134 1200
2197 1100 900 16 0 1400074 1500
2197 1100 1000 16 0 1811556 1500
2197 1100 900 32 0 1387815 1500
2197 1150 1000 16 0 5462974 1500
2197 1200 900 8 0 3588642 1200
2260 1100 900 16 0 938917 1500
2260 1100 900 32 0 6690226 1500
2323 1150 900 16 0 3071251 1500
2386 1100 1000 32 0 151763 1800
2386 1150 900 16 0 3944122 1500
2386 1150 900 32 0 1647441 1500
2449 1100 1000 32 0 2800335 1800
2449 1150 900 32 0 1440491 1500
2449 1150 1000 32 0 1116978 1800
2540 1100 1000 32 0 152665 1800
2631 1150 1000 32 0 111833 1800
2813 1200 1000 32 0 2601859 1800
2904 1200 1000 32 0 682237 1800
2995 1250 1000 32 0 645667 1800
3086 1250 1000 32 0 908365 1800
3086 1250 1000 64 0 359636 2100
3177 1250 900 32 0 1770760 1800
3177 1250 1000 64 0 1670616 2100
3268 1200 1000 64 0 1524263 2100
3268 1250 900 32 0 909686 1800
3268 1250 1000 64 0 1226783 2100
3359 1250 1000 64 0 1031233 2100
3632 1300 1000 64 0 377969 2100
3723 1300 1000 64 0 35114 2100
R 512 518 675 1204 7 3 182209678 0 40219246 0 0 0 0 0 0
512 850 700 1 1 120477894 512
512 900 900 0 1 133499776 512
512 950 950 0 1 71436231 512
675 750 600 8 1 26889560 675
675 800 600 4 1 89552319 675
675 850 600 2 1 31767960 675
675 850 700 2 1 28814145 675
675 900 700 1 1 49333538 675
675 950 950 0 1 66088151 675
1683 1100 1000 8 0 17027528 1200
1998 1200 1000 8 0 25572138 1200
2061 1200 1000 8 0 29171317 1200
2124 1150 800 8 0 5352049 1200
2124 1150 900 8 0 3718263 1200
2124 1150 900 16 0 14717266 1200
2124 1200 900 8 0 8502998 1200
2187 1100 900 16 0 1635350 1500
2187 1100 1000 16 0 2511780 1500
2187 1100 900 32 0 2796152 1500
2187 1150 800 8 0 6643530 1200
2187 1150 900 16 0 2424604 1200
2187 1150 1000 16 0 3806388 1500
2250 1100 900 16 0 1078572 1500
2250 1100 900 32 0 4796690 1500
2313 1100 900 32 0 1227273 1500
2313 1150 900 16 0 1569769 1500
2313 1150 900 32 0 388704 1500
2376 1150 900 16 0 4744220 1500
2376 1150 900 32 0 236541 1500
2439 1100 1000 32 0 2866130 1800
2439 1150 900 16 0 581984 1500
2439 1150 900 32 0 1668539 1500
2439 1150 1000 32 0 1353889 1800
2530 1100 1000 32 0 109350 1800
2621 1150 1000 32 0 202154 1800
2803 1200 1000 32 0 2267235 1800
2894 1200 1000 32 0 950953 1800
2985 1200 1000 64 0 111531 2100
2985 1250 1000 32 0 649811 1800
3076 1250 1000 32 0 826792 1800
3076 1250 1000 64 0 248029 2100
3167 1250 900 32 0 1134297 1800
3167 1250 1000 32 0 581983 1800
3167 1250 1000 64 0 1680328 2100
3258 1200 1000 64 0 1603579 2100
3258 1250 900 32 0 1104338 1800
3258 1250 1000 64 0 855851 2100
3349 1250 1000 64 0 1302983 2100
3440 1250 1000 64 0 23088 2100
3622 1300 1000 64 0 397367 2100
3713 1300 1000 64 0 70187 2100
R 518 524 666 1197 7 3 176891287 0 40249663 0 0 0 0 0 0
518 850 700 1 1 140654411 518
518 900 900 0 1 125015270 518
518 950 950 0 1 73474974 518
666 800 600 4 1 101069297 666
666 850 600 2 1 32096659 666
666 850 700 2 1 27816285 666
666 900 700 1 1 53365995 666
666 950 950 0 1 57043143 666
1674 1100 1000 8 0 37906513 1200
1989 1200 1000 8 0 10773857 1200
2052 1200 1000 8 0 26810336 1200
2115 1150 900 16 0 14054759 1200
2115 1200 900 8 0 7504185 1200
2115 1200 1000 8 0 9889336 1200
2178 1150 800 8 0 11117644 1200
2178 1150 900 16 0 2874818 1200
2178 1150 1000 16 0 3609913 1500
2178 1200 900 8 0 5080518 1200
2241 1100 900 16 0 1995146 1500
2241 1150 1000 16 0 4139727 1500
2304 1150 900 16 0 302183 1500
2304 1150 900 32 0 5425726 1500
2367 1150 900 16 0 4273497 1500
2367 1150 900 32 0 2762457 1500
2430 1100 1000 32 0 3913739 1800
2430 1150 900 16 0 2489331 1500
2430 1150 900 32 0 1941866 1500
2430 1150 1000 32 0 974375 1800
2612 1150 1000 32 0 276716 1800
2794 1200 1000 32 0 949218 1800
2885 1200 1000 32 0 62071 1800
2976 1250 1000 32 0 861398 1800
3067 1250 1000 32 0 1405161 1800
3158 1250 900 32 0 923826 1800
3158 1250 1000 32 0 449368 1800
3158 1250 1000 64 0 1930928 2100
3158 1300 1000 32 0 785936 1800
3249 1200 1000 64 0 794557 2100
3249 1250 900 32 0 1432092 1800
3249 1250 1000 64 0 1018421 2100
3340 1250 1000 64 0 1707412 2100
3431 1250 1000 64 0 92625 2100
3522 1300 1000 64 0 14737 2100
3613 1300 1000 64 0 495005 2100
3704 1300 1000 64 0 83641 2100
R 524 530 656 1190 7 3 173260715 0 40186129 0 0 0 0 0 0
524 850 700 1 1 146892851 524
524 900 900 0 1 122645917 524
524 950 950 0 1 75280896 524
656 750 600 8 1 11343925 656
656 800 600 2 1 32661822 656
656 800 600 4 1 99720215 656
656 850 700 2 1 28356946 656
656 900 700 1 1 42406899 656
656 950 950 0 1 55116685 656
656 1000 1000 0 1 2860846 656
1664 1100 1000 8 0 28123696 1200
1979 1200 1000 8 0 15605465 1200
2042 1200 1000 8 0 27103834 1200
2105 1150 900 8 0 6970673 1200
2105 1150 900 16 0 8122760 1200
2105 1200 900 8 0 4757349 1200
2105 1200 1000 8 0 10097850 1200
2168 1100 1000 16 0 1935330 1500
2168 1150 800 8 0 10305640 1200
2168 1150 900 8 0 2332033 1200
2168 1150 900 16 0 8599717 1200
2168 1150 1000 16 0 4124417 1500
2231 1100 900 16 0 1205873 1500
2231 1100 1000 16 0 1787824 1500
2231 1150 1000 16 0 1338188 1500
2294 1150 900 16 0 196219 1500
2294 1150 900 32 0 5762986 1500
2357 1150 900 16 0 3321669 1500
2357 1150 900 32 0 2713212 1500
2420 1100 1000 32 0 4622511 1800
2420 1150 900 16 0 3594226 1500
2420 1150 900 32 0 2127326 1500
2602 1150 1000 32 0 445689 1800
2784 1200 1000 32 0 152961 1800
2875 1200 1000 32 0 477330 1800
2966 1250 1000 32 0 1020148 1800
3057 1250 1000 32 0 1197145 1800
3148 1250 900 32 0 652948 1800
3148 1250 1000 32 0 432089 1800
3148 1250 1000 64 0 1811847 2100
3148 1300 1000 32 0 989204 1800
3239 1200 1000 64 0 509016 2100
3239 1250 900 32 0 1844346 1800
3239 1250 1000 64 0 953255 2100
3330 1250 1000 64 0 1999625 2100
3421 1250 1000 64 0 177375 2100
3603 1300 1000 64 0 575619 2100
3694 1300 1000 64 0 78782 2100
R 530 536 647 1183 7 3 170832415 0 39819499 0 0 0 0 0 0
530 850 700 1 1 108950854 530
530 900 900 0 1 126741632 530
530 900 700 1 1 25677899 530
530 950 950 0 1 77181668 530
647 750 600 8 1 20528368 647
647 800 600 2 1 49309200 647
647 800 600 4 1 98211586 647
647 850 600 1 1 5436853 647
647 850 700 2 1 5336452 647
647 900 900 0 1 58517132 647
647 900 700 1 1 38414254 647
647 950 950 0 1 8386364 647
1655 1100 1000 8 0 15621610 1200
1907 1150 1000 8 0 12039661 1200
1970 1150 1000 8 0 9390063 1200
2033 1200 1000 8 0 27777708 1200
2096 1150 900 8 0 7703930 1200
2096 1150 900 16 0 5244125 1200
2096 1200 900 8 0 4788296 1200
2096 1200 1000 8 0 12327766 1200
2159 1100 900 16 0 1393181 1500
2159 1100 1000 16 0 3390795 1500
2159 1100 900 32 0 1434530 1500
2159 1150 800 8 0 11998849 1200
2159 1150 900 16 0 11080855 1200
2159 1150 1000 16 0 4214220 1500
2222 1100 900 16 0 1906163 1500
2222 1100 900 32 0 5713311 1500
2285 1100 900 16 0 789878 1500
2285 1100 900 32 0 2012289 1500
2348 1150 900 16 0 3461411 1500
2411 1100 1000 32 0 4509504 1800
2411 1150 900 16 0 2499378 1500
2411 1150 900 32 0 2467653 1500
2502 1100 1000 32 0 826277 1800
2866 1200 1000 32 0 658214 1800
2957 1200 1000 32 0 345212 1800
2957 1250 1000 32 0 688721 1800
3048 1250 1000 32 0 852391 1800
3139 1250 1000 32 0 532241 1800
3139 1250 1000 64 0 1827686 2100
3139 1300 1000 32 0 1229847 1800
3230 1200 1000 64 0 308551 2100
3230 1250 900 32 0 1948365 1800
3230 1250 1000 64 0 612722 2100
3230 1300 900 32 0 443537 1800
3230 1300 1000 32 0 28367 1800
3321 1200 1000 64 0 22569 2100
3321 1250 1000 64 0 2482144 2100
3412 1250 1000 64 0 154457 2100
3594 1300 1000 64 0 577008 2100
3685 1300 1000 64 0 152365 2100
R 536 542 637 1176 7 3 167722770 0 40018127 0 0 0 0 0 0
536 800 600 1 1 15646493 536
536 900 900 0 1 128049220 536
536 900 700 1 1 117026510 536
536 950 950 0 1 79337952 536
637 750 600 8 1 47777306 637
637 800 600 2 1 49170471 637
637 800 600 4 1 89817179 637
637 850 600 1 1 15500183 637
637 900 900 0 1 63909508 637
637 900 700 1 1 21562953 637
637 950 950 0 1 7192990 637
1645 1100 1000 8 0 591604 1200
1897 1150 1000 8 0 10694526 1200
1960 1150 1000 8 0 13191968 1200
2023 1200 1000 8 0 27664384 1200
2086 1150 900 8 0 7783326 1200
2086 1150 900 16 0 4725881 1200
2086 1200 900 8 0 2195907 1200
2086 1200 1000 8 0 16978849 1200
2149 1100 900 16 0 1466731 1500
2149 1100 1000 16 0 3529454 1500
2149 1100 900 32 0 964890 1500
2149 1150 800 8 0 12196197 1200
2149 1150 900 16 0 11532332 1200
2149 1150 1000 16 0 4248174 1500
2212 1100 900 16 0 4368873 1500
2212 1100 900 32 0 7480951 1500
2275 1100 900 32 0 1502978 1500
2338 1150 900 16 0 2013399 1500
2401 1100 900 32 0 1441290 1500
2401 1100 1000 32 0 2311804 1800
2401 1150 900 16 0 1858326 1500
2401 1150 900 32 0 1935728 1500
2492 1100 1000 32 0 2450654 1800
2583 1150 1000 32 0 116343 1800
2856 1200 1000 32 0 1272408 1800
2947 1250 1000 32 0 1030353 1800
3038 1250 1000 32 0 402955 1800
3129 1250 1000 32 0 251537 1800
3129 1250 1000 64 0 1881720 2100
3129 1300 1000 32 0 989853 1800
3220 1250 900 32 0 1853127 1800
3220 1250 1000 64 0 596878 2100
3220 1300 900 32 0 380701 1800
3220 1300 1000 32 0 323821 1800
3311 1200 1000 64 0 163703 2100
3311 1250 1000 64 0 2631929 2100
3311 1300 900 32 0 101380 1800
3402 1250 1000 64 0 205684 2100
3584 1300 1000 64 0 549074 2100
3675 1300 1000 64 0 188673 2100
R 542 548 629 1169 7 3 162671519 0 39738595 0 0 0 0 0 0
542 850 600 1 1 30820898 542
542 900 900 0 1 120109622 542
542 900 700 1 1 122887194 542
542 950 950 0 1 87685995 542
629 750 600 8 1 53977149 629
629 800 600 2 1 50217225 629
629 800 600 4 1 88701410 629
629 850 600 1 1 15915165 629
629 900 900 0 1 64442835 629
629 950 950 0 1 6247349 629
1700 1100 1000 8 0 497646 1200
1889 1150 1000 8 0 1971640 1200
1952 1150 1000 8 0 17102965 1200
2015 1150 900 8 0 2379537 1200
2015 1150 1000 8 0 25973506 1200
2078 1150 900 8 0 8143279 1200
2078 1150 900 16 0 1769137 1200
2078 1200 1000 8 0 20884586 1200
2141 1100 1000 16 0 3801172 1500
2141 1150 800 8 0 13619941 1200
2141 1150 900 16 0 13000294 1200
2141 1150 1000 16 0 4238815 1500
2204 1100 900 16 0 4790935 1500
2204 1100 1000 16 0 2444063 1500
2204 1100 900 32 0 8976243 1500
2204 1150 1000 16 0 188498 1500
2267 1100 900 32 0 1209338 1500
2330 1100 900 32 0 801080 1500
2330 1150 900 16 0 726211 1500
2393 1100 1000 32 0 609628 1800
2393 1150 900 16 0 2123820 1500
2393 1150 900 32 0 1534103 1500
2456 1100 1000 32 0 4166957 1800
2456 1150 900 32 0 1312163 1500
2456 1150 1000 32 0 667791 1800
2911 1200 1000 32 0 1707058 1800
3002 1250 1000 32 0 198789 1800
3093 1250 1000 32 0 1535028 1800
3184 1250 900 32 0 650168 1800
3184 1250 1000 32 0 416093 1800
3184 1250 1000 64 0 1844725 2100
3184 1300 1000 32 0 455681 1800
3275 1250 900 32 0 1741931 1800
3275 1250 1000 64 0 1758529 2100
3366 1250 1000 64 0 1161516 2100
3457 1300 1000 64 0 22067 2100
3548 1300 1000 64 0 505620 2100
3639 1300 1000 64 0 427480 2100
3730 1300 1000 64 0 27036 2100
R 548 554 620 1162 7 3 152322173 0 40013918 0 0 0 0 0 0
548 750 600 4 1 37671913 548
548 800 600 2 1 47966829 548
548 800 600 4 1 7466803 548
548 850 600 1 1 32387111 548
548 850 700 1 1 99293241 548
548 900 900 0 1 101330966 548
548 900 700 1 1 21333653 548
548 950 950 0 1 110095249 548
620 750 600 8 1 57648075 620
620 800 600 4 1 63343931 620
620 900 900 0 1 66947795 620
620 950 950 0 1 5086077 620
1880 1150 1000 8 0 5067250 1200
1943 1150 1000 8 0 17318900 1200
2006 1150 900 8 0 4869242 1200
2006 1150 1000 8 0 16841148 1200
2069 1150 900 8 0 2658520 1200
2069 1200 1000 8 0 28164722 1200
2132 1150 800 8 0 11188662 1200
2132 1150 900 8 0 5582556 1200
2132 1150 900 16 0 16669429 1200
2132 1150 1000 16 0 58605 1500
2132 1200 900 8 0 483347 1200
2195 1100 900 16 0 5311620 1500
2195 1100 1000 16 0 2317897 1500
2195 1100 900 32 0 9658510 1500
2195 1150 1000 16 0 5125255 1500
2321 1100 900 32 0 956717 1500
2384 1100 1000 32 0 125585 1800
2384 1150 900 16 0 2625567 1500
2384 1150 900 32 0 1546969 1500
2447 1100 1000 32 0 3324634 1800
2447 1150 900 32 0 1303658 1500
2447 1150 1000 32 0 1130723 1800
2538 1100 1000 32 0 326757 1800
2811 1200 1000 32 0 1300765 1800
2902 1200 1000 32 0 1764527 1800
2993 1250 1000 32 0 298611 1800
3084 1250 1000 32 0 934568 1800
3175 1250 900 32 0 952556 1800
3175 1250 1000 32 0 310916 1800
3175 1250 1000 64 0 1776926 2100
3175 1300 1000 32 0 173426 1800
3266 1200 1000 64 0 977838 2100
3266 1250 900 32 0 1560798 1800
3266 1250 1000 64 0 1215544 2100
3357 1250 1000 64 0 1362354 2100
3448 1250 1000 64 0 1833 2100
3539 1300 1000 64 0 241780 2100
3630 1300 1000 64 0 320609 2100
3721 1300 1000 64 0 42970 2100
R 554 560 612 1156 7 3 146187668 0 39933514 0 0 0 0 0 0
554 750 600 4 1 43632177 554
554 750 600 8 1 62033755 554
554 800 600 2 1 47797855 554
554 850 600 1 1 30376006 554
554 850 700 1 1 88116970 554
554 900 900 0 1 97780023 554
554 900 700 1 1 29104418 554
554 950 950 0 1 122251762 554
612 750 600 8 1 683246 612
612 800 600 4 1 57037233 612
612 900 900 0 1 71407664 612
612 950 950 0 1 3645222 612
1872 1150 1000 8 0 10604196 1200
1935 1150 1000 8 0 17714499 1200
1998 1150 900 8 0 4672143 1200
1998 1150 1000 8 0 15601522 1200
2061 1150 900 8 0 259019 1200
2061 1200 1000 8 0 25568984 1200
2124 1150 800 8 0 10276091 1200
2124 1150 900 8 0 6664244 1200
2124 1150 1000 16 0 15409520 1500
2124 1200 900 8 0 2387804 1200
2187 1100 800 16 0 395148 1500
2187 1100 900 16 0 8412762 1500
2187 1100 900 32 0 9291599 1500
2187 1100 1000 32 0 2646631 1800
2187 1150 800 8 0 2112731 1200
2187 1150 1000 16 0 5710476 1500
2376 1150 900 16 0 830460 1500
2376 1150 1000 32 0 1382778 1800
2439 1100 900 32 0 3376814 1800
2439 1100 1000 32 0 780352 1800
2439 1150 1000 32 0 2078973 1800
2530 1100 900 32 0 493520 1800
2894 1200 900 32 0 1359861 1800
2985 1250 900 32 0 308603 1800
3076 1250 900 32 0 961766 1800
3167 1250 900 32 0 745757 1800
3167 1250 1000 64 0 1753631 2100
3167 1300 900 32 0 1089150 1800
3258 1200 1000 64 0 833983 2100
3258 1250 900 32 0 1854064 1800
3258 1250 1000 64 0 1085818 2100
3349 1250 1000 64 0 1526558 2100
3440 1250 1000 64 0 27014 2100
3622 1300 1000 64 0 485632 2100
3713 1300 1000 64 0 110410 2100
R 560 566 603 1149 7 3 141633293 0 40131827 0 0 0 0 0 0
560 750 500 4 1 47020205 560
560 750 600 4 1 5556519 560
560 750 600 8 1 40949455 560
560 800 600 2 1 47208229 560
560 800 600 4 1 34926035 560
560 850 600 1 1 30337279 560
560 850 700 1 1 28416098 560
560 900 900 0 1 61328428 560
560 900 700 1 1 84463731 560
560 950 950 0 1 169930122 560
603 800 600 4 1 24658772 603
603 900 900 0 1 76393445 603
1863 1150 1000 8 0 15783859 1200
1926 1150 1000 8 0 19184161 1200
1989 1150 900 8 0 898663 1200
1989 1150 1000 8 0 21661298 1200
2052 1200 1000 8 0 21875451 1200
2115 1150 800 8 0 6695915 1200
2115 1150 900 8 0 3537599 1200
2115 1150 1000 16 0 15829964 1500
2115 1200 900 8 0 5011879 1200
2115 1200 1000 8 0 1972539 1200
2178 1100 800 16 0 2667338 1500
2178 1100 900 16 0 4893832 1500
2178 1100 1000 16 0 1277711 1500
2178 1100 900 32 0 9545002 1500
2178 1100 1000 32 0 2339055 1800
2178 1150 800 8 0 6803265 1200
2178 1150 1000 16 0 5117612 1500
2241 1100 1000 32 0 1237741 1800
2367 1150 1000 32 0 125721 1800
2430 1100 900 32 0 3574477 1800
2430 1100 1000 32 0 899972 1800
2430 1150 1000 32 0 2538827 1800
2885 1200 1000 32 0 1149769 1800
2976 1250 1000 32 0 393147 1800
3067 1250 1000 32 0 1153427 1800
3158 1250 900 32 0 621988 1800
3158 1250 1000 64 0 1713063 2100
3158 1300 900 32 0 445590 1800
3158 1300 1000 32 0 709077 1800
3249 1200 1000 64 0 1081653 2100
3249 1250 900 32 0 1919881 1800
3249 1250 1000 64 0 880328 2100
3249 1300 900 32 0 113621 1800
3340 1250 1000 64 0 1556531 2100
3431 1250 1000 64 0 74479 2100
3613 1300 1000 64 0 466686 2100
3704 1300 1000 64 0 95465 2100
R 566 572 595 1142 7 3 138674360 0 39985402 0 0 0 0 0 0
566 750 500 4 1 66644433 566
566 750 600 4 1 50185110 566
566 750 600 8 1 15884812 566
566 800 600 2 1 48476728 566
566 850 600 1 1 32626671 566
566 850 700 1 1 75954094 566
566 900 900 0 1 4367566 566
566 900 700 1 1 33600771 566
566 950 950 0 1 223881635 566
595 750 600 4 1 4393520 595
595 900 900 0 1 88368759 595
1099 950 600 4 1 4166208 595
1792 1150 1000 8 0 4762144 1200
1855 1150 1000 8 0 18817118 1200
1918 1150 1000 8 0 20446191 1200
1981 1150 900 8 0 864056 1200
1981 1150 1000 8 0 17347190 1200
2044 1200 1000 8 0 22862750 1200
2107 1150 800 8 0 3378084 1200
2107 1150 900 8 0 6843917 1200
2107 1150 1000 16 0 13666044 1500
2107 1200 900 8 0 2323335 1200
2107 1200 1000 8 0 1739811 1200
2170 1100 800 16 0 2780782 1500
2170 1100 900 16 0 5842160 1500
2170 1100 1000 16 0 1349068 1500
2170 1100 900 32 0 9457886 1500
2170 1100 1000 32 0 1678590 1800
2170 1150 800 8 0 11100514 1200
2170 1150 1000 16 0 4208175 1500
2233 1100 800 16 0 8587 1500
2233 1100 1000 32 0 2332854 1800
2422 1100 900 32 0 2474398 1800
2422 1100 1000 32 0 1023030 1800
2422 1150 900 16 0 374617 1500
2422 1150 1000 32 0 2365957 1800
2513 1100 900 32 0 1367055 1800
2877 1200 1000 32 0 637878 1800
2968 1250 1000 32 0 924084 1800
3059 1250 1000 32 0 1333095 1800
3150 1250 900 32 0 175783 1800
3150 1250 1000 64 0 1704408 2100
3150 1300 900 32 0 482309 1800
3150 1300 1000 32 0 258500 1800
3241 1200 1000 64 0 954054 2100
3241 1250 900 32 0 1866789 1800
3241 1250 1000 64 0 730597 2100
3241 1300 900 32 0 554885 1800
3332 1250 1000 64 0 1860757 2100
3423 1250 1000 64 0 128086 2100
3605 1300 1000 64 0 408024 2100
3696 1300 1000 64 0 156398 2100
R 572 578 587 1135 7 3 135231782 0 39622675 0 0 0 0 0 0
572 750 600 4 1 114071853 572
572 750 600 8 1 17099647 572
572 800 600 2 1 47365944 572
572 850 600 1 1 37852654 572
572 850 700 1 1 91123014 572
572 900 900 0 1 92294333 572
572 900 700 1 1 12249833 572
572 950 950 0 1 148771351 572
587 900 900 0 1 84908113 587
1784 1150 1000 8 0 23100675 1200
1910 1150 1000 8 0 20443470 1200
1973 1150 1000 8 0 24040235 1200
2036 1150 900 8 0 466854 1200
2036 1200 1000 8 0 23059888 1200
2099 1150 800 8 0 1522346 1200
2099 1150 900 8 0 8812463 1200
2099 1150 1000 16 0 13295997 1500
2099 1200 900 8 0 1711480 1200
2099 1200 1000 8 0 2538463 1200
2162 1100 900 16 0 5515827 1500
2162 1100 1000 16 0 2785900 1500
2162 1100 900 32 0 9349894 1500
2162 1100 1000 32 0 1699723 1800
2162 1150 800 8 0 11395660 1200
2162 1150 1000 16 0 4248928 1500
2225 1100 800 16 0 2176995 1500
2225 1100 1000 32 0 2383635 1800
2414 1100 1000 32 0 3041882 1800
2414 1150 900 16 0 117855 1500
2414 1150 1000 32 0 2381144 1800
2505 1100 900 32 0 460884 1800
2505 1100 1000 32 0 1457115 1800
2869 1200 1000 32 0 28532 1800
2960 1250 1000 32 0 1244660 1800
3051 1250 1000 32 0 1455403 1800
3142 1250 1000 64 0 1608488 2100
3142 1300 1000 32 0 767910 1800
3233 1200 900 64 0 309280 2100
3233 1200 1000 64 0 441468 2100
3233 1250 900 32 0 1867845 1800
3233 1250 1000 64 0 582956 2100
3233 1300 900 32 0 763983 1800
3233 1300 1000 32 0 33281 1800
3233 1300 1000 64 0 150671 2100
3324 1250 900 64 0 1155137 2100
3324 1250 1000 64 0 1065936 2100
3415 1250 900 64 0 141769 2100
3597 1300 1000 64 0 396253 2100
3688 1300 1000 64 0 187942 2100
R 578 584 579 1129 7 3 132689635 0 39617509 0 0 0 0 0 0
578 750 600 4 1 104339199 578
578 750 600 8 1 5550433 578
578 800 600 2 1 46681562 578
578 800 600 4 1 13726202 578
578 850 600 1 1 36986766 578
578 850 700 1 1 74056291 578
578 900 900 0 1 93626074 578
578 900 700 1 1 30017576 578
578 950 950 0 1 239793615 578
1776 1150 1000 8 0 24275227 1200
1902 1150 1000 8 0 20499789 1200
1965 1150 1000 8 0 24260217 1200
2028 1200 1000 8 0 24560022 1200
2091 1150 900 8 0 8082711 1200
2091 1150 1000 16 0 14741677 1500
2091 1200 900 8 0 3457936 1200
2091 1200 1000 8 0 2955516 1200
2154 1100 800 16 0 2364026 1500
2154 1100 900 16 0 4273844 1500
2154 1100 1000 16 0 1286321 1500
2154 1100 900 32 0 10194771 1500
2154 1150 800 8 0 12135806 1200
2154 1150 1000 16 0 4167236 1500
2217 1100 800 16 0 1419319 1500
2217 1100 1000 32 0 3586050 1800
2406 1100 1000 32 0 2546790 1800
2406 1150 1000 32 0 2019301 1800
2497 1100 1000 32 0 2647773 1800
2952 1250 1000 32 0 1016789 1800
3043 1250 1000 32 0 1520375 1800
3134 1250 900 32 0 455728 1800
3134 1250 1000 64 0 1161057 2100
3134 1300 1000 32 0 737698 1800
3225 1200 900 64 0 758887 2100
3225 1200 1000 64 0 71909 2100
3225 1250 900 32 0 1888884 1800
3225 1250 1000 64 0 550774 2100
3225 1300 900 32 0 460148 1800
3225 1300 1000 64 0 620521 2100
3316 1200 900 64 0 468852 2100
3316 1250 900 64 0 1932227 2100
3407 1250 900 64 0 154534 2100
3589 1300 900 64 0 324418 2100
3680 1300 900 64 0 118024 2100
R 584 590 584 1122 7 3 130513912 0 39915897 0 0 0 0 0 0
584 750 600 4 1 77655955 584
584 750 600 8 1 21326569 584
584 800 600 2 1 46466173 584
584 800 600 4 1 33529465 584
584 850 600 1 1 37863982 584
584 850 700 1 1 90703814 584
584 900 900 0 1 93192897 584
584 900 700 1 1 13583788 584
584 950 950 0 1 237527796 584
1781 1150 1000 8 0 7047532 1200
1844 1150 1000 8 0 14519761 1200
1907 1150 1000 8 0 20794066 1200
1970 1150 1000 8 0 24527757 1200
2033 1150 900 8 0 2724953 1200
2033 1200 1000 8 0 21384315 1200
2096 1150 800 8 0 4491655 1200
2096 1150 900 8 0 8211252 1200
2096 1150 1000 16 0 13767590 1500
2096 1200 1000 8 0 2178349 1200
2159 1100 900 16 0 7430349 1500
2159 1100 1000 16 0 2707919 1500
2159 1100 900 32 0 10819931 1500
2159 1100 1000 32 0 329211 1800
2159 1150 800 8 0 8455538 1200
2159 1150 1000 16 0 4289212 1500
2222 1100 1000 32 0 3442369 1800
2411 1100 1000 32 0 2615392 1800
2411 1150 1000 32 0 2034359 1800
2502 1100 1000 32 0 2340709 1800
2866 1200 1000 32 0 598830 1800
2957 1250 1000 32 0 1009169 1800
3048 1250 1000 32 0 1327761 1800
3139 1250 900 32 0 566720 1800
3139 1250 1000 64 0 981682 2100
3139 1300 900 32 0 8605 1800
3139 1300 1000 32 0 539005 1800
3230 1200 900 64 0 492392 2100
3230 1200 1000 64 0 330541 2100
3230 1250 900 32 0 1904506 1800
3230 1250 1000 64 0 562875 2100
3230 1300 900 32 0 369453 1800
3230 1300 1000 64 0 766168 2100
3321 1250 900 64 0 2274225 2100
3412 1250 900 64 0 146745 2100
3594 1300 900 64 0 113157 2100
3594 1300 1000 64 0 287584 2100
3685 1300 900 64 0 128138 2100
R 590 596 590 1116 7 3 128359288 0 40353001 0 0 0 0 0 0
590 750 600 4 1 59527818 590
590 750 600 8 1 26238488 590
590 800 600 2 1 48256948 590
590 800 600 4 1 49806842 590
590 850 600 1 1 30007333 590
590 900 900 0 1 92730215 590
590 900 700 1 1 112196806 590
590 950 950 0 1 236632426 590
1787 1150 1000 8 0 2221874 1200
1850 1150 1000 8 0 17205229 1200
1913 1150 1000 8 0 20627661 1200
1976 1150 1000 8 0 23866187 1200
2039 1150 900 8 0 1473230 1200
2039 1200 1000 8 0 22193683 1200
2102 1150 800 8 0 4455201 1200
2102 1150 900 8 0 6653418 1200
2102 1150 1000 16 0 13478920 1500
2102 1200 900 8 0 1133226 1200
2102 1200 1000 8 0 2453682 1200
2165 1100 800 16 0 2421751 1500
2165 1100 900 16 0 6593950 1500
2165 1100 1000 16 0 1356243 1500
2165 1100 900 32 0 9893189 1500
2165 1100 1000 32 0 2222902 1800
2165 1150 800 8 0 10434055 1200
2165 1150 1000 16 0 4340767 1500
2228 1100 1000 32 0 2124453 1800
2417 1100 1000 32 0 1689089 1800
2417 1150 1000 32 0 2124038 1800
2508 1100 1000 32 0 3615356 1800
2872 1200 1000 32 0 416013 1800
2963 1250 1000 32 0 970943 1800
3054 1250 900 32 0 63639 1800
3054 1250 1000 32 0 1298050 1800
3145 1250 1000 64 0 1722222 2100
3145 1300 900 32 0 532486 1800
3145 1300 1000 32 0 101044 1800
3236 1200 900 64 0 464056 2100
3236 1200 1000 64 0 492164 2100
3236 1250 900 32 0 1906197 1800
3236 1250 1000 64 0 622964 2100
3236 1300 900 32 0 708783 1800
3236 1300 1000 64 0 32631 2100
3327 1250 900 64 0 1900330 2100
3327 1250 1000 64 0 270927 2100
3418 1250 900 64 0 139899 2100
3600 1300 1000 64 0 395673 2100
3691 1300 1000 64 0 74736 2100
R 596 602 596 1110 7 3 126248613 0 40679780 0 0 0 0 0 0
596 750 600 8 1 40329781 596
596 800 600 2 1 48424102 596
596 800 600 4 1 100763450 596
596 850 600 1 1 30163389 596
596 900 900 0 1 92618304 596
596 900 700 1 1 114940736 596
596 950 950 0 1 233719663 596
1856 1150 1000 8 0 17568145 1200
1919 1150 1000 8 0 20560632 1200
1982 1150 900 8 0 1889286 1200
1982 1150 1000 8 0 21306768 1200
2045 1200 1000 8 0 22996788 1200
2108 1150 800 8 0 4617054 1200
2108 1150 900 8 0 6245842 1200
2108 1150 1000 16 0 13585437 1500
2108 1200 900 8 0 2594678 1200
2108 1200 1000 8 0 948448 1200
2171 1100 800 16 0 3357482 1500
2171 1100 900 16 0 4306288 1500
2171 1100 1000 16 0 2645650 1500
2171 1100 900 32 0 9856721 1500
2171 1100 1000 32 0 2403721 1800
2171 1150 800 8 0 10262492 1200
2171 1150 1000 16 0 4241868 1500
2234 1100 1000 32 0 1322379 1800
2423 1100 1000 32 0 1641945 1800
2423 1150 1000 32 0 2775203 1800
2514 1100 1000 32 0 3381207 1800
2878 1200 1000 32 0 1416867 1800
2969 1250 1000 32 0 737855 1800
3060 1250 900 32 0 575645 1800
3060 1250 1000 32 0 761475 1800
3151 1250 900 32 0 492228 1800
3151 1250 1000 64 0 1711193 2100
3151 1300 900 32 0 53936 1800
3242 1200 900 64 0 285470 2100
3242 1200 1000 64 0 936058 2100
3242 1250 900 32 0 1920032 1800
3242 1250 1000 64 0 629852 2100
3242 1300 900 32 0 372244 1800
3333 1250 1000 64 0 1855337 2100
3424 1250 1000 64 0 111986 2100
3606 1300 1000 64 0 395917 2100
3697 1300 1000 64 0 148076 2100
R 602 608 602 1104 7 3 124252243 0 40982833 0 0 0 0 0 0
602 750 600 8 1 46374805 602
602 800 600 2 1 48518016 602
602 800 600 4 1 98407769 602
602 850 600 1 1 26777029 602
602 900 900 0 1 91723304 602
602 900 700 1 1 121948650 602
602 950 950 0 1 230768351 602
1862 1150 1000 8 0 16183339 1200
1925 1150 1000 8 0 19977407 1200
1988 1150 900 8 0 1569030 1200
1988 1150 1000 8 0 21687392 1200
2051 1200 1000 8 0 22514466 1200
2114 1150 800 8 0 3229426 1200
2114 1150 900 8 0 6208973 1200
2114 1150 1000 16 0 14163475 1500
2114 1200 900 8 0 2381315 1200
2114 1200 1000 8 0 1352881 1200
2177 1100 800 16 0 1510349 1500
2177 1100 900 16 0 7329962 1500
2177 1100 1000 16 0 1330488 1500
2177 1100 900 32 0 9970066 1500
2177 1100 1000 32 0 3256467 1800
2177 1150 800 8 0 11558906 1200
2177 1150 1000 16 0 4161598 1500
2240 1100 1000 32 0 70546 1800
2429 1100 1000 32 0 2086060 1800
2429 1150 1000 32 0 3078250 1800
2520 1100 900 32 0 1861637 1800
2520 1100 1000 32 0 1121741 1800
2884 1200 1000 32 0 1495108 1800
2975 1250 1000 32 0 702604 1800
3066 1250 900 32 0 351161 1800
3066 1250 1000 32 0 744494 1800
3157 1250 900 32 0 678939 1800
3157 1250 1000 64 0 1720794 2100
3157 1300 900 32 0 316166 1800
3248 1200 1000 64 0 1338384 2100
3248 1250 900 32 0 1971326 1800
3248 1250 1000 64 0 645971 2100
3248 1300 900 32 0 114995 1800
3339 1250 1000 64 0 1750053 2100
3430 1250 1000 64 0 84570 2100
3612 1300 1000 64 0 413226 2100
3703 1300 1000 64 0 115457 2100
R 608 610 608 1102 7 3 121611055 0 41095828 0 0 0 0 0 0
608 750 600 8 1 62221569 608
608 800 600 2 1 48287017 608
608 800 600 4 1 92762968 608
608 850 600 1 1 26856939 608
608 900 900 0 1 87280434 608
608 900 700 1 1 127646887 608
608 950 950 0 1 24019920 608
608 1000 1000 0 1 203463629 608
1868 1150 1000 8 0 12686486 1200
1931 1150 1000 8 0 19141229 1200
1994 1200 1000 8 0 21539740 1200
2057 1200 900 8 0 2083740 1200
2057 1200 1000 8 0 21361553 1200
2120 1150 800 8 0 9406329 1200
2120 1150 900 8 0 3835031 1200
2120 1150 1000 16 0 17263333 1500
2120 1200 900 8 0 4846368 1200
2183 1100 800 16 0 2209307 1500
2183 1100 900 16 0 6060689 1500
2183 1100 900 32 0 8960041 1500
2183 1100 1000 32 0 3476613 1800
2183 1150 800 8 0 3566666 1200
2183 1150 1000 16 0 4942376 1500
2372 1150 900 16 0 868892 1500
2435 1100 900 32 0 1283202 1800
2435 1100 1000 32 0 1102548 1800
2435 1150 900 16 0 495558 1500
2435 1150 1000 32 0 3134199 1800
2526 1100 900 32 0 2774256 1800
2890 1200 1000 32 0 1789295 1800
2981 1250 1000 32 0 221789 1800
3072 1250 1000 32 0 962973 1800
3163 1250 900 32 0 1068333 1800
3163 1250 1000 64 0 1935506 2100
3163 1300 900 32 0 557130 1800
3163 1300 1000 32 0 73919 1800
3254 1200 1000 64 0 1930311 2100
3254 1250 900 32 0 1567244 1800
3254 1250 1000 64 0 595426 2100
3345 1250 1000 64 0 1160881 2100
3436 1250 1000 64 0 43417 2100
3618 1300 1000 64 0 506647 2100
3709 1300 1000 64 0 102753 2100
R 610 620 610 1091 9 3 120741159 0 41136698 0 0 0 0 0 0
610 750 600 8 1 60548982 610
610 800 600 2 1 48525974 610
610 800 600 4 1 92376760 610
610 850 600 1 1 26354953 610
610 900 900 0 1 80609791 610
610 900 700 1 1 127273366 610
610 950 950 0 1 11816251 610
610 1000 1000 0 1 226164492 610
1870 1150 1000 8 0 12979740 1200
1933 1150 1000 8 0 19455173 1200
1996 1150 900 8 0 2573880 1200
1996 1150 1000 8 0 19188271 1200
2059 1150 900 8 0 740983 1200
2059 1200 1000 8 0 22853077 1200
2122 1150 800 8 0 10641470 1200
2122 1150 900 8 0 3888631 1200
2122 1150 1000 16 0 16201209 1500
2122 1200 900 8 0 4065617 1200
2185 1100 800 16 0 3556571 1500
2185 1100 900 16 0 4775541 1500
2185 1100 900 32 0 9503093 1500
2185 1100 1000 32 0 3218719 1800
2185 1150 800 8 0 2764335 1200
2185 1150 1000 16 0 5664598 1500
2374 1150 900 16 0 335021 1500
2437 1100 1000 32 0 2267371 1800
2437 1150 900 16 0 201630 1500
2437 1150 1000 32 0 3217430 1800
2527 1100 900 32 0 2853174 1800
2887 1200 900 32 0 1895902 1800
2977 1250 1000 32 0 280485 1800
3067 1250 900 32 0 707978 1800
3067 1250 1000 32 0 244233 1800
3157 1250 900 32 0 630485 1800
3157 1250 1000 64 0 1785768 2100
3157 1300 900 32 0 413573 1800
3247 1200 1000 64 0 502773 2100
3247 1250 900 32 0 1978939 1800
3247 1250 1000 64 0 1101334 2100
3247 1300 900 32 0 131206 1800
3337 1250 1000 64 0 1845253 2100
3427 1250 1000 64 0 99838 2100
3607 1300 1000 64 0 460377 2100
3697 1300 1000 64 0 227917 2100
R 620 630 620 1081 9 3 118268129 0 41162299 0 0 0 0 0 0
620 750 600 8 1 37367251 620
620 800 600 2 1 46747339 620
620 800 600 4 1 103347848 620
620 850 600 1 1 26336862 620
620 900 900 0 1 83727145 620
620 900 700 1 1 123998288 620
620 950 950 0 1 10446670 620
620 1000 1000 0 1 236402995 620
1754 1150 1000 8 0 2894530 1200
1880 1150 1000 8 0 20169841 1200
1943 1150 1000 8 0 20961038 1200
2006 1150 900 8 0 5535503 1200
2006 1150 1000 8 0 17418369 1200
2069 1150 900 8 0 6493543 1200
2069 1200 1000 8 0 18411902 1200
2132 1150 800 8 0 13445149 1200
2132 1150 900 8 0 2126270 1200
2132 1150 1000 16 0 17344982 1500
2195 1100 800 16 0 4039424 1500
2195 1100 900 16 0 4585915 1500
2195 1100 900 32 0 9795572 1500
2195 1100 1000 32 0 3237851 1800
2195 1150 1000 16 0 4163918 1500
2447 1100 900 32 0 1271184 1800
2447 1100 1000 32 0 766061 1800
2447 1150 1000 32 0 3084505 1800
2537 1100 900 32 0 3150732 1800
2897 1200 900 32 0 121328 1800
2897 1200 1000 32 0 1210379 1800
2987 1250 1000 32 0 517052 1800
3077 1250 900 32 0 504111 1800
3077 1250 1000 32 0 630245 1800
3167 1250 900 32 0 865066 1800
3167 1250 1000 64 0 1801181 2100
3167 1300 900 32 0 325984 1800
3257 1200 1000 64 0 1115397 2100
3257 1250 900 32 0 1869507 1800
3257 1250 1000 64 0 969324 2100
3347 1250 1000 64 0 1521618 2100
3437 1250 1000 64 0 52094 2100
3617 1300 1000 64 0 460899 2100
3707 1300 1000 64 0 134720 2100
R 630 640 630 1071 9 3 115341046 0 41414581 0 0 0 0 0 0
630 750 600 8 1 34575194 630
630 800 600 4 1 103811711 630
630 850 600 1 1 26268508 630
630 850 600 2 1 46004020 630
630 900 900 0 1 84757704 630
630 900 700 1 1 124588723 630
630 950 950 0 1 9649020 630
630 1000 1000 0 1 240530217 630
1827 1150 1000 8 0 5350471 1200
1890 1150 1000 8 0 20773186 1200
1953 1150 1000 8 0 21411492 1200
2016 1150 900 8 0 22166950 1200
2016 1150 1000 8 0 1417781 1200
2079 1150 900 8 0 7306954 1200
2079 1150 1000 16 0 4035353 1500
2079 1200 1000 8 0 14910092 1200
2142 1100 900 16 0 2069072 1500
2142 1100 1000 16 0 2049773 1500
2142 1100 900 32 0 895948 1500
2142 1150 800 8 0 13752874 1200
2142 1150 1000 16 0 15531048 1500
2205 1100 800 16 0 5717137 1500
2205 1100 900 16 0 2629726 1500
2205 1100 900 32 0 8606452 1500
2205 1100 1000 32 0 3446433 1800
2457 1100 900 32 0 763335 1800
2457 1100 1000 32 0 2059261 1800
2457 1150 1000 32 0 2821817 1800
2547 1100 900 32 0 1673000 1800
2907 1250 1000 32 0 1108106 1800
2997 1250 1000 32 0 563751 1800
3087 1250 1000 32 0 1167155 1800
3177 1250 900 32 0 1060262 1800
3177 1250 1000 64 0 1834068 2100
3177 1300 900 32 0 426055 1800
3177 1300 1000 32 0 417485 1800
3267 1200 1000 64 0 1410741 2100
3267 1250 900 32 0 1628470 1800
3267 1250 1000 64 0 970217 2100
3357 1250 1000 64 0 1366259 2100
3447 1250 1000 64 0 17562 2100
3627 1300 1000 64 0 479162 2100
3717 1300 1000 64 0 21851 2100
R 640 650 640 1061 9 3 113055154 0 41861724 0 0 0 0 0 0
640 750 600 8 1 10083683 640
640 800 600 4 1 111201128 640
640 850 600 1 1 28287799 640
640 850 600 2 1 47477954 640
640 900 900 0 1 87722770 640
640 900 700 1 1 119606676 640
640 950 950 0 1 8291574 640
640 1000 1000 0 1 250797518 640
1774 1150 1000 8 0 14726851 1200
1900 1150 1000 8 0 20597954 1200
1963 1150 1000 8 0 24379403 1200
2026 1150 900 8 0 2674833 1200
2026 1200 1000 8 0 21727019 1200
2089 1150 800 8 0 1050103 1200
2089 1150 900 8 0 7534539 1200
2089 1150 1000 16 0 11319687 1500
2089 1200 1000 8 0 9196543 1200
2152 1100 900 16 0 2288147 1500
2152 1100 1000 16 0 1345336 1500
2152 1100 900 32 0 8229156 1500
2152 1150 800 8 0 14130702 1200
2152 1150 1000 16 0 8634861 1500
2215 1100 800 16 0 4098083 1500
2215 1100 900 16 0 3335256 1500
2215 1100 900 32 0 1740144 1500
2215 1100 1000 32 0 4067207 1800
2404 1100 1000 32 0 212372 1800
2494 1100 900 32 0 2407763 1800
2494 1100 1000 32 0 1273803 1800
2494 1150 1000 32 0 2870605 1800
2584 1150 900 32 0 151547 1800
2944 1250 1000 32 0 899257 1800
3034 1250 1000 32 0 1077916 1800
3124 1250 1000 64 0 1269804 2100
3124 1300 1000 32 0 1022529 1800
3214 1250 900 32 0 1923906 1800
3214 1250 1000 64 0 652525 2100
3214 1300 900 32 0 620361 1800
3214 1300 1000 32 0 339221 1800
3214 1300 1000 64 0 605339 2100
3304 1200 900 64 0 528012 2100
3304 1250 900 64 0 2130109 2100
3304 1250 1000 64 0 565126 2100
3304 1300 900 32 0 70362 1800
3394 1250 900 64 0 325709 2100
3574 1300 900 64 0 101305 2100
3664 1300 900 64 0 290651 2100
"""

if __name__=="__main__":
    main()
