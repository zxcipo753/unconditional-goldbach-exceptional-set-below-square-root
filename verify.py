#!/usr/bin/env python3
"""Offline verifier for the finite parts of main.tex. Python 3.9+, standard library.
No computed zero data, floating-point comparisons or network access.
By default no external files are needed. With --check-release main.tex,
also compare the two source files and check the printed numerical summaries.
Values in the certificate are integers. See parse() for the field order.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute")

S = 10**42
C = 10**9
A40=Q(20,9)
A42=Q(200,87)
A=A40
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
def upper_target(t,a):
    return expq(-a.numerator*t,1000*a.denominator)[1]

def target(t):
    return upper_target(t,A)

# Old detectors used only in the comparison at 4.2+.
XZ=(Q(1,3),Q(29,1000),Q(84,1000),Q(54,1000))
XV=(0,Q(1,36),Q(1,12),Q(1,18))

@cache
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

def pos(x):
    return max(0,x)

@lru_cache(200000)
def loc(x,h,t):
    if t-h>9*x:
        return 0
    return pos(6*J(x,t-h)[0]-S)**2*S//(6*J(x,-h)[1])**2

@cache
def shifted_exp(x,t):
    return ex(-x*Q(t,1000))

@cache
def strong_det(spec,t,h):
    # t and h are in thousandths. h rounds the guaranteed minimum down.
    if h==0:return det(spec,t)
    r,z,k,c=params(spec)
    assert 0<h<=t
    def B(v):
        a=shifted_exp(v,t)[0]
        e=shifted_exp(v,2*(t+h))
        # Integer upper bound on B_v^h(t) times S.
        first=up((S-e[0])*1000,6)
        second=up((S-a)*10**6,t)
        third=(a-e[1])*10**6//(t+2*h)
        return up(first+second-third,t+h)
    br,bz=B(r),B(z)
    assert min(br,bz)>0
    den=up(c.numerator*(isqrt(br*bz)+1),c.denominator)
    return shifted_exp(k,t)[0]*S//den

# New cutoffs. The six slopes are in units of 1/(100y).
# Each row gives b, x, y, m, slope numerators and the energy cap.
def energy(x,y,m,slopes):
    # The average of the squared slopes is monotone on each subcell.
    c=Q(1,3)+x
    assert c>=y>0 and m>0 and sum(slopes)==600 and len(slopes)==6
    nodes=1200
    def avg(i):
        if i==0:return Q(slopes[0]**2,10000)
        if i==nodes:return Q(slopes[-1]**2,10000)
        a=max(0,i-nodes//2)
        b=min(i,nodes//2)
        z=sum(p*p*max(0,min(b,(j+1)*100)-max(a,j*100)) for j,p in enumerate(slopes))
        return Q(z,10000*(b-a))
    # Integrate on [0,y], [y,c], [c,c+y].
    total=0
    for i in range(nodes):
        t=y*Q(i,600)
        if i>=600:t+=c-y
        u=t+y/600
        r=max(avg(i),avg(i+1))
        total+=r*(ex(m*(u-c-y))[1]-ex(m*(t-c-y))[0])
    total+=avg(600)*(ex(-m*y)[1]-ex(-m*c)[0])
    return total/(m*y*y*S)

# In each detector the cap includes division by y^2, before division by x.
def detector_spec(b,x,y,m,slopes,cap):
    x,y,m,cap=map(Q,(x,y,m,cap))
    c=Q(1,3)+x
    E=energy(x,y,m,slopes)
    assert 0<E<=cap
    k=2*(b+2*x+c+y)
    return (c,y,k,int(1000*m),cap/x),E

NZ,EZ=detector_spec(Q(1,3),'.037','.176','3.5',(120,133,123,103,78,43),'6.767')
NV,EV=detector_spec(0,'.018','.084','4.5',(119,123,115,102,85,56),'25.129')

def source(v,x):
    return sexp(v.numerator,v.denominator,x)
@cache
def sexp(n,d,x):
    if type(x) is int:
        return expq(-n*x,1000*d)
    return ex(-Q(n,d)*Q(x,1000))

def rect_B(v,w,h):
    return r_B(v.numerator,v.denominator,w,h)
@lru_cache(300000)
def r_B(n,d,w,h):
    v=Q(n,d)
    # w = t - 1000m, possibly negative. Arguments are in thousandths.
    def interval(x):
        if x==0:return floorq(v*S),ceilq(v*S)
        p,q=source(v,x)
        lo,hi=(S-q)*1000,(S-p)*1000
        if x<0:lo,hi=hi,lo
        return lo//x,up(hi,x)
    a=w+h
    ll,hh=interval(2*a)
    if a:
        dl,dh=interval(w)
        gl,gh=interval(w+2*h)
        l,r=source(v,w)
        lo=dl-up(r*gh,S)
        hi=dh-l*gl//S
        if a<0:lo,hi=hi,lo
        return ll//3+1000*lo//a,up(hh,3)+up(1000*hi,a)
    if not h:
        return floorq(S*(v/3+v*v)),ceilq(S*(v/3+v*v))
    l,r=source(v,-h)
    w0=1+v*Q(h,1000)
    return (ll//3+floorq(2*10**6*(l-S*w0)/(h*h)),
            up(hh,3)+ceilq(2*10**6*(r-S*w0)/(h*h)))

@lru_cache(300000)
def new_det(sid,t,h):
    spec=NZ if sid==1 else NV
    assert 0<=h<=t
    c,y,k,m,cost=spec
    p,q=rect_B(c,t-m,h)
    r,s=rect_B(y,t-m,h)
    assert 0<p<=q and 0<r<=s
    den=up(cost.numerator*(1+isqrt(q*s)),cost.denominator)
    return source(k,t)[0]*S//den

@cache
def penalty_unit(y,u):
    # 0<u=s-lambda. A single rational choice of b suffices.
    assert u>0
    v=Q(u,y)
    root=isqrt(floorq(10**16*(8+v*v)))
    b=2*v/(v+Q(root+1,10**8))
    assert 0<b<1
    c=ex(v*v/(4*b))[1]
    den=isqrt(floorq(S*S*(1-b)))
    discount=up(J(y,0)[1]*(c-den),2*den)
    return min(discount,J(y,-u)[1]-J(y,0)[0])


# Each penalty line has the lower bound on the minimum, quotient shift,
# y, auxiliary width pair, multiplier and historical bound (unused).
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
        return (1 if kind=='R' else 2)*penalty_unit(y,s-a)
    base=max(i for i in (100,250,400,550) if i<=a)
    x0,y0,m0,v=PEN[base,s,y]
    return validate_penalty(base,s,y,x0,y0,m0,v)

@cache
def validate_penalty(a,s,y,x0,y0,m0,val):
    assert a<s and (s-a)%5==0 and val>=0
    v=Test(('H',a,a,a,a),(a,x0,y0,m0,0,1,a))
    maximum=0
    for t in range(a,s,5):
        charge=v.first(t+5)
        assert charge>0,(a,s,y,t)
        maximum=max(maximum,up(S*penalty_unit(y,s-t),charge))
    return maximum

class Test:
    def __init__(self,head,row):
        kind,a,b,t0,t1,*_=head
        h,x,y,m,mark,w,s=row
        self.h,self.x,self.w,self.mark=h,x,w,mark
        self.I=integral(h,x,y,m,s)
        self.D=J(y,-s)[1]+m*(J(x,-h)[1]-166*S//1000)+penalty(s,y,a,t0,kind)
        assert self.D>=J(x,0)[1] and 3*self.D>=S and w>0
        self.d=6*self.D-S
        self.B=self.I*self.d
        self.C2=6*self.I*S
        self.memo={}
        self.offset=0
        if mark:
            assert mark=={'A':2,'R':1,'T':3}[kind]
            assert h<=t1
            if kind=='T' and h>a:
                assert h<=a+900 and x>=1100 and x%50==0 and self.adjustable(a)
            mult=1+(1+Q(S,self.d))**2 if mark==3 else Q(mark)
            r=self.resp(b)-(up(6*203*S*(h-a),10**6) if kind=='T' else 0)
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
    def adjustable(self,l):
        return self.d>=5*S and 6*J(self.x,l-self.h)[1]-S<=self.d
    def tilted(self,t,l,z,r0):
        # z/512 belongs to [0,1.5].
        loss=up(21*S*(self.h-l)*z,10000*512)
        if r0 is not None:
            return self.extra(t,r0,loss)
        return self.first(t,loss)
    def first(self,t,loss=0):
        return pos(pos(self.resp(t)-self.offset-loss)**2-self.C2)*S//(6*self.B)
    def extra(self,t,r0,loss=0):
        value=self.d*(self.resp(t)-loss)+S*r0-(self.d+S)*self.offset
        if value<=0:
            return 0
        num=value*value-self.cut
        return num*S//self.den if num>0 else 0

@lru_cache(200000)
def late_tail(t,base,left):
    # The three jumps are right-continuous. Use a gate only if the WHOLE cell qualifies.
    val=(18*new_det(0,t,base)+12*loc(2100,4000,t)//11)
    for x,h,w,b in [(2300,4000,37,4),(2650,5500,23,7),(3200,6800,10,20)]:
        if left>=h:val+=w*loc(x,h,t)//b
    return val//100

def local_weight(kind,a,l,r,n):
    base=(l//100)*100
    if kind in ('A','B'):
        width=850 if kind=='A' and l<430 else 1020
        D=J(width,-a)[1]
        z0=6*J(width,r-a)[0]-S
        B=18*D*D
        c2=3*D*S
        assert z0>0 and B+c2>z0*z0>c2
        off=up(z0*c2,B+c2)
        den=B-B*z0*z0//(B+c2)
        assert den>0
        sub=up(S*c2,B+c2)
        def fresh(t):
            if t-a>9*width:return 0
            z=6*J(width,t-a)[0]-S
            return pos(pos(z-off)**2*S//den-sub)
    if kind in ('R','T','A'):
        if kind=='R' and l<150:
            x,g=1200,500 if l<90 else 170
            h,mul=l,1000
        else:
            assert 150<=l<650
            x,g=1700 if l<440 else 1850,{'T':75,'R':34,'A':40}[kind]
            h,mul=l+1000,966
        high=(230 if l<350 else 100) if kind=='A' else 0
        unused=S-n*(mul*loc(x,h,r)//1000)
        assert unused>0
        def ell(t,z=0,mark=False,left=0):
            main=(1000-g-high)*mul*loc(x,h,t)*S//(1000*unused)
            return (main+g*late_tail(t,base,left)+(high*fresh(t) if high else 0))//1000
    elif not n:
        g=80
        def ell(t,z=0,mark=False,left=0):
            return (920*loc(2900,l,t)+80*late_tail(t,base,left))//1000
    elif n==2:
        assert 550<=l<850
        g=27
        def ell(t,z=0,mark=False,left=0):
            return (973*966*loc(1850,l+1000,t)//1000+27*late_tail(t,base,left))//1000
    else:
        assert n==1 and 550<=l<4100
        g=24 if l<1200 else 32 if l<1900 else 45 if l<2700 else 60
        x=1800 if r<=805 else min(2750,1800+50*((l-750)//100)) if l<2800 else 2800
        assert r<=805 or l>=750
        h=l+(450 if l<1550 else 250)
        rho=40 if l<1550 else 28 if l<2800 else 55
        high=140 if kind=='B' else 0
        if high:g=25
        d=6*J(x,-h)[1]
        rr=6*J(x,l-h)[0]-S
        assert rr>0
        def ell(t,z=0,mark=False,left=0):
            v=pos(6*J(x,t-h)[0]-S) if t-h<=9*x else 0
            main=(1000-g-high)*961*v*(512*rho*v+35*z*rr)*S//(512*rho*1000*d*d)
            return (main+g*late_tail(t,base,left)+(high*fresh(t) if high and not mark else 0))//1000
    return ell,g

nchecks=nbins=nrect=0
def check_case(head,rows):
    global nchecks,nbins,A
    kind,a,b,t0,t1,step,gap,allow,w,z=head[:10]
    A=A40 if kind=='R' and a<170 else A42
    assert min(allow,w,z)>=0 and 0<step<=50 and gap>0 and w+z>0
    assert t0<=t1<=4000 and a<=t0 and a<=b
    cost=allow+w+z+sum(row[5] for row in rows)
    assert cost<999950000 and (kind!='H' or not allow)
    tests=[Test(head,t) for t in rows]
    def band(mode,l,r,n,start):
        global nchecks,nbins
        nbins+=1
        ell,v=local_weight(mode,a,l,r,n)
        assert 0<l<=r and l<=start<=4100 and n in (0,1,2)
        assert w==0 and z>0
        base=l//100*100
        p=n*target(l)
        leader=mode in ('A','T','R')
        H=0 if not leader else allow*S//(2 if mode=='A' else 1)
        H+=n*z*new_det(1,r,base)
        terms=[]
        tilted=[]
        for j in tests:
            active=l<j.h<=l+900 and j.x>=1100
            if active:assert j.x<=1300 and j.x%50==0
            if j.h<=l:
                if n and not (j.mark and leader):
                    H+=j.w*j.first(r)
                    if n==2:H+=j.w*j.extra(r,j.resp(r))
                terms.append((4100,j,j.resp(r) if n else None,0))
            elif (leader or not active) and n==1 and j.h<=start:
                if not (j.mark and leader):H+=j.w*j.first(r)
                if active and j.adjustable(l):
                    loss=up(6*203*S*(j.h-l),10**6)
                    terms.append((4100,j,j.resp(r),loss))
            elif active and n==2 and j.h<=start and j.adjustable(l) and not (leader and j.mark):
                loss=up(6*203*S*(j.h-l),10**6)
                H+=j.w*(j.first(r,loss)+j.extra(r,j.resp(r)-loss,loss))
            elif not leader and active and n==1:
                gap=j.h<=start
                if gap:H+=j.w*j.first(r)
                r0=j.resp(r)-(0 if gap else up(315*S*(j.h-start),100000)) if j.adjustable(l) else None
                tilted.append((j,r0,gap))
        def cap(top,j,r0,loss):
            if r0 is not None:
                while top>=start+250 and not j.extra(top-250,r0,loss):
                    top-=250
            return top,j,r0,loss
        terms=[cap(*p0) for p0 in terms]

        terms.sort(key=lambda part:-part[0])
        if tilted:
            # Polygon below the charge on the mark. Tangents at midpoints.
            def polygons(parts):
                m=768//parts
                out=[]
                for i in range(parts):
                    z1=i*m;z2=z1+m
                    a1=a2=H
                    for j,r0,gap in tilted:
                        if gap:continue
                        d=up(21*S*(j.h-l),10000*512)
                        W=j.resp(r)-j.offset
                        y=W-d*(z1+z2)//2
                        if y<=0 or y*y<=j.C2:continue
                        c=y*y-j.C2
                        a1+=j.w*((c+y*d*m)*S//(6*j.B))
                        a2+=j.w*((c-y*d*m)*S//(6*j.B))
                    if i:out[-1]=min(out[-1],a1)
                    else:out.append(a1)
                    out.append(a2)
                return [(S-ell(r,i*m,True,l),h//C) for i,h in enumerate(out)]
            marks=polygons(48 if 90<=a<190 else 16)
        else:
            marks=[(S if leader else S-n*ell(r,0,True,l),H//C)]
        assert all(0<u<=S and S*h>=p*p for u,h in marks),(head,l,'base')
        # Delete vertices dominated in both coordinates.
        marks=[(u,h) for i,(u,h) in enumerate(marks)
               if all(h<h0 for u0,h0 in marks[:i])]
        def good(t1,t2,tail=False):
            global nchecks
            nchecks+=1
            gate=0 if t1<4000 else 4000 if t1<5500 else 5500 if t1<6800 else 6800
            e0=ell(t2,left=gate) if not tail else v*18*new_det(0,t2,base)//100000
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
            x=z*new_det(1,t2,base)
            for top,j,r0,loss in terms:
                if t2>top:break
                x+=j.w*(j.first(t2) if r0 is None else j.extra(t2,r0,loss))
            if not tilted or t2>4100:return corners(e0,x//C)
            if corners(e0,x//C):return True
            # Remainder loss in units of 1/512. Use the exact convex surrogate
            # with outward-rounded response slopes. Add its supporting lines.
            lines=[]
            for j,r0,gap in tilted:
                c=up(21*S*(j.h-l),10000*512)
                b=j.resp(t2)-j.offset
                if r0 is None:
                    m,cut,den=b,j.C2,6*j.B
                else:
                    m,cut,den=j.d*b+S*(r0-j.offset),j.cut,j.den
                    c*=j.d
                if m>0 and m*m>cut:
                    lines.append((m,cut,den,c,j.w*S))
            def tangent(z3):
                val=x
                slope=0
                for b,cut,den,c,w0 in lines:
                    y=b-z3*c
                    if y>0 and y*y>cut:
                        val+=(y*y-cut)*w0//den
                        slope+=up(2*c*y*w0,den)
                return val,slope
            val,sl=tangent(0)
            if not corners(e0,val//C):return False
            e1=ell(t2,768,left=gate)
            if corners(e1,(val-sl*768)//C):return True
            def testz(i,u,e,later):
                mid=(i+u)//2
                if mid==i:return False
                a,b=tangent(mid)
                if corners(e,(a+max(0,b-len(lines))*(mid-i))//C) and corners(later,(a-b*(u-mid))//C):
                    return True
                em=ell(t2,mid,left=gate)
                if not corners(em,a//C):return False
                return testz(i,mid,e,em) and testz(mid,u,em,later)
            return testz(0,768,e0,e1)
        def cover(i,j):
            if good(i,j):return
            if j-i==1:
                for k in range(8):
                    if not good(i+Q(k,8),i+Q(k+1,8)):
                        raise AssertionError(('interval',head,mode,l,r,start,i,j,k))
                return
            mid=(i+j)//2
            cover(i,mid)
            cover(mid,j)
        at=start
        for right in [4000,4100,5500,6800,14000]:
            if right>at:
                cover(at,right)
                at=right
        assert good(14000,14000,True),(head,l,'tail')
    if kind!='H':
        band(kind,a,b,2 if kind=='T' else 1,t1)
    for l in range(t0,4100,step):
        r=min(l+step,4100)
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
        if kind!='R' or not reverse(a,b,r,True):
            band('',l,r,2,secondary(r))
        if kind!='R' or not reverse(a,b,r):
            band('B',l,r,1,opposite_floor(a,l,r))
    band('',4100,4100,0,4100)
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
        if r<=b:
            lo,hi=r,2400
            v=[d,c,100,c,d]
            den=sum(z*z for z in v)
            p,q,z,k=[2*sum(m*n for m,n in zip(v,v[i:])) for i in range(1,5)]
            while hi-lo>1:
                mid=(hi+lo)//2
                if 6*(den*J(x,-r)[1]-p*J(x,0)[0]-den*J(x,mid-r)[0])+(den+p+q+z+k)*S<0:
                    lo=mid
                else:hi=mid
            return poly('T',True,r,lo,x,c,d)
    raise AssertionError(r)

def reverse(a,b,r,same=False):
    for x in range(800,1151,50):
        j=J(x,r-a)[0]
        d=J(x,-a)[1]
        w=J(x,b-a)[0]
        for c in (45,50,55,60,65):
            den=10000+2*c*c
            p,q=400*c,2*c*c
            if q*d<p*j and 6*den*d+(den+2*p+(2-same)*q)*S<6*(p*j+den*w):return True
    return False

@cache
def opposite_floor(a,l,r):
    lo=l
    for x in range(950,1201,50):
        j=J(x,r-a)[0]
        D=J(x,-a)[1]
        for c in (45,50,55,60):
            den=10000+2*c*c
            p,q=400*c,2*c*c
            if p*D>=2*den*j or q*D>=p*j:continue
            lhs=12*(den*D-p*j)+(2*den+3*p+4*q)*S
            hi=1301
            while hi-lo>1:
                m=(hi+lo)//2
                if lhs<12*den*J(x,m-a)[0]:lo=m
                else:hi=m
    return lo

def coverage(data):
    first_floor(286,635,[214,503,634,503,214],False)
    first_floor(448,910,[149,391,570,570,391,149],True)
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
    assert A==A40
    assert expq(921,100)[1]<10000*S
    for r,g,m in [(Q('1.035'),Q('.94'),1),(Q('.73'),Q('1.3'),2)]:
        L=Q('9.21')
        assert r*g<1
        assert m*ex(-(1-r*g)*L)[1]/(g*L)**2+Q((4-m)*S,6)<r*S/2
    v,z=NV[2],NZ[2]
    assert Q('1.3')*(A-v)>1 and Q('.94')*(2*A-v-z)>1
    assert 11970<=1300*L and 8650<=940*L
    y=Q(target(11970),new_det(0,11970,0))
    d=Q(target(8650)**2,new_det(0,8650,8650)*new_det(1,8650,8650))
    assert 2*A*A/10000+(2*y+d)*Q(expq(921,100)[1],S)<2*A-1
    a=1
    for b in [2,3,4,6,8,11,15,21,26,30,36,42,48,54,60,68,76,84,90,98,106,113,120,126,132,138,144,150]:
        def floor(x,m):
            l,r=0,12000
            while r>l+1:
                t=(r+l)//2
                d=J(x,-t)[1]-10*J(10*x,b-10*t)[0]
                if 6*(1+m)*d+(3-m)*S<6*J(x,0)[0]:l=t
                else:r=t
            return l
        t=floor(1510,0)
        h=floor(2300,1)
        assert h>=t>=3000 and h>=5500 and b<=500
        repulsion(1510,t,b,0)
        repulsion(2300,h,b,1)
        def ratio(i,j,pair):
            v=new_det(0,j,t) if pair else new_det(0,j,0)
            if pair:
                l=loc(3500,t,j) if i<j else 0
                return Q(100*target(i)**2,new_det(1,j,t)*(33*v+67*l))
            x,s,g=(3700,7000,80) if h>=7000 else (3250,5500,40)
            l=loc(x,s,j) if i<j else 0
            return Q(600*target(i),6*g*v+(100-g)*l)
        def bound(h,pair):
            peak=max([ratio(i,i+10,pair) for i in range(h,14000,10)]
                     +[ratio(14000,14000,pair)])
            detonly=Q(target(h),new_det(0,h,h) if pair else new_det(0,h,0))
            if pair:detonly*=Q(target(h),new_det(1,h,h))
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
    # Envelope for the contribution of earlier zeros on a tested character.
    K0=[0]*K
    for x in range(1100,1301,50):
        B=tr(x,0)
        assert J(x,-900)[1]<2*B[0]
        old=[0]*K
        for u in range(50,901,50):
            R=up(3*J(x,-u)[1],5)
            tab=tr(x,-u)
            P=[up(R*(f+S//10**7),B[0])+S//10**7-g for f,g in zip(B,tab)]
            for i in range(K):
                e=err(x,-u,i)
                vb=up(R*err(x,0,i),B[0])+e
                val=max(P[i],P[i+1])+up(vb,8*M*M)
                now=pos(up(1000*val,u))
                more=up(e,2*M) if u==50 else up(1000*e,8*M*M*(u-50))
                K0[i]=max(K0[i],max(now,old[i])+more)
                old[i]=now
    for i,z in enumerate(K0):
        assert 1000*z<=203*S,(i,z/S)
        for p in (Q('5.55'),Q(9)):
            assert z*(p+Q(i+1,M)**2/p)*(Q(1,6)+Q(1,5)-Q(5,46))<=Q('.525')*S,(i,z/S)
    assert 1+24*Q('1.3')**2*40**2/Q('39.1')**4+1600*Q(ex(-Q(400)/Q('1.3')**2)[1],S)<Q('1.04')
    assert Q('1.04')*(9*Q(1,1600)+Q(1)/Q('5.55'))*(Q(1,6)+Q(1,5)-Q(5,46))<Q('.525')
    assert Q('1.04')/1600<Q('.203')
    cells=0
    def verify_range(x,left,right,shift,c,mul,loss):
        nonlocal cells
        # G(t) = F(t) - (c/100) exp(-x² t²-8t), F has tilt l+shift.
        assert left%50==right%50==shift%50==0 and c==60
        top=900-shift if loss else 0
        R=J(x,-shift)[1]-S//6
        ulist=list(range(-shift,top+1,50))
        g=tr(x,8000)
        for a in range(left,right,50):
            cells+=1
            l=a+shift
            d=J(x,-l)[0]-up(c*J(x,8000)[1],100)
            D=J(x,-l-50)[1]-c*J(x,8000)[0]//100
            assert 0<d<=D and 6*J(x,top)[0]>S
            for b in range(l,l+50):
                j0=J(x,-b)[1]
                f=j0
                for n in range(1,25):
                    t=8000*n+(n-1)*b
                    j=J(x,t)[1] if t<=9*x else up(1000*S,t)
                    f+=up(j*c**n,100**n)
                f+=up(S*c**25,100**24*(100-c))
                assert mul*f*(j0-c*J(x,8000)[0]//100)<=1000*J(x,-b)[0]**2,(x,b,'factor')
            g1,g2=tr(x,-l),tr(x,-l-50)
            for i in range(K):
                e=err(x,-l-50,i)
                o=max(g1[i],g1[i+1],g2[i],g2[i+1])-c*min(g[i],g[i+1])//100+up(2*e+err(x,8000,i),8*M*M)+S//10**6
                A0=up(S*o,d if o>0 else D)
                mn=10*S
                for u in ulist:
                    H=tr(x,u)
                    U=J(x,u)[1]-S//6 if A0>=0 else J(x,u)[0]-up(S,6)
                    mn=min(mn,2*min(H[i],H[i+1])-up(U*A0,S))
                low=mn-up(4*err(x,-shift,i)+up(abs(A0)*arm(x,-shift),S),8*M*M)-S//10**6
                assert (loss or 1)*low*S>=100*K0[i]*R*bool(loss),(x,l,i,'kernel')
            X=Q(x,1000)
            p,q=Q(l,1000),Q(l+50,1000)
            tail=p/(1+(q/40)**2)+Q(8*c,100)/(1+Q(8,40)**2)-24*X*X*(q*40**2/(40-q)**4+Q(8*c,100*1600))
            tail-=Q(1600*J(x,0)[1]*ex(-Q(400)/(X*X))[1],S*S)
            z=Q(shift,1000)
            debit=2*z*(1+24*X*X*40**2/(40-z)**4)
            assert (J(x,top)[0]-up(S,6))*tail*S >= (Q(104,loss or 1)*R*bool(loss)+debit*S)*D,(x,l,'tail')
    verify_range(1700,150,450,1000,60,966,0)
    verify_range(1850,400,850,1000,60,966,0)
    for x in range(1800,2751,50):
        base=750+(x-1800)*2
        l=550 if x==1800 else base
        r=base+100 if x<2750 else 2800
        verify_range(x,l,r,450 if l<1550 else 250,60,961,40 if l<1550 else 28)
    verify_range(2800,2800,4100,250,60,961,55)
    print('Gaussian shift and frequency checks passed in',cells,'local ranges.',flush=True)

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
    # Audit the historical R6 comparison mixture separately.
    budget=Q(440,9)
    assert Q(110+50*11,1100)+Q(9,1100)*budget==1
    uniform(2350,5000,lambda l:(209*loc(1100,0,l)+loc(2100,4000,l))//220,budget,Q(43,10))
    for x,h in ((3250,5500),(3700,7000)):
        uniform(x,h,lambda l:S,6,Q(1),True)
    print('Four local shift estimates and their infinite tails passed.',flush=True)

def tail_norms():
    # The earlier mass uses the preceding restricted rows, including their cutoffs.
    rows=[]
    for x,h,weights,loss,budget in ((2300,4000,[100],90,4),
                                   (2650,5500,[70,30],150,7),
                                   (3200,6800,[45,30,25],320,20)):
        assert sum(weights)==100 and (100+loss)**2<=10000*budget
        D=J(x,-h)[0]
        for j in range(0,h,50):
            s=h-j
            T=tr(x,-s)
            U=tr(x,50-s)
            q=weights[0]*loc(1250,0,j+50)
            for w,(xx,hh,b) in zip(weights[1:],rows):
                if j>=hh:q+=w*loc(xx,hh,j+50)//b
            q//=100
            assert q>0
            # upper row and column masses, with the self term removed
            R=(Q(1,6)+Q(1,8)-Q(1000,h+14000))*(Q(1,3)-Q(1000,j+6050))
            a,b=j+8000,h+6000
            common=R.numerator*10000*S
            den=R.denominator*10**6*a*b*D**2*loss**2*q
            def check(v,g):
                assert g*g*common*((a+50)*a+v*v)*((b+6000)*b+v*v)<=den,(x,h,j,v)
            for i in range(K):
                g=pos(-min(T[i],T[i+1],U[i],U[i+1])+up(2*err(x,-s,i),8*M*M)+S//10**6)
                check((i+1)*50,g)
            check(40000,up(2000*s*S,(40000-s)**2))
        rows.append((x,h,budget))
    print('Three restricted local shifts and both frequency tails passed.',flush=True)

def scales():
    assert NZ[2]==Q(2861,1500) and NV[2]==Q(707,750)
    for c,y,k,m,cost in (NZ,NV):
        assert c+y<=k<A40
    assert 2*A40>NZ[2]+NV[2] and A40<A42
    assert 18+12+37+23+10==100
    # Taylor propagation and rounding allowances from section 8.4.
    assert M==20 and K==800 and 8**2+40**2<=41**2
    h=Q(1,M)
    assert (h*41+h*h)/(2*Q('1.1')**2)<1
    assert Q('41.25')/(4*Q('1.1')**2)<9
    assert h**13*Q(ex(Q('2.42'))[1],S)*64*720/6227020800<Q('1e-20')
    assert Q(expq(9,1)[1],S)*(2*h)**13/(1-2*h)<Q('1e-8')
    # (1+e)^K <= 1/(1-Ke) for Ke<1, by Bernoulli's inequality.
    assert (Q('1e-8')+K*(Q('1e-20')+Q(156,S)))/(1-K*Q('1e-8'))<Q('1e-7')
    assert Q(25,4)+2<9
    assert 2*Q(130,100)**2<Q(4) and 4*Q(130,100)**2<Q(7)
    assert 2*J(900,0)[0]>J(900,-650)[1]
    assert expq(272,100)[1]<16*S
    # The removed term in the sieve weight has mass greater than .166.
    e=Q(expq(1,1)[0],S)
    small=(e-1)/(3*(e+1))
    assert Q(19,120)+small/20>Q('.166')
    assert 6*small/20>Q('.04') and expq(1,1)[1]<3*S
    assert Q(1,3)**2*Q('1.30')**2<1 and 4*Q('1.30')**2<9
    assert Q(ex(-Q(36)/(4*Q('1.3')**2))[1],S)<Q('.04')*9/45
    # Sparse rows in the fixed-modulus density bound.
    k=Q('2.48')
    assert 3/(1+Q('.21'))<k and 1<k*(Q('.5')-Q('.01'))
    y=Q('1.24')
    assert Q('.87')/2+Q(1,24)<Q('.477')
    for m,d,a1,a2,a3,a4 in (
        ('.65','0','-3/50','-263/500','-144/325','0'),
        ('.65','.11','457/3750','49/2500','492/8125','341/1250'),
        ('.87','.11','1007/3750','49/2500','492/8125','341/1250'),
        ('.87','.21','1627/3750','1289/2500','324/625','651/1250')):
        m,d=Q(m),Q(d)
        v=y*(d-Q(1,2))
        a=[(1+2*m+4*v)/3,1+2*Q('.477')+4*v,48*(Q('.5')+v)/13,k*d]
        assert a==list(map(Q,(a1,a2,a3,a4)))
        assert max(a[:3])<=a[3]==2*y*d and m*(1-2*d)>=Q('.5046')>Q('.5')
    # Moving families. The height is charged once on quotients.
    cap=Q('.602')
    lam0=Q('.001')
    rows=[('.610','1.220','3.7','.01'),('.310','.606','1.86','.602'),
          ('.154','.305','.94','.00001'),('.154','.002','.33','.00001')]
    for u,v,c,t in rows:
        assert 2*(Q(u)+Q(v)+8*lam0)<Q(c) and Q(v)>Q(t)
    for m,r in [(Q('.610'),2*cap+Q('.01')),(Q('1.220'),4*cap+Q('.01')),
                (Q('.310'),cap),(Q('.606'),2*cap)]:
        assert m>(Q('.5')+Q('.0001'))*r+Q('.0003')+Q('1e-5')
    for r,z in [(cap,Q('.154')),(2*cap,Q('.305')),(Q('.0001'),Q('.002'))]:
        g=(z-r/4)/4
        eps=min(Q('.005'),g/r)
        assert g>0 and z-g>max(z/2,r*(Q(1,4)+eps))
    b=Q('1e-7')
    d,a,e,w=map(Q,('.801','.1997','.40','.0003'))
    assert k*d==Q('1.98648') and k*d+d*Q('.0005')+Q('.0015')<2
    assert 1-a+Q('.0007')==d and d-(1-a)-w>=w
    assert a<Q('.31')<2*a==Q('.3994')<Q('.3995')<e
    assert e-Q('.3995')>w
    nu,lam,h=Q('1e-8'),Q('.0001'),Q('.000001')
    assert 2*lam<Q('.001')<Q('.0015')
    assert 2*Q('1.86')*h+12*nu<lam
    assert (2-Q('1.86'))*h>Q('.12')*h==12*nu
    assert 2*Q('.69')-e+2*nu*b<1-w
    assert cap+e>1+Q('2e-6')+2*nu*b+w
    assert cap+4*Q('.005')+Q('.0002')+Q('2e-6')<Q('.63')
    assert Q('1.86')*b<Q('1e-6') and (k*d+d*Q('.0005'))*b<Q('1e-6')
    assert cap+Q('.005')+Q('.0001')<Q('.75')
    assert a>w+Q('.0001')+Q('.005')+Q('2e-6')
    assert Q('.005')/4>Q('2e-6') and w>12*nu*b and lam>12*nu
    assert 2*Q('1.86')+Q('.6')<20*Q('.45')
    assert Q('.94')+Q('.33')<2 and 1-Q('.33')>Q('.6')
    assert Q('.622')*Q('1.58')<1 and 4*cap/8<Q('.612')/2
    assert Q('.67')*Q('1.58')>1 and Q('.73')*Q('1.58')>1
    for s,a in [(Q('.58'),A42),(Q('.60'),A40)]:
        assert Q('.75')*s>Q('.2') and s<cap and 3*s*a==4 and 1-s>=e
    print('k=2.48, density, Fourier and real-zero exponent checks passed.',flush=True)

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

def batch(items):
    global nbins,nchecks,nrect
    nchecks=nbins=nrect=0
    costs=[check_case(*row) for row in items]
    return max(costs),nbins,nchecks,nrect

def compare_detectors():
    # R6 at the right of 4.2. Keep its local weight fixed throughout.
    t=4200
    u=Q(t,1000)
    def upper_raised(spec):
        r,z,k,c=params(spec)
        def lower_B(v):
            a=ex(-v*u)[1]
            e=ex(-4*v*u)
            return ((S-e[1])/Q(6)+(S-a)/u-(a-e[0])/(3*u))/(2*u)
        root=isqrt(floorq(lower_B(r)*lower_B(z)))
        assert root>0
        return ex(-k*u)[1]/(c*root)
    def upper_local(x,h):
        return Q(pos(6*J(x,t-h)[1]-S),6*J(x,-h)[0])**2
    L=Q('.92')*upper_local(2750,t)+Q('.08')*(Q('.10')*upper_raised(XV)
        +Q(1,22)*upper_local(2100,4000)+Q(9,1100)*upper_local(2350,5000))
    loL=Q(92*loc(2750,t,t),100*S)+Q(8,100*S)*(Q(strong_det(XV,t,t),10)
        +Q(loc(2100,4000,t),22)+Q(9*loc(2350,5000,t),1100))
    c,y,k,m,cost=NZ
    a,b=rect_B(c,t-m,t)
    d,e=rect_B(y,t-m,t)
    top=source(k,t)[1]/(cost*isqrt(a*d))
    bottom=Q(new_det(1,t,t),S)
    assert L>=loL>0 and top>=bottom>0
    z=Q(23164159,C)
    endpoints=[]
    for label,l,r in [('R6',Q(strong_det(XZ,t,t),S),upper_raised(XZ)),
                      ('Averaged',bottom,top)]:
        lo=Q(ex(-2*A40*u)[0],S)/(L*z*r)
        hi=Q(ex(-2*A40*u)[1],S)/(loL*z*l)
        i=floorq(lo*10**6)
        assert Q(i,10**6) < lo
        assert 0<lo<=hi<Q(i+1,10**6)
        assert i==(1982024 if label=='R6' else 506835)
        endpoints.append((Q(i,10**6),Q(i+1,10**6)))
        print(label,'at 4.2+ with A=20/9, ratio between',i,'and',i+1,'millionths.',flush=True)
    assert bottom>Q('3.9')*upper_raised(XZ)
    return endpoints

def tail40(base,z):
    # Uniform unmarked packets. The global charge is z/C times Z.
    l,g=local_weight('',0,base,base,0)
    count=0
    for i in range(base,14000,1):
        t=i+1
        e=l(t,0,False,i)
        assert C*upper_target(i,A40)**2 <= e*z*new_det(1,t,base),(i,z)
        count+=1
    e=g*18*new_det(0,14000,base)//100000
    assert C*upper_target(14000,A40)**2 <= e*z*new_det(1,14000,base)
    print('A=20/9, minima at least',base,'thousandths, z =',z,'billionths,',
          count,'cells plus the infinite tail passed.',flush=True)

def gap(data,kind,l,t,expected):
    # Fixed rational witness for reusing a record unchanged at a smaller A.
    head,rows=next(item for item in data if item[0][:2]==(kind,l))
    kind,l,r,a,start,step,gap,allow,w,z=head[:10]
    assert start<=t<=4100 and kind in ('A','R') and not w
    ell,u=local_weight(kind,l,l,r,1)
    H=allow*S//(2 if kind=='A' else 1)
    G=z*new_det(1,t,l//100*100)
    H+=z*new_det(1,r,l//100*100)
    for row in rows:
        j=Test(head,row)
        active=l<j.h<=l+900 and j.x>=1100
        if j.h<=l:
            if not j.mark:H+=j.w*j.first(r)
            G+=j.w*j.extra(t,j.resp(r))
        elif j.h<=start:
            if not j.mark:H+=j.w*j.first(r)
            if active and j.adjustable(l):G+=j.w*j.extra(t,j.resp(r),up(6*203*S*(j.h-l),10**6))
    h=H//C
    g=G//C
    e=ell(t,0,False,t)
    def ratio(a):
        p=upper_target(l,a)
        f=upper_target(t,a)
        return Q((p*e+S*f)**2,S*e*(h*e+S*g))
    assert ratio(A42)<1<Q(expected,10**6)<ratio(A40)<Q(expected+1,10**6)
    print('Fixed-record gap at A=20/9',kind,l,r,'t',t,'between',
          expected,'and',expected+1,'millionths.',flush=True)

# Each line is a packet test and its nonnegative multiplier, as in the obstruction section of main.tex.
DUAL=[]
for line in """
B 747 750 747 747 0 225334000
R 578 584 1129 1129 0 15422400
R 578 584 1129 1429 0 56540100
- 1395 1398 1395 1545 0 26092100
- 1299 1302 1299 1569 0 24527000
R 578 584 1129 1579 0 123554000
B 711 714 800 1580 192 85409800
B 723 726 783 1593 192 79612900
- 1563 1566 1563 1593 0 73298900
- 1395 1398 1395 1605 0 15760200
B 711 714 800 1610 384 569068
r 579 582 1125 1635 0 181379000
- 1491 1494 1491 1731 0 36515000
- 1551 1554 1551 1731 0 12427600
- 1563 1566 1563 1833 0 17064700
- 1683 1686 1683 2133 0 10845100
- 1779 1782 1779 2139 0 29565500
- 1791 1794 1791 2271 0 4602580
- 1887 1890 1887 2277 0 26040800
- 1983 1986 1983 2283 0 27265500
- 2091 2094 2091 2421 0 3652120
- 2199 2202 2199 2709 0 9737580
- 2295 2298 2295 2745 0 11535500
- 2091 2094 2091 2751 0 9659650
- 2283 2286 2283 2943 0 89267
- 2379 2382 2379 2949 0 2696270
- 2499 2502 2499 2949 0 6682370
- 2391 2394 2391 2991 0 5279940
- 2571 2574 2571 2991 0 1991390
- 2583 2586 2583 3003 0 935971
- 2691 2694 2691 3171 0 3088880
- 2595 2598 2595 3195 0 1554760
- 2715 2718 2715 3195 0 1224430
- 2775 2778 2775 3195 0 1366470
- 2835 2838 2835 3195 0 9106040
- 2871 2874 2871 3231 0 1321760
- 2943 2946 2943 3303 0 4913930
- 2895 2898 2895 3315 0 13928300
- 2967 2970 2967 3387 0 1173530
- 2955 2958 2955 3435 0 1751360
- 2991 2994 2991 3471 0 1301770
- 2991 2994 2991 3531 0 4003300
- 3195 3198 3195 3675 0 2035840
- 1851 1854 1851 6549 0 23778900
""".strip().splitlines():
    mode,*fields=line.split()
    DUAL.append((mode,*map(int,fields)))

def separating_rows(data,other=None,maximum=14000):
    # A necessary subproblem for a nonnegative reweighting of the R [.578,.584] record.
    head,rows=next(d for d in data if d[0][:2]==('R',578))
    kind,a,b,t0,t1,step=head[:6]
    assert (a,b,t0,t1,step)==(578,584,579,1129,3)
    tests=[Test(head,row) for row in rows] if other is None else other
    for typ,l,r,start,t,z,mass in DUAL:
        if t>maximum:continue
        assert 0<=z<=768 and start<=t<=14000 and mass>0
        lead=typ=='R'
        if lead:
            assert (l,r,start,z)==(a,b,t1,0)
        else:
            assert l in range(t0,4100,step) and r==min(l+step,4100)
            if typ=='B':
                assert r<=805 and not reverse(a,b,r) and start==opposite_floor(a,l,r)
            elif typ=='r':
                assert r<=805
                lo,hi=l,2000
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if 3*J(1450,-r)[1]+S<3*(J(1450,0)[0]+J(1450,mid-r)[0]):lo=mid
                    else:hi=mid
                assert start==lo
            else:assert typ=='-' and r>805 and start==l
        base=l//100*100
        ell,_=local_weight(typ if typ in ('R','B') else '',a,l,r,1)
        u=S if lead else S-ell(r,z,True,l)
        e=ell(t,0,False,t)
        assert e>0 and u>0
        q=Q(u,e)
        p,f=upper_target(l,A40),upper_target(t,A40)
        charges=[S if lead else 0,new_det(1,r,base)+q*new_det(1,t,base)]
        for j in tests:
            H=G=0
            active=l<j.h<=l+900 and j.x>=1100
            if j.h<=l:
                if not (lead and j.mark):H=j.first(r)
                G=j.extra(t,j.resp(r))
            elif (lead or not active) and j.h<=start:
                if not (lead and j.mark):H=j.first(r)
                if active and j.adjustable(l):
                    G=j.extra(t,j.resp(r),up(6*203*S*(j.h-l),10**6))
            elif not lead and active:
                H=j.first(r,up(21*S*(j.h-l)*z,10000*512) if j.h>start else 0)
                if j.adjustable(l):
                    G=j.extra(t,j.resp(r)-up(315*S*pos(j.h-start),100000))
                else:G=j.first(t)
            charges.append(H+(q*G if t<=4100 else 0))
        # Already rounded weights are the fixed data of this linear problem.
        # Round the resulting weighted column scores up to integer units.
        factor=mass*S/(p+q*f)**2
        yield [ceilq(factor*g) for g in charges]

def dual_check(data,release=False):
    assert len(DUAL)==44 and all((j<20)==(d[4]<=2300) for j,d in enumerate(DUAL))
    summary=[]
    for maximum,mass,norm,bound,multiply in [(2300,1071826248,1000300000,'1.071',5),
                                             (14000,1194635576,1002300000,'1.19',1)]:
        assert sum(d[-1] for d in DUAL if d[4]<=maximum)==mass
        cols=list(separating_rows(data,maximum=maximum))
        sums=list(map(sum,zip(*cols)))
        assert len(sums)==49 and max(sums)<=norm and sums[1]*multiply<=norm
        assert mass>Q(bound)*norm
        if release:
            assert sums[0]==1000000661
            assert sums[1]==(169435574 if maximum==2300 else 1002285387)
            assert max(sums[2:])==1000215589
            summary.append((len(cols),mass,norm,sums[1],norm))
        print('Dual check',len(cols),'tests. Maximum column score',max(sums),'Z score',sums[1],
              'required cost above',bound,flush=True)
    return summary

def library():
    # Extra columns for the negative result only. Units and ranges as in main.tex.
    for h in [578,579,1129,*range(700,1600,50),*range(1600,4100,100)]:
        for s in (578,579,1200,1500,1800,2100):
            if s>h:continue
            for x in (800,900,950,1000,1050,1100,1150,1200,1250,1300):
                if x<1100 and h not in (578,579,1129) and not (750<=h<=1100 and x>=950 and h%100==0):continue
                if x in (1150,1250) and h>=2700:continue
                for y in (700,800,850,900,950,1000,1050,1100):
                    if y>x or (y%100 and (h>=1800 or s>579)):continue
                    if s>579 and (550,s,y) not in PEN:continue
                    for m in (0,1,2,4,7,12,20,32,50,80,128,200):
                        if m in (2,7,20,50,128) and (s not in (578,1200,1500) or x not in (1100,1200)):continue
                        if (m>=12 and h<=800 or m>=32 and h<=1200 or m>=80 and h<=1800
                            or m>=200 and h<=3100 or m<4 and h>=2200 or m<12 and h>=2800):continue
                        yield h,x,y,m,0,1,s

def library_job(data,rows):
    head,_=next(d for d in data if d[0][:2]==('R',578))
    best=short=count=0
    for i in range(0,len(rows),128):
        tests=[]
        for row in rows[i:i+128]:
            test=Test(head,row)
            tests.append(test)
            r=test.resp(584)
            if test.h<=1129 and r>0 and r*r>test.C2 and r*r<6*test.B+test.C2:
                tests.append(Test(head,(*row[:4],1,*row[5:])))
        cols=list(separating_rows(data,tests))
        short=max(short,max(list(map(sum,zip(*cols[:20])))[2:]))
        values=list(map(sum,zip(*cols)))[2:]
        best=max(best,max(values))
        count+=len(values)
    return best,short,count

def between(text,start,end):
    """Select one delimited passage within a section (bytes or text)."""
    assert text.count(start)==1, start
    tail=text.partition(start)[2]
    assert end in tail, end
    return tail.partition(end)[0]

def release_source(path):
    from hashlib import sha256
    from pathlib import Path
    import re
    tex=Path(path).read_bytes()
    source=Path(__file__).read_bytes()
    body,marker,appendix=tex.partition(b'\\appendix\n')
    assert marker and marker not in appendix
    blocks=appendix.split(b'\\subsection{')[1:]
    assert len(blocks)==3
    pins={
        'PEN': (64,1813,'0845a388afc276ad1298a508325da0a836072545764c2c72ea7e72c57ebb1699'),
        'CERT': (4437,145419,'f94b470c46681f0e8e64da43bac1963072fee3b66b059ec68e6d605399d61468'),
        'DUAL': (44,1413,'7047b51f170d427b4c8bba6b39beca451f43ddc70aa77a22e89b162fd2c63751'),
    }
    for name,(lines,size,digest) in pins.items():
        section,=[s for s in blocks if s.partition(b'\n')[0].endswith(b'('+name.encode()+b')}')]
        literal=between(section,b'\\begin{verbatim}\n',b'\\end{verbatim}\n')
        if name=='CERT':
            other=between(source,b'\nCERT="""\n',b'"""\n')
        else:
            declaration=b'PEN={}' if name=='PEN' else b'DUAL=[]'
            other=between(source,b'\n'+declaration+b'\nfor line in """\n',b'""".strip().splitlines():\n')
        assert literal==other, (name,'source mismatch')
        assert literal.endswith(b'\n') and literal.count(b'\n')==lines, name
        assert len(literal)==size and sha256(literal).hexdigest()==digest, name
        print(name,lines,'lines,',size,'bytes, SHA-256',digest,flush=True)
    # Typesetting variations are allowed only outside the verbatim blocks.
    prose=re.sub(r'(?<=\d)(?:\{,\}|,|\\,)(?=\d{3}(?!\d))','',body.decode('utf-8'))
    return ' '.join(prose.split())

def release_records(data,early,cost):
    expected={
        'H': (1,41,999800023,[(650,650)]),
        'A': (26,1058,999800026,[(545,560)]),
        'T': (28,1086,999800023,[(451,454)]),
        'R': (62,2135,999800028,[(460,470),(476,482),(578,584)]),
        'Early R': (14,149,999800002,[(15,18)]),
    }
    stats={}
    for kind in expected:
        group=early if kind=='Early R' else [d for d in data if d[0][0]==kind]
        high=max(map(cost,group))
        ties=sorted(d[0][1:3] for d in group if cost(d)==high)
        stats[kind]=(len(group),sum(len(rows) for _,rows in group),high,ties)
        assert stats[kind]==expected[kind], (kind,stats[kind])
    return stats

def release_library(data,choices):
    # Check inclusion with the internal coefficient set to one, including code 1.
    head,rows=next(d for d in data if d[0][:2]==('R',578))
    base=set(choices)
    assert len(rows)==47
    for row in rows:
        unit=(*row[:4],0,1,row[6])
        assert unit in base
        if row[4]:
            test=Test(head,unit)
            r=test.resp(584)
            assert row[4]==1 and test.h<=1129 and r>0 and test.C2<r*r<6*test.B+test.C2

def release_summaries(tex,data,early,cost,ratios,dual,counts,unconditioned,total,score):
    import re
    def check(passage,*expected):
        numbers=tuple(map(Q,re.findall(r'-?(?:\d+\.\d+|\.\d+|\d+)',passage)))
        assert numbers==expected, (passage,numbers,expected)
    def table(section):
        rows=between(section,r'\midrule',r'\bottomrule').split(r'\\')
        assert not rows.pop().strip()
        return [row.strip().split('&') for row in rows]
    def interval(a,b):
        return f'[.{a:03d},.{b:03d}]'

    assert 6766376005 < C*EZ < 6766376006
    assert 25128326140 < C*EV < 25128326141
    energy_text=between(tex,r'\subsection{Exact evaluation}',r'\section{The first occurrences}')
    z,v=floorq(C*EZ),floorq(C*EV)
    check(between(energy_text,'upper sums lie between','for $Z$'),z,z+1)
    check(between(energy_text,'for $Z$, and','for $V$'),v,v+1)
    check(between(energy_text,'Only the upper caps','enter the weights'),NZ[-1]*Q('.037'),NV[-1]*Q('.018'))

    head,rows=worked=next(d for d in data if d[0][:2]==('R',578))
    check(between(tex,'For example, the R record on','The same record'),
          *(Q(x,1000) for x in head[1:6]),Q(head[7],C),Q(head[9],C),len(rows),
          Q(sum(row[5] for row in rows),C),Q(cost(worked),C))
    stats=release_records(data,early,cost)
    summary=between(tex,'The certificate contains',r'\end{tabular}')
    check(between(summary,'The maximum record cost is',r'\]'),max(map(cost,data)),C,1)
    check(summary.partition('The maximum record cost is')[0],len(PEN),len(data),sum(len(r) for _,r in data))
    n,_,high,ties=stats['Early R']
    check(between(summary,'For the','The six disjoint'),n,Q(early[-1][0][2],1000),20,9,
          high,C,Q(high,C),*(Q(x,1000) for x in ties[0]))
    check(between(summary,'The counts are','rectangle tests'),*counts)
    entries=table(summary)
    assert [row[0] for row in entries]==list('HATR')
    for kind,nrecords,nrows,maximum,where in entries:
        n,k,high,ties=stats[kind]
        assert tuple(map(int,(nrecords,nrows,maximum)))==(n,k,high)
        if kind=='H':
            assert where==r'minimum $\ge.650$'
        else:
            assert where.replace(' ','')==','.join('$'+interval(a,b)+'$' for a,b in ties), where

    old,new=table(between(tex,r'\subsection{What the averaged detector gains}',
                         r'\subsection{Two tests with unchanged coefficients}'))
    assert (old[0],new[0])==(r'\text{Earlier }Z',r'\text{Averaged }Z')
    assert [tuple(map(Q,row[1:])) for row in (old,new)]==ratios
    family=between(tex,r'\subsection{The finite family of columns}',r'\subsection{A rational dual certificate}')
    check(between(family,'the actual','Gaussian columns.'),len(rows),total)
    check(between(family,'This gives','conditioned columns.'),unconditioned,total-unconditioned)
    assert max(d[4] for d in DUAL[:20])==2283
    assert max(d[4] for d in DUAL)==6549
    proof=between(tex,r'\label{dual}',r'\end{proof}')
    assert [tuple(map(int,row)) for row in table(proof)]==dual
    check(between(proof,'largest rounded Gaussian score in the extra library is','in both cases'),score)
    _,mass,D,Z,_=dual[0]
    check(between(proof,'In the first row','On all'),5,Z,D,mass,D,Q('1.071'))
    n,mass,D,_,_=dual[1]
    check(between(proof,'On all','These are integer comparisons'),n,mass,D,Q('1.19'))
    check(between(tex,'The largest $t$ in the first twenty rows is','Hence even'),Q(max(d[4] for d in DUAL[:20]),1000))

def main(release_path=None):
    from concurrent.futures import ProcessPoolExecutor
    release=release_path is not None
    if release:
        tex=release_source(release_path)
    data=parse()
    assert len(data)==117
    assert len(PEN)==64 and sum(len(r) for _,r in data)==4320
    assert [sum(d[0][0]==k for d in data) for k in 'HATR']==[1,26,28,62]
    coverage(data)
    scales()
    for key,val in PEN.items():
        validate_penalty(*key,*val)
    ratios=compare_detectors()
    dual=dual_check(data,release)
    gap(data,'A',286,1777,1061591)
    gap(data,'R',578,1579,1130088)
    tail40(4100,14500000)
    tail40(4200,11500000)
    tiny()
    print('Small real-parameter checks passed at 20/9.',flush=True)
    def cost(item):
        h,r=item
        return sum(h[7:10])+sum(t[5] for t in r)
    early=[d for d in data if d[0][0]=='R' and d[0][1]<170]
    assert len(early)==14 and early[-1][0][2]==170
    print('R records through .170 at 20/9, maximum billionths',max(map(cost,early)),flush=True)
    print('Checking',len(data),'records and',sum(len(r) for _,r in data),'Gaussian rows.',flush=True)
    choices=list(library())
    assert len(choices)==len(set(choices))==22934
    if release:
        release_library(data,choices)
    with ProcessPoolExecutor(max_workers=6) as pool:
        tasks=[pool.submit(batch,data[i::6]) for i in range(6)]
        checks=[pool.submit(library_job,data,choices[i::12]) for i in range(12)]
        precision_examples()
        lift_examples()
        balance()
        shifted()
        tail_norms()
        results=[task.result() for task in tasks]
        scores=[task.result() for task in checks]
    best,small,total=map(list,zip(*scores))
    assert max(best)<=1002300000 and max(small)<=1000300000 and sum(total)==27698
    print('Additional Gaussian library',sum(total),'columns. Maximum scores',
          max(small),'and',max(best),'for 20 and 44 tests.',flush=True)
    largest=max(v[0] for v in results)
    assert largest==999800028 and max(map(cost,early))==999800002
    assert largest==max(map(cost,data))<999950000
    assert tuple(sum(v[i] for v in results) for i in (1,2,3))==(99869,14732080,58502463)
    if release:
        assert max(small)==max(best)==1000215589
        assert sum(total)==27698 and sum(total)-len(choices)==4764
        counts=tuple(sum(v[i] for v in results) for i in (1,2,3))
        release_summaries(tex,data,early,cost,ratios,dual,counts,len(choices),sum(total),max(best))
        print('Release checks passed for energies, records, ratio endpoints, library and dual scores.')
    print('Packet ranges, interval tests, rectangle tests',*[sum(v[i] for v in results) for i in (1,2,3)])
    print('Largest record cost',largest,'/ 1000000000.')
    print('PASS for all records at 200/87 by monotonicity. Full 20/9 coverage remains open.')

CERT="""
H 650 650 650 650 4 15 0 0 14244156 0 0 0 0 0 0
650 900 700 0 0 17102282 650
650 950 700 0 0 52880720 650
650 950 800 0 0 24080942 650
650 1000 800 0 0 12464772 650
650 1000 900 0 0 54614565 650
650 1050 1000 0 0 328610750 650
1400 1100 700 1 0 45795773 650
1450 1100 700 1 0 66339241 650
1450 1100 700 4 0 100565450 650
1450 1100 900 4 0 8320947 1200
1500 1100 900 4 0 4483895 1200
1550 1100 800 4 0 42597096 1200
1550 1100 900 4 0 22035468 1200
1550 1100 1000 12 0 72264132 1500
2000 1200 1000 12 0 6779193 1500
2100 1100 800 12 0 11121148 1500
2100 1100 900 12 0 11192468 1500
2100 1200 1000 12 0 19891347 1500
2100 1100 1000 32 0 24377394 1800
2200 1100 800 12 0 7850609 1500
2200 1100 1000 32 0 10397737 1800
2400 1100 900 32 0 3447214 1800
2400 1100 1000 32 0 3105815 1800
2600 1200 900 32 0 4289016 1800
2700 1200 900 32 0 503802 1800
2800 1200 900 32 0 2500374 1800
2800 1200 1000 32 0 3110804 2100
2900 1200 900 32 0 48849 1800
2900 1200 1000 32 0 3034122 2100
2900 1200 1000 80 0 6607144 2100
3000 1200 900 80 0 2326177 2100
3000 1200 1000 32 0 2150244 2100
3100 1200 900 80 0 1653559 2100
3200 1200 900 80 0 1107312 2100
3200 1300 1000 32 0 823309 2100
3300 1200 900 80 0 2735002 2100
3300 1300 900 80 0 120806 2100
3400 1300 900 80 0 1846435 2100
3500 1300 900 80 0 1576870 2100
3600 1300 900 80 0 760699 2100
3700 1300 900 80 0 42385 2100
A 286 302 1338 1777 4 15 754975433 0 14724997 670 66 6 730 64 5
1338 1100 700 0 2 8201659 286
1338 1200 800 0 2 20898804 286
1450 1200 1000 0 2 3614541 1338
1777 1100 900 4 2 19207417 1338
1777 1100 900 12 2 42329684 1338
1777 1100 1000 4 2 23323991 1338
1777 1200 1000 1 2 29622712 1338
1777 1300 1000 0 2 9961908 1338
2400 1200 1000 32 0 23623601 1800
2500 1200 1000 32 0 7389980 1800
2600 1200 1000 32 0 7625831 1800
2700 1200 1000 32 0 2404598 1800
2800 1200 900 32 0 4638667 1800
2800 1200 1000 32 0 960097 1800
2800 1200 1000 80 0 3529461 2100
2900 1200 900 32 0 1861894 1800
2900 1200 1000 80 0 3995291 2100
3000 1200 900 32 0 3280365 1800
3000 1200 1000 80 0 2122507 2100
3100 1200 900 32 0 1112960 1800
3100 1200 1000 80 0 1565790 2100
3200 1300 900 32 0 162470 1800
3200 1200 1000 80 0 3771139 2100
3300 1200 1000 80 0 1925303 2100
3500 1300 1000 80 0 1751920 2100
3600 1300 1000 80 0 1216994 2100
A 302 318 1281 1707 4 15 708246340 0 14882002 700 64 3 790 62 0
302 800 700 0 2 41974139 302
1281 1100 700 0 2 3090011 302
1281 1200 800 0 2 6079786 302
1500 1200 1000 0 2 12986917 1281
1550 1200 700 0 2 5375312 302
1707 1100 800 12 2 25503215 1281
1707 1100 900 4 2 47166488 1281
1707 1100 900 12 2 20872185 1281
1707 1200 1000 1 2 23307371 1281
1707 1300 1000 0 2 9193375 1281
2300 1200 900 32 0 7179483 1500
2400 1200 900 32 0 7876303 1500
2400 1200 1000 32 0 22263341 1800
2500 1200 1000 32 0 5439309 1800
2600 1200 1000 32 0 2681222 1800
2700 1200 900 32 0 1006674 1800
2700 1200 1000 32 0 5337916 1800
2800 1200 900 32 0 4387691 1800
2800 1200 1000 80 0 6559595 2100
2900 1200 900 32 0 249060 1800
2900 1200 1000 80 0 3472751 2100
3000 1200 900 32 0 2092050 1800
3100 1200 900 32 0 532997 1800
3100 1200 1000 80 0 2983150 2100
3200 1300 900 32 0 724617 1800
3200 1200 1000 80 0 3172774 2100
3300 1200 1000 80 0 507487 2100
3400 1300 1000 80 0 1391842 2100
3500 1300 1000 80 0 2606316 2100
3600 1300 1000 80 0 428941 2100
3800 1300 1000 80 0 36391 2100
3900 1300 1000 80 0 192968 2100
A 318 334 1232 1644 4 15 680193728 0 14451574 730 62 0 820 62 0
318 800 700 0 2 52473463 318
1232 1100 700 0 2 3305823 318
1250 1100 700 0 2 4311759 318
1300 1200 800 0 2 92287 318
1350 1200 800 0 2 5004784 318
1500 1200 700 0 2 2961695 318
1500 1200 1000 0 2 3623025 1232
1644 1100 800 12 2 11841334 1232
1644 1100 900 4 2 43803075 1232
1644 1100 900 12 2 31233454 1232
1644 1200 900 1 2 18532665 1232
1644 1200 1000 1 2 12505782 1232
1644 1300 1000 0 2 18412834 1232
2100 1100 900 32 0 15752225 1500
2300 1200 900 32 0 12241764 1500
2400 1200 900 12 0 18879599 1500
2400 1200 1000 32 0 5220708 1800
2500 1200 1000 32 0 4813157 1800
2600 1200 1000 32 0 3876113 1800
2700 1200 900 32 0 3067173 1800
2700 1200 1000 32 0 3202448 1800
2700 1200 1000 80 0 128565 2100
2800 1200 900 32 0 3642423 1800
2800 1200 1000 80 0 7171048 2100
2900 1200 900 32 0 1397083 1800
2900 1200 1000 80 0 3436768 2100
3000 1200 900 32 0 2095564 1800
3100 1200 900 32 0 260633 1800
3100 1200 1000 80 0 2997907 2100
3200 1300 900 32 0 704073 1800
3200 1200 1000 80 0 1824718 2100
3400 1300 1000 80 0 2730481 2100
3500 1300 1000 80 0 1989174 2100
3600 1300 1000 80 0 1268839 2100
3700 1300 1000 80 0 352277 2100
A 334 350 1189 1586 4 15 653488353 0 14534760 760 62 0 850 60 0
334 800 700 0 2 62513664 334
1250 1100 700 0 2 7868434 334
1350 1200 800 0 2 6319677 334
1500 1200 700 0 2 1711174 334
1500 1200 1000 0 2 2868560 1189
1586 1100 800 4 2 16316842 1189
1586 1100 800 12 2 9030563 1189
1586 1100 900 4 2 31840935 1189
1586 1100 900 12 2 36540014 1189
1586 1200 900 1 2 30778153 1189
1586 1300 1000 0 2 24182787 1189
2000 1100 900 32 0 5190760 1500
2100 1100 900 32 0 4542974 1500
2200 1100 1000 32 0 1153678 1800
2300 1200 900 12 0 1991331 1500
2300 1200 900 32 0 12662846 1500
2400 1200 900 12 0 24023927 1500
2400 1200 1000 32 0 6560808 1800
2500 1200 900 12 0 436814 1500
2500 1200 1000 32 0 4820367 1800
2600 1200 1000 32 0 3492229 1800
2700 1300 900 12 0 341780 1500
2700 1200 900 32 0 2558701 1800
2700 1200 1000 32 0 2753664 1800
2700 1200 1000 80 0 3615586 2100
2800 1200 900 32 0 3479402 1800
2800 1200 1000 80 0 4093340 2100
2900 1200 900 32 0 3771660 1800
2900 1200 1000 80 0 2404096 2100
3000 1200 900 32 0 305181 1800
3000 1200 1000 80 0 2229271 2100
3100 1200 900 32 0 1440851 1800
3100 1200 1000 80 0 1445344 2100
3200 1200 1000 80 0 1591016 2100
3200 1300 1000 80 0 331108 2100
3400 1300 1000 80 0 3726355 2100
3500 1300 1000 80 0 858851 2100
3600 1300 1000 80 0 1621687 2100
3700 1300 1000 80 0 362479 2100
A 350 366 1147 1533 4 15 628212387 0 14499043 760 62 0 850 60 0
350 800 700 0 2 16305400 350
350 900 800 0 2 55282139 350
1250 1100 700 0 2 2526312 350
1350 1200 800 0 2 7918211 350
1450 1200 1000 0 2 10975522 1147
1500 1200 700 0 2 7253827 350
1533 1100 800 4 2 19012323 1147
1533 1100 800 12 2 6705728 1147
1533 1100 900 4 2 34110645 1147
1533 1100 900 12 2 36378833 1147
1533 1200 900 0 2 11977414 1147
1533 1200 900 1 2 27207403 1147
1533 1300 1000 0 2 5475513 1147
2000 1100 900 12 0 6348843 1500
2000 1100 900 32 0 2986311 1500
2000 1100 1000 12 0 11569915 1500
2100 1100 900 32 0 1901905 1500
2200 1200 900 12 0 5321809 1500
2300 1200 900 12 0 2906300 1500
2300 1200 900 32 0 14560822 1500
2400 1200 900 12 0 16092125 1500
2400 1200 1000 32 0 9386140 1800
2500 1200 1000 32 0 4016684 1800
2600 1100 900 32 0 408817 1800
2600 1200 1000 32 0 5785570 1800
2700 1100 900 32 0 952786 1800
2700 1200 900 32 0 2989950 1800
2700 1200 1000 80 0 5014237 2100
2800 1200 900 32 0 3458578 1800
2800 1200 1000 80 0 2478599 2100
2900 1200 900 32 0 2581722 1800
2900 1200 1000 80 0 2340735 2100
3000 1200 900 32 0 575264 1800
3000 1200 1000 80 0 2507671 2100
3100 1200 900 32 0 2047672 1800
3100 1200 1000 80 0 1236717 2100
3200 1200 1000 80 0 697068 2100
3300 1200 1000 80 0 964115 2100
3300 1300 1000 80 0 597031 2100
3400 1300 1000 80 0 3208901 2100
3500 1300 1000 80 0 1745698 2100
3600 1300 1000 80 0 1049545 2100
3700 1300 1000 80 0 227794 2100
A 366 382 1109 1484 4 15 603002180 0 14383498 790 60 0 880 60 0
366 800 700 0 2 15990202 366
366 900 800 0 2 66791259 366
1350 1200 800 0 2 9883535 366
1450 1200 1000 0 2 9579504 1109
1484 1200 700 0 2 8188193 366
1484 1100 800 4 2 20009905 1109
1484 1100 800 12 2 1478645 1109
1484 1100 900 1 2 29143921 1109
1484 1100 900 4 2 35573454 1109
1484 1100 900 12 2 42073670 1109
1484 1200 900 0 2 12169288 1109
1484 1300 1000 0 2 5920588 1109
2000 1100 900 12 0 1913813 1500
2000 1100 1000 12 0 23242050 1500
2100 1100 900 12 0 176905 1500
2100 1100 900 32 0 2908829 1500
2200 1200 900 12 0 4031033 1500
2200 1200 1000 12 0 3698191 1500
2300 1200 900 12 0 4620190 1500
2300 1200 900 32 0 15539375 1500
2400 1200 900 12 0 15119784 1500
2400 1100 1000 32 0 1635360 1800
2400 1200 1000 32 0 10739136 1800
2500 1200 1000 32 0 3702115 1800
2600 1100 900 32 0 1478809 1800
2600 1200 1000 32 0 3094291 1800
2700 1100 900 32 0 1817533 1800
2700 1200 900 32 0 1934442 1800
2700 1200 1000 80 0 3831055 2100
2800 1200 900 32 0 3062586 1800
2800 1200 1000 80 0 2602165 2100
2900 1200 900 32 0 1115044 1800
2900 1200 1000 80 0 2251977 2100
3000 1200 900 32 0 1884480 1800
3000 1200 1000 80 0 2363839 2100
3100 1200 900 32 0 2581299 1800
3100 1200 1000 80 0 1960190 2100
3200 1200 1000 80 0 617549 2100
3300 1200 1000 80 0 2256435 2100
3300 1300 1000 80 0 16767 2100
3400 1300 1000 80 0 2583520 2100
3500 1300 1000 80 0 1710782 2100
3600 1300 1000 80 0 914656 2100
3700 1300 1000 80 0 207980 2100
A 382 398 1073 1438 4 15 572760612 0 14436682 790 60 0 880 60 0
382 800 700 0 2 20013812 382
382 900 800 0 2 80704264 382
1350 1200 800 0 2 845541 382
1400 1200 1000 0 2 11727724 1073
1438 1200 700 0 2 16710010 382
1438 1100 800 1 2 22574484 1073
1438 1100 800 4 2 22153603 1073
1438 1100 900 1 2 14600412 1073
1438 1100 900 4 2 29740292 1073
1438 1200 900 0 2 16506846 1073
1438 1100 900 12 2 45205605 1200
1900 1100 800 12 0 16894913 1200
2100 1200 900 12 0 4924444 1200
2100 1200 1000 12 0 5511253 1500
2200 1200 900 12 0 4844302 1500
2200 1200 1000 12 0 5548806 1500
2300 1200 900 12 0 6233491 1500
2300 1200 900 32 0 19759878 1500
2400 1200 900 12 0 15230294 1500
2400 1100 1000 32 0 3337712 1800
2400 1200 1000 32 0 9305026 1800
2500 1200 1000 32 0 2226253 1800
2600 1100 900 32 0 2519671 1800
2600 1200 1000 32 0 2869199 1800
2700 1100 900 32 0 1414712 1800
2700 1200 900 32 0 1203028 1800
2700 1200 1000 80 0 4051427 2100
2800 1200 900 32 0 2870501 1800
2800 1200 1000 80 0 2620607 2100
2900 1200 900 32 0 1359945 1800
2900 1200 1000 80 0 2245374 2100
3000 1200 900 32 0 2167060 1800
3000 1200 1000 80 0 2377720 2100
3100 1200 900 32 0 1653873 1800
3100 1200 1000 80 0 1462758 2100
3200 1300 900 32 0 483381 1800
3200 1200 1000 80 0 843523 2100
3300 1200 1000 80 0 2109028 2100
3300 1300 1000 80 0 612630 2100
3400 1300 1000 80 0 2449289 2100
3500 1300 1000 80 0 1469976 2100
3600 1300 1000 80 0 1029611 2100
3700 1300 1000 80 0 190449 2100
A 398 410 1047 1404 4 15 538416087 0 14545321 820 60 0 880 60 0
398 900 700 0 2 28619376 398
398 900 800 0 2 95358854 398
1400 1200 1000 0 2 19663141 1047
1404 1100 800 1 2 23772290 1047
1404 1100 800 4 2 26394232 1047
1404 1100 900 1 2 16307718 1047
1404 1100 900 4 2 26895622 1047
1404 1200 900 0 2 21678033 1047
1404 1100 900 12 2 47563066 1200
1900 1100 900 12 0 817077 1200
2000 1200 900 12 0 5565391 1200
2100 1200 900 12 0 15929614 1200
2200 1200 900 12 0 3001916 1200
2200 1200 1000 12 0 10897349 1500
2300 1200 900 12 0 7300063 1500
2300 1200 900 32 0 20287192 1500
2300 1200 1000 12 0 3650438 1500
2400 1200 900 12 0 13893040 1500
2400 1100 1000 32 0 5361326 1800
2400 1200 1000 32 0 9732842 1800
2600 1100 900 32 0 2622158 1800
2600 1200 900 32 0 2646802 1800
2600 1200 1000 32 0 498675 1800
2700 1100 900 32 0 855876 1800
2700 1200 900 32 0 1756208 1800
2700 1200 1000 80 0 4001394 2100
2800 1200 900 32 0 2650297 1800
2800 1200 1000 80 0 3245416 2100
2900 1200 1000 80 0 1420979 2100
3000 1200 900 32 0 3620279 1800
3000 1200 1000 80 0 2897625 2100
3100 1200 900 32 0 1016155 1800
3100 1200 1000 80 0 1302604 2100
3200 1300 900 32 0 497946 1800
3200 1200 1000 80 0 1280482 2100
3300 1300 900 32 0 237371 1800
3300 1200 1000 80 0 1454929 2100
3300 1300 1000 80 0 599135 2100
3400 1300 1000 80 0 2453014 2100
3500 1300 1000 80 0 1674850 2100
3600 1300 1000 80 0 1107161 2100
3700 1300 1000 80 0 177418 2100
A 410 425 1018 1366 4 15 516890257 0 13840320 820 60 0 910 60 0
410 900 700 0 2 32436534 410
410 900 800 0 2 105575353 410
1300 1100 800 1 2 24287294 1018
1300 1100 900 1 2 17104128 1018
1300 1100 900 4 2 32261174 1018
1366 1100 800 4 2 38770209 1018
1366 1200 900 0 2 38115991 1018
1900 1100 1000 12 0 33877754 1500
2000 1200 1000 12 0 8843428 1500
2100 1200 1000 12 0 18581307 1500
2200 1200 1000 12 0 19051759 1500
2300 1200 900 12 0 9573088 1500
2300 1200 1000 12 0 4018716 1500
2300 1200 1000 32 0 18957966 1800
2400 1200 900 12 0 13049163 1500
2400 1100 900 32 0 3382196 1800
2400 1100 1000 32 0 2814630 1800
2400 1200 1000 32 0 8088707 1800
2600 1200 900 32 0 502525 1800
2600 1100 1000 32 0 4183998 2100
2700 1200 900 32 0 3188659 1800
2700 1200 1000 32 0 205504 2100
2700 1200 1000 80 0 3658851 2100
2800 1200 1000 32 0 2410250 2100
2800 1200 1000 80 0 3274741 2100
2900 1200 1000 32 0 1432293 2100
2900 1200 1000 80 0 1405050 2100
3000 1200 900 80 0 1062450 2100
3000 1200 1000 32 0 3314719 2100
3000 1200 1000 80 0 2150984 2100
3100 1200 900 80 0 752069 2100
3200 1200 900 80 0 901250 2100
3300 1200 900 80 0 456963 2100
3300 1300 900 80 0 862571 2100
3300 1300 1000 32 0 165215 2100
3400 1300 900 80 0 1843897 2100
3500 1300 900 80 0 3470147 2100
3600 1300 900 80 0 1004553 2100
3700 1300 900 80 0 157154 2100
A 425 440 989 1329 4 15 476712445 0 13516643 820 60 0 910 60 0
425 900 700 0 2 26507300 425
425 900 800 0 2 134660780 425
425 950 800 0 2 625208 425
1200 1100 900 0 2 28693176 989
1300 1100 800 1 2 23805454 989
1300 1100 800 4 2 44209168 989
1300 1100 900 1 2 18362645 989
1300 1100 900 4 2 30046593 989
1329 1200 900 0 2 10955542 989
1900 1200 900 12 0 9134619 1200
2000 1200 1000 12 0 15753047 1500
2100 1200 1000 12 0 29105589 1500
2200 1200 1000 12 0 27538834 1500
2300 1200 900 12 0 10858453 1500
2300 1200 1000 12 0 8301057 1500
2300 1200 1000 32 0 17437717 1800
2400 1200 900 12 0 10686740 1500
2400 1100 900 32 0 4604790 1800
2400 1100 1000 32 0 2606803 1800
2400 1200 1000 32 0 10092259 1800
2600 1100 1000 32 0 8248824 2100
2700 1200 1000 80 0 4394173 2100
2800 1200 1000 32 0 2604311 2100
2800 1200 1000 80 0 2494740 2100
2900 1200 1000 32 0 276018 2100
2900 1200 1000 80 0 1507498 2100
3000 1200 900 80 0 3592664 2100
3000 1200 1000 32 0 2845890 2100
3100 1200 900 80 0 195320 2100
3200 1200 900 80 0 1429886 2100
3300 1200 900 80 0 1368132 2100
3300 1300 1000 32 0 428343 2100
3400 1300 900 80 0 1264758 2100
3400 1300 1000 32 0 484558 2100
3500 1300 900 80 0 3688536 2100
3600 1300 900 80 0 1237153 2100
3700 1300 900 80 0 61004 2100
A 440 455 961 1294 4 15 454367177 0 13583243 820 60 0 940 60 0
440 900 700 0 2 25075984 440
440 900 800 0 2 129737757 440
440 950 800 0 2 13928160 440
1150 1100 900 0 2 29775675 961
1294 1100 800 0 2 17933449 961
1294 1100 800 1 2 37795496 961
1294 1100 800 4 2 16872403 961
1294 1100 900 4 2 21896585 961
1294 1100 900 4 2 42546032 1200
2000 1200 1000 12 0 19238857 1500
2100 1200 1000 12 0 29631869 1500
2200 1200 1000 12 0 29490940 1500
2300 1200 900 12 0 11146065 1500
2300 1200 1000 12 0 8893588 1500
2300 1200 1000 32 0 18148862 1800
2400 1200 800 12 0 11517147 1500
2400 1100 900 32 0 1866751 1800
2400 1100 1000 32 0 2321568 1800
2400 1200 1000 32 0 8088673 1800
2400 1100 1000 32 0 3519829 2100
2500 1100 1000 32 0 2322422 2100
2600 1100 1000 32 0 4745859 2100
2700 1200 1000 80 0 4184716 2100
2800 1200 1000 32 0 2727305 2100
2800 1200 1000 80 0 2893945 2100
2900 1200 1000 32 0 1361870 2100
2900 1200 1000 80 0 878990 2100
3000 1200 900 80 0 1502191 2100
3000 1200 1000 32 0 2728942 2100
3000 1200 1000 80 0 2683214 2100
3100 1200 900 80 0 84689 2100
3200 1200 900 80 0 1227084 2100
3300 1200 900 80 0 1526795 2100
3300 1300 1000 32 0 219556 2100
3400 1300 900 80 0 1423322 2100
3400 1300 1000 32 0 389226 2100
3500 1300 900 80 0 3472771 2100
3600 1300 900 80 0 1279837 2100
3700 1300 900 80 0 55742 2100
A 455 470 936 1262 4 15 434108559 0 13669799 850 60 0 940 60 0
455 900 700 0 2 23907182 455
455 900 800 0 2 127721644 455
455 950 800 0 2 24515431 455
1150 1100 900 0 2 24119115 936
1200 1100 700 0 2 588798 455
1262 1100 800 0 2 16191952 936
1262 1100 800 1 2 38140025 936
1262 1100 800 4 2 38642889 936
1262 1200 900 0 2 5979083 936
1262 1100 900 4 2 45939810 1200
1800 1100 900 12 0 3180926 1200
2000 1200 900 12 0 19926519 1200
2100 1200 1000 12 0 30670463 1500
2200 1200 1000 12 0 30631596 1500
2300 1200 900 12 0 11466068 1500
2300 1200 1000 12 0 8989262 1500
2300 1200 1000 32 0 19575733 1800
2400 1200 800 12 0 10634075 1500
2400 1100 900 32 0 1762151 1800
2400 1100 1000 32 0 2460174 1800
2400 1200 1000 32 0 6787757 1800
2400 1100 1000 32 0 6474025 2100
2500 1100 1000 32 0 147356 2100
2500 1100 1000 80 0 264335 2100
2600 1100 1000 32 0 3436864 2100
2700 1200 1000 80 0 3051167 2100
2800 1200 1000 32 0 1628588 2100
2800 1200 1000 80 0 3432198 2100
2900 1200 1000 32 0 2089463 2100
2900 1200 1000 80 0 2183893 2100
3000 1200 900 80 0 2013585 2100
3000 1200 1000 32 0 3066303 2100
3000 1200 1000 80 0 1128816 2100
3100 1200 900 80 0 348638 2100
3200 1200 900 80 0 1646856 2100
3300 1200 900 80 0 1212567 2100
3300 1300 1000 32 0 621407 2100
3400 1300 900 80 0 1678683 2100
3400 1300 1000 32 0 373211 2100
3500 1300 900 80 0 3097510 2100
3600 1300 900 80 0 1301452 2100
3700 1300 900 80 0 48517 2100
A 470 485 911 1230 4 15 414682860 0 13972433 850 60 0 940 60 0
470 900 700 0 2 4591594 470
470 900 800 0 2 7646926 470
470 950 800 0 2 113325409 470
470 1000 900 0 2 49776241 470
1050 1100 800 0 2 9823840 470
1150 1100 900 0 2 14179358 911
1230 1100 700 0 2 12412281 470
1230 1100 800 0 2 19990819 911
1230 1100 800 1 2 38835845 911
1230 1100 800 4 2 41422860 911
1230 1100 900 4 2 47974154 1200
2000 1200 900 12 0 20938983 1200
2100 1200 900 12 0 34963314 1200
2200 1200 1000 12 0 35393164 1500
2300 1200 900 12 0 12840291 1500
2300 1200 1000 12 0 6800676 1500
2300 1100 1000 32 0 848135 1800
2300 1200 1000 32 0 18352683 1800
2400 1200 800 12 0 9480539 1500
2400 1100 900 32 0 2032471 1800
2400 1100 1000 32 0 1780679 1800
2400 1200 1000 32 0 7605232 1800
2400 1100 1000 32 0 7620456 2100
2500 1100 1000 32 0 344182 2100
2500 1100 1000 80 0 1718344 2100
2600 1100 1000 32 0 642722 2100
2700 1200 1000 80 0 2174637 2100
2800 1200 1000 32 0 1281627 2100
2800 1200 1000 80 0 3330356 2100
2900 1200 1000 32 0 4649412 2100
2900 1200 1000 80 0 2156618 2100
3000 1200 900 80 0 1382056 2100
3000 1200 1000 32 0 1285497 2100
3000 1200 1000 80 0 1448778 2100
3100 1200 900 80 0 888868 2100
3200 1200 900 80 0 1747570 2100
3200 1300 1000 32 0 110167 2100
3300 1200 900 80 0 464545 2100
3300 1300 1000 32 0 1285058 2100
3400 1300 900 32 0 175005 1800
3400 1300 900 80 0 2478433 2100
3500 1300 900 80 0 2638005 2100
3600 1300 900 80 0 1269774 2100
A 485 500 886 1199 4 15 397018049 0 14136254 880 60 0 970 60 0
485 950 800 0 2 125158152 485
485 1000 900 0 2 52339750 485
886 1100 900 0 2 2603822 485
1100 1100 800 0 2 16970317 485
1150 1100 900 0 2 8008162 886
1199 1100 700 0 2 12450379 485
1199 1100 800 0 2 17432492 886
1199 1100 800 1 2 39481083 886
1199 1100 800 4 2 84550904 886
1199 1200 900 0 2 6090302 886
1700 1100 900 12 0 24235744 1200
2100 1200 900 12 0 39501535 1200
2200 1200 900 12 0 33006248 1200
2200 1200 1000 12 0 6585849 1500
2300 1300 1000 12 0 3505699 1200
2300 1200 900 12 0 14481260 1500
2300 1200 1000 12 0 7533833 1500
2300 1200 1000 32 0 16297265 1800
2400 1200 800 12 0 9237851 1500
2400 1100 900 32 0 2295870 1800
2400 1100 1000 32 0 1785580 1800
2400 1200 1000 32 0 9513941 1800
2400 1100 1000 32 0 8583197 2100
2400 1100 1000 80 0 213114 2100
2500 1100 1000 80 0 2396666 2100
2700 1200 1000 80 0 2269830 2100
2800 1200 1000 32 0 819092 2100
2800 1200 1000 80 0 3023487 2100
2900 1200 900 80 0 353997 2100
2900 1200 1000 32 0 4551314 2100
2900 1200 1000 80 0 2633117 2100
3000 1200 900 80 0 1037689 2100
3100 1200 900 80 0 2175479 2100
3200 1200 900 80 0 1479564 2100
3200 1300 1000 32 0 929155 2100
3300 1200 900 80 0 468669 2100
3300 1300 1000 32 0 1912265 2100
3400 1300 900 80 0 2800312 2100
3500 1300 900 80 0 2547521 2100
3600 1300 900 80 0 963317 2100
3700 1300 900 80 0 10198 2100
A 500 515 864 1171 4 15 380128816 0 13834791 880 58 0 970 60 0
500 950 800 0 2 127470651 500
500 1000 900 0 2 44956120 500
864 1100 900 0 2 22790662 500
1100 1100 800 0 2 15613676 500
1150 1100 900 0 2 12193481 864
1171 1100 700 0 2 8016281 500
1171 1100 800 0 2 20999170 864
1171 1100 800 1 2 40616053 864
1171 1100 800 4 2 80743978 864
1700 1100 900 12 0 37667577 1200
2100 1200 900 12 0 41954303 1200
2200 1200 900 12 0 15378355 1200
2200 1300 900 4 0 12038915 1200
2200 1200 1000 12 0 7077142 1500
2300 1300 900 4 0 6038181 1200
2300 1200 900 12 0 11767178 1500
2300 1200 1000 12 0 5664472 1500
2300 1100 1000 32 0 2840243 1800
2300 1200 1000 32 0 18307951 1800
2400 1200 800 12 0 11258499 1500
2400 1100 900 32 0 1733884 1800
2400 1100 1000 32 0 2094288 1800
2400 1200 1000 32 0 6147761 1800
2400 1100 1000 32 0 7508328 2100
2400 1100 1000 80 0 5734675 2100
2500 1100 1000 32 0 729069 2100
2700 1200 1000 32 0 567849 2100
2700 1200 1000 80 0 1317044 2100
2800 1200 1000 32 0 149478 2100
2800 1200 1000 80 0 2890474 2100
2900 1200 1000 32 0 3185783 2100
2900 1200 1000 80 0 2135819 2100
3000 1200 1000 80 0 2186674 2100
3100 1200 900 80 0 2253431 2100
3100 1300 1000 32 0 923352 2100
3200 1200 900 80 0 873787 2100
3200 1300 1000 32 0 1218221 2100
3300 1200 900 80 0 1180163 2100
3300 1300 1000 32 0 1243078 2100
3400 1300 900 80 0 1879741 2100
3500 1300 900 80 0 3064719 2100
3600 1300 900 80 0 898984 2100
3700 1300 900 80 0 131636 2100
A 515 530 840 1143 4 15 364235796 0 14170955 910 58 0 970 60 0
515 950 800 0 2 128328457 515
515 1000 900 0 2 42700973 515
840 1100 900 0 2 37066521 515
1100 1100 800 0 2 15706139 515
1143 1100 800 0 2 21165839 840
1143 1100 800 1 2 40971628 840
1143 1100 800 4 2 62600488 840
1143 1100 900 0 2 17133540 840
1700 1100 800 4 0 45399945 1200
1700 1100 900 12 0 26080885 1200
2100 1200 900 12 0 36294992 1200
2200 1300 900 4 0 24032064 1200
2200 1200 1000 12 0 8030875 1500
2300 1300 900 4 0 7821594 1200
2300 1200 900 12 0 8920125 1500
2300 1200 1000 12 0 6188666 1500
2300 1100 1000 32 0 5064848 1800
2300 1200 1000 32 0 19433605 1800
2400 1200 800 12 0 12059823 1500
2400 1100 900 32 0 1312215 1800
2400 1100 1000 32 0 3576702 1800
2400 1200 1000 32 0 5125399 1800
2400 1100 1000 32 0 7978514 2100
2400 1100 1000 80 0 2150652 2100
2700 1200 1000 80 0 2353156 2100
2800 1200 1000 32 0 1609184 2100
2800 1200 1000 80 0 2717019 2100
2900 1200 1000 32 0 2841608 2100
2900 1200 1000 80 0 2102670 2100
3000 1200 1000 32 0 2119161 2100
3000 1200 1000 80 0 2275568 2100
3100 1200 900 80 0 2281031 2100
3100 1300 1000 32 0 1364777 2100
3200 1200 900 80 0 475193 2100
3200 1300 1000 32 0 255086 2100
3300 1300 1000 32 0 816229 2100
3400 1300 900 80 0 3700413 2100
3500 1300 900 80 0 2169799 2100
3600 1300 900 80 0 1122589 2100
3700 1300 900 80 0 153900 2100
A 530 545 818 1117 4 15 349048370 0 14066835 910 56 0 1000 58 0
530 950 800 0 2 130068577 530
530 1000 900 0 2 30484459 530
818 1100 900 0 2 57836265 530
1117 1100 800 0 2 21857122 530
1117 1100 800 0 2 28315044 818
1117 1100 800 1 2 43416343 818
1117 1100 800 4 2 61113788 818
1117 1100 900 0 2 3052313 818
1700 1100 800 4 0 23264062 1200
1700 1100 900 4 0 8797011 1200
1700 1100 900 12 0 34562291 1200
1700 1200 900 4 0 24906096 1200
2100 1200 900 12 0 18254871 1200
2200 1300 900 4 0 17625153 1200
2200 1200 1000 12 0 19851865 1500
2300 1300 900 4 0 10703875 1200
2300 1200 900 12 0 10032496 1500
2300 1200 1000 12 0 4656195 1500
2300 1100 1000 32 0 5737643 1800
2300 1200 1000 32 0 19438149 1800
2400 1200 800 12 0 12088349 1500
2400 1200 900 12 0 305275 1500
2400 1100 900 32 0 1715650 1800
2400 1100 1000 32 0 3122899 1800
2400 1200 1000 32 0 4395522 1800
2400 1100 1000 32 0 7973209 2100
2400 1100 1000 80 0 2722756 2100
2700 1200 1000 80 0 865237 2100
2800 1200 1000 32 0 1578605 2100
2800 1200 1000 80 0 3789022 2100
2900 1200 1000 32 0 2457386 2100
2900 1200 1000 80 0 1904965 2100
3000 1200 1000 32 0 3075356 2100
3000 1200 1000 80 0 2373691 2100
3100 1200 900 80 0 2208197 2100
3100 1300 1000 32 0 813034 2100
3200 1200 900 80 0 746933 2100
3200 1300 1000 32 0 187219 2100
3300 1300 1000 32 0 887155 2100
3400 1300 900 80 0 3341651 2100
3500 1300 900 80 0 2259394 2100
3600 1300 900 80 0 1255163 2100
3700 1300 900 80 0 158172 2100
A 545 560 795 1092 4 15 333058441 0 14042451 940 56 0 1000 58 0
545 950 800 0 2 130899511 545
545 1000 900 0 2 25081865 545
850 1100 900 0 2 33165992 545
900 1100 900 0 2 40666026 545
1092 1100 800 0 2 22124885 545
1092 1100 800 0 2 27657679 795
1092 1100 800 1 2 44419323 795
1092 1100 800 4 2 64012357 795
1600 1100 800 4 0 11535660 1200
1600 1100 900 4 0 33384602 1200
1600 1100 1000 12 0 30781687 1200
1700 1100 800 4 0 17065325 1200
2100 1200 900 12 0 19245367 1200
2200 1200 900 12 0 18624661 1200
2200 1300 900 4 0 16709845 1200
2200 1200 1000 12 0 4288057 1500
2300 1300 900 4 0 12157637 1200
2300 1200 900 12 0 8870402 1500
2300 1200 1000 12 0 4376527 1500
2300 1100 1000 32 0 6182216 1800
2300 1200 1000 32 0 21727157 1800
2400 1200 800 12 0 9096286 1500
2400 1200 900 12 0 3774236 1500
2400 1100 900 32 0 1474855 1800
2400 1100 1000 32 0 3158497 1800
2400 1200 1000 32 0 3872856 1800
2400 1100 1000 32 0 8147938 2100
2400 1100 1000 80 0 3508085 2100
2700 1200 1000 80 0 551266 2100
2800 1200 1000 32 0 2606409 2100
2800 1200 1000 80 0 3006875 2100
2900 1200 1000 32 0 296143 2100
2900 1200 1000 80 0 2204082 2100
3000 1200 1000 32 0 3165475 2100
3000 1200 1000 80 0 2075345 2100
3100 1200 900 80 0 2193431 2100
3100 1300 1000 32 0 849901 2100
3200 1200 900 80 0 1138715 2100
3200 1300 1000 32 0 61838 2100
3300 1200 900 80 0 133760 2100
3300 1300 1000 32 0 1810136 2100
3400 1300 900 80 0 2935344 2100
3500 1300 900 80 0 2433881 2100
3600 1300 900 80 0 1049836 2100
3700 1300 900 80 0 177163 2100
A 560 575 773 1067 4 15 320866064 0 14631993 940 54 0 1000 58 0
560 950 800 0 2 132954279 560
560 1000 900 0 2 17908902 560
773 1050 900 0 2 4285575 560
773 1100 900 0 2 24313176 560
850 1100 900 0 2 59212588 560
1067 1100 800 0 2 20815207 560
1067 1100 800 0 2 25528240 773
1067 1100 800 1 2 45906177 773
1067 1100 800 4 2 68636345 773
1600 1100 800 4 0 33364732 1200
1600 1100 900 4 0 38814772 1200
1600 1100 1000 12 0 1761407 1500
1700 1100 1000 12 0 3036463 1500
2100 1200 1000 12 0 36321436 1500
2200 1300 900 4 0 17052820 1200
2200 1200 1000 12 0 21731345 1500
2300 1300 900 4 0 13723322 1200
2300 1200 900 12 0 13484465 1500
2300 1200 1000 12 0 84923 1500
2300 1100 1000 32 0 2101958 1800
2300 1200 1000 32 0 21850724 1800
2400 1200 800 12 0 9925320 1500
2400 1100 900 32 0 1591164 1800
2400 1100 1000 32 0 3561660 1800
2400 1200 1000 32 0 8005124 1800
2400 1100 1000 32 0 7746139 2100
2400 1100 1000 80 0 7685361 2100
2800 1200 1000 32 0 3629552 2100
2800 1200 1000 80 0 2321378 2100
2900 1200 1000 80 0 200545 2100
3000 1200 900 80 0 1018243 2100
3000 1200 1000 32 0 777616 2100
3000 1200 1000 80 0 2640798 2100
3100 1200 900 80 0 1669980 2100
3100 1300 1000 32 0 353770 2100
3200 1200 900 80 0 448355 2100
3300 1300 1000 32 0 1538420 2100
3400 1300 900 80 0 2138613 2100
3400 1300 1000 32 0 1376388 2100
3500 1300 900 80 0 3417348 2100
3600 1300 900 80 0 948670 2100
3600 1300 1000 32 0 266592 2100
3700 1300 900 80 0 152073 2100
A 575 590 751 1043 4 15 306004751 0 14680611 970 54 0 1030 58 0
575 950 800 0 2 133309079 575
575 1000 900 0 2 14257060 575
751 1050 900 0 2 5467299 575
751 1100 900 0 2 11218994 575
751 1100 1000 0 2 24725073 575
950 1100 900 0 2 62272700 575
1043 1100 800 0 2 18744022 575
1043 1100 700 1 2 30975369 751
1043 1100 800 0 2 23462562 751
1043 1100 800 1 2 24937083 751
1043 1100 800 4 2 61376017 751
1550 1100 900 4 0 37370687 1200
1600 1100 800 4 0 25482764 1200
1600 1100 900 4 0 8076526 1200
2100 1200 1000 12 0 50434871 1500
2200 1300 900 4 0 29493766 1200
2200 1200 1000 12 0 7216045 1500
2300 1300 900 4 0 11031392 1200
2300 1200 900 12 0 9713621 1500
2300 1200 1000 12 0 2788758 1500
2300 1100 1000 32 0 4116663 1800
2300 1200 1000 32 0 22564410 1800
2400 1200 800 12 0 7988234 1500
2400 1200 900 12 0 2096238 1500
2400 1100 900 32 0 1542467 1800
2400 1100 1000 32 0 4319672 1800
2400 1200 1000 32 0 6529059 1800
2400 1100 1000 32 0 7601143 2100
2400 1100 1000 80 0 6917453 2100
2700 1200 1000 32 0 282286 2100
2700 1200 1000 80 0 967004 2100
2800 1200 1000 32 0 3815060 2100
2800 1200 1000 80 0 2364933 2100
3000 1200 1000 80 0 2289412 2100
3100 1200 900 80 0 1456196 2100
3100 1300 1000 32 0 807095 2100
3200 1200 900 80 0 222767 2100
3300 1200 900 80 0 653496 2100
3300 1300 1000 32 0 1558658 2100
3300 1300 1000 80 0 648193 2100
3400 1300 900 80 0 2746135 2100
3400 1300 1000 32 0 835051 2100
3500 1300 900 80 0 3481432 2100
3600 1300 1000 32 0 809492 2100
3700 1300 900 80 0 94537 2100
3700 1300 1000 32 0 53886 2100
A 590 600 735 1029 4 15 293818294 0 14239644 970 52 0 1030 58 0
590 950 800 0 2 133804919 590
590 1000 900 0 2 15767131 590
735 1050 900 0 2 9956969 590
735 1100 900 0 2 8380552 590
750 1100 1000 0 2 39652755 590
950 1100 900 0 2 50757992 590
1029 1100 800 0 2 18372483 590
1029 1100 700 1 2 40919455 735
1029 1100 800 0 2 21473345 735
1029 1100 800 1 2 25507185 735
1029 1100 800 4 2 30979147 735
1550 1100 900 4 0 57694315 1200
1600 1100 800 4 0 23166403 1200
1600 1100 900 4 0 15007408 1200
2100 1200 800 4 0 2381175 1200
2100 1200 1000 12 0 51728684 1500
2200 1300 900 4 0 30979091 1200
2200 1200 1000 12 0 5953913 1500
2300 1300 900 4 0 10887341 1200
2300 1200 900 12 0 10528903 1500
2300 1200 1000 12 0 4307889 1500
2300 1100 1000 32 0 1157560 1800
2300 1200 1000 32 0 19672300 1800
2400 1200 800 12 0 11206840 1500
2400 1100 900 32 0 1785608 1800
2400 1100 1000 32 0 3314275 1800
2400 1200 1000 32 0 8376817 1800
2400 1100 1000 32 0 7915148 2100
2400 1100 1000 80 0 4007163 2100
2700 1200 1000 80 0 178622 2100
2800 1200 1000 32 0 2569630 2100
2800 1200 1000 80 0 4220109 2100
2900 1200 1000 32 0 258390 2100
3000 1200 900 80 0 1069944 2100
3000 1200 1000 32 0 3242065 2100
3000 1200 1000 80 0 3020079 2100
3100 1200 900 80 0 1789865 2100
3100 1300 1000 32 0 1146240 2100
3200 1200 900 80 0 330424 2100
3300 1300 1000 32 0 293743 2100
3400 1300 900 80 0 2452580 2100
3400 1300 1000 32 0 1050505 2100
3500 1300 900 80 0 3273007 2100
3600 1300 900 80 0 1052554 2100
3700 1300 900 80 0 151559 2100
A 600 610 722 1012 4 15 286189034 0 13903399 1000 54 0 1030 56 0
600 950 800 0 2 133405309 600
600 1000 900 0 2 19343347 600
722 1050 900 0 2 12608636 600
750 1100 1000 0 2 77180609 600
950 1100 900 0 2 17905298 600
1012 1100 800 0 2 16721007 600
1012 1100 700 1 2 45621818 722
1012 1100 800 0 2 20205114 722
1012 1100 800 1 2 26129421 722
1012 1100 800 4 2 20746061 722
1550 1100 900 4 0 55151671 1200
1600 1100 800 4 0 29529327 1200
1600 1100 900 4 0 27949961 1200
2000 1200 1000 12 0 3227012 1500
2100 1200 1000 12 0 52972875 1500
2200 1300 900 4 0 30217148 1200
2200 1200 1000 12 0 7999093 1500
2300 1300 900 4 0 6609238 1200
2300 1200 900 12 0 8274117 1500
2300 1200 1000 12 0 5661594 1500
2300 1100 1000 32 0 1771897 1800
2300 1200 1000 32 0 18833048 1800
2400 1200 800 12 0 13463949 1500
2400 1100 900 32 0 1710972 1800
2400 1100 1000 32 0 2397666 1800
2400 1200 1000 32 0 5740737 1800
2400 1100 1000 32 0 7544882 2100
2400 1100 1000 80 0 1193930 2100
2800 1200 1000 32 0 1732060 2100
2800 1200 1000 80 0 5318304 2100
2900 1200 1000 32 0 1949139 2100
2900 1200 1000 80 0 2156556 2100
3000 1200 900 80 0 620018 2100
3000 1200 1000 32 0 5557691 2100
3000 1200 1000 80 0 1635348 2100
3100 1200 900 80 0 2624577 2100
3100 1300 1000 32 0 341742 2100
3200 1200 900 80 0 411450 2100
3300 1200 900 80 0 877129 2100
3400 1300 900 80 0 1594902 2100
3500 1300 900 80 0 3515758 2100
3600 1300 900 80 0 852242 2100
3700 1300 900 80 0 152990 2100
A 610 620 707 998 4 15 277813485 0 14523864 1000 52 0 1060 58 0
610 900 700 0 2 15182413 610
610 950 800 0 2 122396138 610
610 1000 900 0 2 18746006 610
707 1050 900 0 2 18194053 610
707 1100 1000 0 2 80014155 610
750 1100 1000 0 2 21790503 610
998 1100 800 0 2 685887 610
998 1100 700 1 2 53993904 707
998 1100 800 0 2 19819013 707
998 1100 800 1 2 24320200 707
998 1100 800 4 2 8111846 707
1550 1100 900 4 0 49008110 1200
1600 1100 800 4 0 32226024 1200
1600 1100 900 4 0 45702223 1200
1600 1100 1000 12 0 12745335 1500
2100 1200 1000 12 0 51815584 1500
2200 1300 900 4 0 31183047 1200
2200 1200 1000 12 0 5557944 1500
2300 1300 900 4 0 753577 1200
2300 1200 900 12 0 9728817 1500
2300 1200 1000 12 0 5682888 1500
2300 1200 1000 32 0 20812770 1800
2400 1200 800 12 0 11583613 1500
2400 1100 900 32 0 2041175 1800
2400 1100 1000 32 0 2119512 1800
2400 1200 1000 32 0 5166612 1800
2400 1100 1000 32 0 8032125 2100
2400 1100 1000 80 0 830168 2100
2800 1200 1000 80 0 5026341 2100
2900 1200 1000 32 0 3769279 2100
2900 1200 1000 80 0 2532834 2100
3000 1200 900 80 0 1146886 2100
3000 1200 1000 32 0 5704562 2100
3000 1200 1000 80 0 1323791 2100
3100 1200 900 80 0 2982345 2100
3200 1200 900 80 0 595089 2100
3300 1200 900 80 0 1293088 2100
3400 1300 900 80 0 1048425 2100
3500 1300 900 80 0 2943703 2100
3600 1300 900 80 0 817481 2100
3700 1300 900 80 0 35210 2100
A 620 630 692 983 4 15 266529884 0 14441235 1030 54 0 1060 56 0
620 800 700 4 2 31534328 620
620 900 700 0 2 14329752 620
620 950 800 0 2 117694036 620
620 1000 900 0 2 18691064 620
692 1000 900 0 2 19992280 620
692 1100 1000 0 2 105101498 620
983 1100 700 0 2 16069542 692
983 1100 700 1 2 48528518 692
983 1100 800 0 2 10924500 692
983 1100 800 1 2 14917530 692
1550 1100 800 4 0 27184470 1200
1550 1100 900 4 0 90174204 1200
1550 1100 1000 12 0 29105124 1500
2100 1200 1000 12 0 43382065 1500
2200 1300 900 4 0 29228480 1200
2200 1200 1000 12 0 6641819 1500
2300 1300 900 4 0 1628665 1200
2300 1200 900 12 0 9041014 1500
2300 1200 1000 12 0 4737405 1500
2300 1200 1000 32 0 20260783 1800
2400 1200 800 12 0 12433969 1500
2400 1100 900 32 0 1576757 1800
2400 1100 1000 32 0 2613361 1800
2400 1200 1000 32 0 5228768 1800
2400 1100 1000 32 0 7712087 2100
2400 1100 1000 80 0 200806 2100
2800 1200 1000 80 0 5124834 2100
2900 1200 1000 32 0 5057318 2100
2900 1200 1000 80 0 2256742 2100
3000 1200 900 80 0 446823 2100
3000 1200 1000 32 0 5081432 2100
3000 1200 1000 80 0 1784140 2100
3100 1200 900 80 0 3213674 2100
3200 1200 900 80 0 1182551 2100
3300 1200 900 80 0 1802371 2100
3400 1300 900 80 0 473774 2100
3500 1300 900 80 0 2615729 2100
3600 1300 900 80 0 793519 2100
3700 1300 900 80 0 63173 2100
A 630 640 681 967 4 15 254940913 0 13635272 1000 50 0 1090 58 0
630 800 700 4 2 76134396 630
630 900 700 0 2 12211512 630
630 950 800 0 2 110360113 630
630 1000 900 0 2 17684207 630
681 1000 900 0 2 21121842 630
681 1100 1000 0 2 111866680 630
967 1100 700 0 2 20818638 681
967 1100 700 1 2 48693327 681
967 1100 800 0 2 9456565 681
1550 1100 800 4 0 35493967 1200
1550 1100 900 4 0 68229440 1200
1550 1100 1000 12 0 30003152 1500
2100 1200 1000 12 0 36261485 1500
2200 1300 900 4 0 21394827 1200
2200 1200 1000 12 0 16637194 1500
2300 1200 900 12 0 9356576 1500
2300 1200 1000 12 0 4762431 1500
2300 1100 1000 32 0 2642393 1800
2300 1200 1000 32 0 18814942 1800
2400 1200 800 12 0 12424093 1500
2400 1100 900 32 0 1702800 1800
2400 1100 1000 32 0 2107549 1800
2400 1200 1000 32 0 4949600 1800
2400 1100 1000 32 0 7227152 2100
2700 1200 1000 32 0 375261 2100
2700 1200 1000 80 0 2473478 2100
2800 1200 1000 32 0 1335158 2100
2800 1200 1000 80 0 3316422 2100
2900 1200 1000 32 0 3539295 2100
2900 1200 1000 80 0 2407206 2100
3000 1200 900 80 0 369585 2100
3000 1200 1000 32 0 4601385 2100
3000 1200 1000 80 0 1900056 2100
3100 1200 900 80 0 2060482 2100
3100 1300 1000 32 0 233091 2100
3200 1200 900 80 0 1380359 2100
3300 1200 900 80 0 2034579 2100
3400 1300 900 80 0 656805 2100
3500 1300 900 80 0 3095459 2100
3600 1300 900 80 0 947042 2100
3700 1300 900 80 0 143291 2100
A 640 650 664 954 4 15 242949399 0 13544214 1030 50 0 1090 56 0
640 800 700 4 2 96948769 640
640 900 700 0 2 11124830 640
640 900 700 1 2 24634109 640
640 950 700 0 2 9401913 640
640 950 800 0 2 81852567 640
640 1000 800 0 2 7615785 640
640 1000 900 0 2 143583156 640
664 1000 900 0 2 30526039 640
954 1100 700 0 2 8786645 664
954 1100 700 1 2 36654643 664
1550 1100 800 4 0 34115455 1200
1550 1100 900 4 0 58817042 1200
1550 1100 1000 12 0 28106771 1500
2100 1200 1000 12 0 29718564 1500
2200 1300 900 4 0 16852647 1200
2200 1200 1000 12 0 21337791 1500
2300 1300 900 4 0 7332484 1200
2300 1200 900 12 0 9560346 1500
2300 1200 1000 12 0 5566054 1500
2300 1100 1000 32 0 3938026 1800
2300 1200 1000 32 0 19835471 1800
2400 1200 800 12 0 11437126 1500
2400 1100 900 32 0 1582258 1800
2400 1100 1000 32 0 2173325 1800
2400 1200 1000 32 0 3821618 1800
2400 1100 1000 32 0 6933979 2100
2700 1200 1000 32 0 1130007 2100
2700 1200 1000 80 0 3111104 2100
2800 1200 1000 32 0 1674171 2100
2800 1200 1000 80 0 3107179 2100
2900 1200 1000 32 0 2473304 2100
2900 1200 1000 80 0 2092306 2100
3000 1200 900 80 0 609262 2100
3000 1200 1000 32 0 4200508 2100
3000 1200 1000 80 0 1665423 2100
3100 1200 900 80 0 2141472 2100
3100 1300 1000 32 0 410570 2100
3200 1200 900 80 0 821874 2100
3200 1300 1000 32 0 327853 2100
3300 1200 900 80 0 1832419 2100
3400 1300 900 80 0 1105455 2100
3500 1300 900 80 0 3094372 2100
3600 1300 900 80 0 1111275 2100
3700 1300 900 80 0 140444 2100
T 448 451 1170 2583 4 10 538418171 0 14810919 870 66 3 1070 68 11
448 900 700 0 3 20421890 448
448 900 800 0 3 60025093 448
1250 1100 900 0 3 43161952 1170
1300 1100 900 1 3 49106008 1170
1300 1100 900 4 3 50799480 1170
2000 1100 800 12 0 12794064 1170
2000 1200 800 4 0 39398405 1170
2000 1200 900 4 0 16749109 1170
2000 1200 900 12 0 49974910 1170
2000 1100 900 12 0 11092095 1500
2000 1100 1000 12 0 2555525 1500
2200 1100 1000 32 0 12709291 1800
2300 1200 900 12 0 6000281 1500
2300 1200 1000 32 0 8814548 1800
2400 1200 800 12 0 5839355 1500
2400 1200 900 12 0 9951495 1500
2400 1100 900 32 0 3534278 1800
2400 1100 1000 32 0 3007609 1800
2400 1200 1000 32 0 6534452 1800
2600 1100 900 32 0 1470282 1800
2700 1200 900 32 0 4623954 1800
2800 1200 1000 32 0 1240095 2100
2800 1200 1000 80 0 3970746 2100
2900 1200 1000 32 0 4361194 2100
2900 1200 1000 80 0 2898671 2100
3000 1200 1000 32 0 3288089 2100
3000 1200 1000 80 0 2262447 2100
3100 1200 900 80 0 3001641 2100
3100 1200 1000 32 0 448668 2100
3200 1200 900 80 0 58748 2100
3300 1200 900 80 0 639112 2100
3400 1300 900 80 0 3796199 2100
3500 1300 900 80 0 1268603 2100
3600 1300 900 80 0 595117 2100
3700 1300 900 80 0 177523 2100
T 451 454 1163 2564 4 10 534533650 0 14693564 880 66 3 1075 67 11
451 900 700 0 3 20019816 451
451 900 800 0 3 59481212 451
451 950 800 0 3 3324221 451
1250 1100 900 0 3 41535865 1163
1350 1100 900 1 3 53696913 1163
1350 1100 900 4 3 56926144 1163
2000 1100 800 12 0 11496744 1163
2000 1200 800 4 0 45859180 1163
2000 1200 900 12 0 51806267 1163
2000 1100 900 12 0 10051393 1500
2000 1100 1000 12 0 5191800 1500
2200 1100 1000 32 0 11142225 1800
2300 1200 900 12 0 5179617 1500
2300 1200 1000 32 0 11149422 1800
2400 1200 800 12 0 9067571 1500
2400 1200 900 12 0 7380474 1500
2400 1100 900 32 0 2745174 1800
2400 1100 1000 32 0 3518476 1800
2400 1200 1000 32 0 6108539 1800
2500 1100 900 32 0 1709023 1800
2600 1100 900 32 0 1873629 1800
2700 1200 900 32 0 2475938 1800
2800 1200 1000 32 0 2092321 2100
2800 1200 1000 80 0 3895874 2100
2900 1200 900 32 0 1061968 1800
2900 1200 1000 32 0 2823416 2100
2900 1200 1000 80 0 3191951 2100
3000 1200 900 80 0 1093456 2100
3000 1200 1000 32 0 3447267 2100
3000 1200 1000 80 0 1251867 2100
3100 1300 900 32 0 264166 1800
3100 1200 900 80 0 2486135 2100
3100 1200 1000 32 0 182039 2100
3300 1200 900 80 0 736566 2100
3400 1300 900 80 0 4261666 2100
3500 1300 900 80 0 1288382 2100
3600 1300 900 80 0 583627 2100
3700 1300 900 80 0 172465 2100
T 454 457 1157 2547 4 10 529720653 0 14760437 875 65 3 1080 67 11
454 900 700 0 3 20274999 454
454 900 800 0 3 61099875 454
454 950 800 0 3 3590803 454
1200 1100 900 0 3 41538250 1157
1350 1100 900 1 3 53999292 1157
1350 1100 900 4 3 57603062 1157
2000 1100 800 12 0 12373590 1157
2000 1200 800 4 0 46475309 1157
2000 1200 900 12 0 51752060 1157
2000 1100 900 12 0 11370501 1500
2000 1100 1000 12 0 4046495 1500
2200 1100 1000 32 0 9819482 1800
2300 1200 900 12 0 3732286 1500
2300 1200 1000 32 0 13896535 1800
2400 1200 900 12 0 16660633 1500
2400 1100 900 32 0 3081987 1800
2400 1100 1000 32 0 3643519 1800
2400 1200 1000 32 0 5692511 1800
2500 1100 900 32 0 895694 1800
2547 1100 900 32 0 741005 1800
2600 1100 900 32 0 1673568 1800
2700 1200 900 32 0 2501816 1800
2800 1200 1000 32 0 1613857 2100
2800 1200 1000 80 0 4194503 2100
2900 1200 1000 32 0 4208597 2100
2900 1200 1000 80 0 2897711 2100
3000 1200 1000 32 0 3511396 2100
3000 1200 1000 80 0 2320519 2100
3100 1300 900 32 0 230055 1800
3100 1200 900 80 0 2630540 2100
3100 1200 1000 32 0 195437 2100
3200 1200 900 80 0 26275 2100
3300 1200 900 80 0 738260 2100
3400 1300 900 80 0 4242486 2100
3500 1300 900 80 0 1283460 2100
3600 1300 900 80 0 565675 2100
3700 1300 900 80 0 196887 2100
T 457 458 1154 2541 4 10 523527536 0 14785668 880 66 3 1085 68 11
457 900 700 0 3 20029076 457
457 900 800 0 3 62252170 457
457 950 800 0 3 3601607 457
1200 1100 900 0 3 41380060 1154
1350 1100 900 1 3 53983247 1154
1350 1100 900 4 3 57915612 1154
2000 1100 800 12 0 11408720 1154
2000 1200 800 4 0 46433202 1154
2000 1200 900 12 0 52456707 1154
2000 1100 900 12 0 9111254 1500
2000 1100 1000 12 0 5980012 1500
2200 1100 1000 32 0 10734584 1800
2300 1200 900 12 0 6978580 1500
2300 1200 1000 32 0 9034829 1800
2400 1200 800 12 0 9898195 1500
2400 1200 900 12 0 5708019 1500
2400 1100 900 32 0 3335147 1800
2400 1100 1000 32 0 3108737 1800
2400 1200 1000 32 0 8385480 1800
2500 1100 900 32 0 1086875 1800
2541 1100 900 32 0 1098461 1800
2600 1100 900 32 0 1423596 1800
2700 1200 900 32 0 2621765 1800
2800 1200 1000 32 0 1348780 2100
2800 1200 1000 80 0 4523415 2100
2900 1200 1000 32 0 4463425 2100
2900 1200 1000 80 0 2631047 2100
3000 1200 1000 32 0 3479386 2100
3000 1200 1000 80 0 2294339 2100
3100 1300 900 32 0 206945 1800
3100 1200 900 80 0 2604977 2100
3100 1200 1000 32 0 166892 2100
3200 1200 900 80 0 28698 2100
3300 1200 900 80 0 795572 2100
3400 1300 900 80 0 4211220 2100
3500 1300 900 80 0 1271513 2100
3600 1300 900 80 0 609453 2100
3700 1300 900 80 0 174090 2100
T 458 461 1147 2523 4 10 521149683 0 14715968 890 66 3 1090 67 11
458 900 700 0 3 20212521 458
458 900 800 0 3 62487636 458
458 950 800 0 3 4479531 458
1200 1100 900 0 3 41186370 1147
1350 1100 900 1 3 54260714 1147
1350 1100 900 4 3 58892415 1147
2000 1100 800 12 0 10951681 1147
2000 1200 800 4 0 46368518 1147
2000 1200 900 12 0 53317830 1147
2000 1100 900 12 0 9483917 1500
2000 1100 1000 12 0 6447101 1500
2200 1100 1000 32 0 10423492 1800
2300 1200 900 12 0 5468906 1500
2300 1200 1000 32 0 12297067 1800
2400 1200 800 12 0 8943427 1500
2400 1200 900 12 0 7373313 1500
2400 1100 900 32 0 3378439 1800
2400 1100 1000 32 0 3525303 1800
2400 1200 1000 32 0 5889465 1800
2500 1100 900 32 0 334328 1800
2523 1100 900 32 0 905342 1800
2600 1100 900 32 0 1807002 1800
2700 1200 900 32 0 2668251 1800
2800 1200 1000 32 0 1515145 2100
2800 1200 1000 80 0 4258731 2100
2900 1200 1000 32 0 4424032 2100
2900 1200 1000 80 0 2948007 2100
3000 1200 900 80 0 939953 2100
3000 1200 1000 32 0 3357490 2100
3000 1200 1000 80 0 1375000 2100
3100 1300 900 32 0 201615 1800
3100 1200 900 80 0 2441858 2100
3100 1200 1000 32 0 237922 2100
3200 1200 900 80 0 18568 2100
3300 1200 900 80 0 845961 2100
3400 1300 900 80 0 4321617 2100
3500 1300 900 80 0 1274460 2100
3600 1300 900 80 0 590321 2100
3700 1300 900 80 0 173965 2100
T 461 464 1140 2506 4 10 514031305 0 14855941 895 66 3 1075 68 10
461 900 700 0 3 19998443 461
461 900 800 0 3 64789109 461
461 950 800 0 3 4225766 461
1200 1100 900 0 3 40363149 1140
1350 1100 900 1 3 54888837 1140
1350 1100 900 4 3 59875444 1140
2000 1100 800 12 0 7662327 1140
2000 1200 800 4 0 46356159 1140
2000 1200 900 12 0 53287943 1140
2000 1100 900 12 0 9914058 1500
2000 1100 1000 12 0 10709079 1500
2200 1100 1000 32 0 7932337 1800
2300 1200 900 12 0 4156286 1500
2300 1200 1000 32 0 14485250 1800
2400 1200 800 12 0 9906671 1500
2400 1200 900 12 0 7420661 1500
2400 1100 900 32 0 3663137 1800
2400 1100 1000 32 0 3179503 1800
2400 1200 1000 32 0 5511763 1800
2506 1100 900 32 0 1210807 1800
2600 1100 900 32 0 1667593 1800
2700 1200 900 32 0 2732196 1800
2800 1200 1000 32 0 1612235 2100
2800 1200 1000 80 0 3856200 2100
2900 1200 1000 32 0 4308472 2100
2900 1200 1000 80 0 3211885 2100
3000 1200 1000 32 0 3722611 2100
3000 1200 1000 80 0 2317952 2100
3100 1300 900 32 0 197032 1800
3100 1200 900 80 0 2900841 2100
3100 1200 1000 32 0 51894 2100
3200 1200 900 80 0 63714 2100
3300 1200 900 80 0 849307 2100
3400 1300 900 80 0 3847115 2100
3500 1300 900 80 0 1334185 2100
3600 1300 900 80 0 562386 2100
3700 1300 900 80 0 192680 2100
T 464 467 1134 2490 4 10 507057668 0 14661356 895 65 3 1080 68 10
464 900 700 0 3 19734979 464
464 900 800 0 3 66040751 464
464 950 800 0 3 4892622 464
1200 1100 900 0 3 42053235 1134
1350 1100 800 1 3 30942338 1134
1350 1100 900 1 3 32608355 1134
1350 1100 900 4 3 47341886 1134
2000 1100 800 12 0 7237086 1134
2000 1200 800 4 0 50476361 1134
2000 1200 900 12 0 52879283 1134
2000 1100 900 12 0 11612080 1500
2000 1100 1000 12 0 8685702 1500
2200 1100 1000 32 0 8708339 1800
2300 1200 900 12 0 5184282 1500
2300 1200 1000 32 0 13965432 1800
2400 1200 800 12 0 5601420 1500
2400 1200 900 12 0 10654201 1500
2400 1100 900 32 0 3598992 1800
2400 1100 1000 32 0 3301231 1800
2400 1200 1000 32 0 6228586 1800
2600 1100 900 32 0 1415614 1800
2700 1200 900 32 0 4319842 1800
2800 1200 1000 32 0 1677610 2100
2800 1200 1000 80 0 4608186 2100
2900 1200 1000 32 0 3783523 2100
2900 1200 1000 80 0 2587055 2100
3000 1200 1000 32 0 3262236 2100
3000 1200 1000 80 0 2281200 2100
3100 1300 900 32 0 329565 1800
3100 1200 900 80 0 2422328 2100
3100 1200 1000 32 0 375815 2100
3200 1200 900 80 0 64521 2100
3300 1200 900 80 0 855390 2100
3400 1300 900 80 0 4274757 2100
3500 1300 900 80 0 1338980 2100
3600 1300 900 80 0 599925 2100
3700 1300 900 80 0 187620 2100
T 467 468 1131 2484 4 10 500446749 0 14695926 900 66 3 1080 67 10
467 900 700 0 3 19735042 467
467 900 800 0 3 67016426 467
467 950 800 0 3 4881100 467
1200 1100 900 0 3 40565532 1131
1350 1100 800 1 3 31195051 1131
1350 1100 900 1 3 33250526 1131
1350 1100 900 4 3 47455315 1131
2000 1100 800 12 0 7391836 1131
2000 1200 800 4 0 50644254 1131
2000 1200 900 12 0 53108288 1131
2000 1100 900 12 0 9141601 1500
2000 1100 1000 12 0 10457600 1500
2200 1100 1000 32 0 8514533 1800
2300 1200 900 12 0 6437886 1500
2300 1200 1000 32 0 12242386 1800
2400 1200 800 12 0 9089740 1500
2400 1200 900 12 0 6645723 1500
2400 1100 900 32 0 3143761 1800
2400 1100 1000 32 0 3470007 1800
2400 1200 1000 32 0 7607829 1800
2600 1100 900 32 0 1627118 1800
2700 1200 900 32 0 4646438 1800
2800 1200 1000 32 0 1725918 2100
2800 1200 1000 80 0 4393911 2100
2900 1200 1000 32 0 3745695 2100
2900 1200 1000 80 0 2750962 2100
3000 1200 1000 32 0 3254844 2100
3000 1200 1000 80 0 2241871 2100
3100 1300 900 32 0 183142 1800
3100 1200 900 80 0 2472418 2100
3100 1200 1000 32 0 376565 2100
3200 1200 900 80 0 7238 2100
3300 1200 900 80 0 851330 2100
3400 1300 900 80 0 4302075 2100
3500 1300 900 80 0 1325866 2100
3600 1300 900 80 0 603665 2100
3700 1300 900 80 0 173739 2100
T 468 471 1125 2468 4 10 498852357 0 14789467 895 65 2 1090 68 10
468 900 700 0 3 19896824 468
468 900 800 0 3 68467410 468
468 950 800 0 3 5048369 468
1200 1100 900 0 3 40066584 1125
1350 1100 800 1 3 31542023 1125
1350 1100 900 1 3 33931348 1125
1350 1100 900 4 3 48100609 1125
2000 1200 800 4 0 50790492 1125
2000 1200 900 12 0 54930292 1125
2000 1100 900 12 0 10838388 1500
2000 1100 1000 12 0 15802098 1500
2200 1100 1000 32 0 5822115 1800
2300 1200 900 12 0 3446449 1500
2300 1200 1000 32 0 17566691 1800
2400 1200 900 12 0 16876326 1500
2400 1100 900 32 0 2788290 1800
2400 1100 1000 32 0 3685322 1800
2400 1200 1000 32 0 5723083 1800
2600 1100 900 32 0 1670439 1800
2700 1200 900 32 0 4726561 1800
2800 1200 1000 32 0 1724105 2100
2800 1200 1000 80 0 4143130 2100
2900 1200 1000 32 0 3733699 2100
2900 1200 1000 80 0 2838957 2100
3000 1200 1000 32 0 3200342 2100
3000 1200 1000 80 0 2371228 2100
3100 1300 900 32 0 45357 1800
3100 1200 900 80 0 2628045 2100
3100 1200 1000 32 0 606311 2100
3200 1200 900 80 0 44704 2100
3300 1200 900 80 0 870782 2100
3400 1300 900 80 0 4034763 2100
3500 1300 900 80 0 1341028 2100
3600 1300 900 80 0 560586 2100
3700 1300 900 80 0 200530 2100
T 471 474 1119 2452 4 15 492804296 0 14691112 895 65 2 1095 68 10
471 900 700 0 3 19299630 471
471 900 800 0 3 66390113 471
471 950 800 0 3 9673988 471
1150 1100 900 0 3 40837219 1119
1350 1100 800 1 3 34129623 1119
1350 1100 900 1 3 31205209 1119
1350 1100 900 4 3 49338883 1119
2000 1200 800 4 0 49839754 1119
2000 1200 900 12 0 55229186 1119
2000 1100 900 12 0 9339600 1500
2000 1100 1000 12 0 15618808 1500
2200 1100 1000 32 0 7703753 1800
2300 1200 900 12 0 6760218 1500
2300 1200 1000 32 0 12990923 1800
2400 1200 800 12 0 8600621 1500
2400 1200 900 12 0 6831814 1500
2400 1100 900 32 0 2545076 1800
2400 1100 1000 32 0 3094709 1800
2400 1200 1000 32 0 7657981 1800
2452 1100 900 32 0 1475130 1800
2600 1100 900 32 0 1928112 1800
2600 1100 1000 32 0 867335 2100
2700 1200 900 32 0 3723356 1800
2800 1200 1000 32 0 1064099 2100
2800 1200 1000 80 0 4775243 2100
2900 1200 1000 32 0 4130253 2100
2900 1200 1000 80 0 2408738 2100
3000 1200 1000 32 0 3086112 2100
3000 1200 1000 80 0 2265558 2100
3100 1200 900 80 0 2435152 2100
3100 1200 1000 32 0 517344 2100
3200 1200 900 80 0 37681 2100
3300 1200 900 80 0 875010 2100
3400 1300 900 80 0 4268665 2100
3500 1300 900 80 0 1322725 2100
3600 1300 900 80 0 608561 2100
3700 1300 900 80 0 176307 2100
T 474 477 1113 2436 4 15 486855971 0 14582123 895 66 2 1100 67 10
474 900 700 0 3 19463848 474
474 900 800 0 3 71216193 474
474 950 800 0 3 6788021 474
1150 1100 900 0 3 40237606 1113
1350 1100 800 1 3 34373277 1113
1350 1100 900 1 3 31693849 1113
1350 1100 900 4 3 50650410 1113
2000 1200 800 4 0 48591860 1113
2000 1200 900 12 0 50910533 1113
2000 1100 900 12 0 9207485 1500
2000 1100 1000 12 0 12319020 1500
2000 1200 1000 12 0 7549668 1500
2200 1100 1000 32 0 8262759 1800
2300 1200 900 12 0 7024576 1500
2300 1200 1000 32 0 13327224 1800
2400 1200 900 12 0 6163053 1500
2400 1200 1000 32 0 1425208 1800
2436 1200 800 12 0 9628987 1500
2436 1100 900 32 0 4319051 1800
2436 1100 1000 32 0 2753130 1800
2436 1200 1000 32 0 6175609 1800
2600 1100 900 32 0 1008908 1800
2600 1100 1000 32 0 1611272 2100
2700 1200 1000 32 0 2743741 2100
2700 1200 1000 80 0 397480 2100
2800 1200 1000 32 0 762548 2100
2800 1200 1000 80 0 4744489 2100
2900 1200 1000 32 0 4270658 2100
2900 1200 1000 80 0 2195804 2100
3000 1200 1000 32 0 3012198 2100
3000 1200 1000 80 0 2240012 2100
3100 1200 900 80 0 2465454 2100
3100 1200 1000 32 0 512645 2100
3300 1200 900 80 0 817483 2100
3400 1300 900 80 0 4254729 2100
3500 1300 900 80 0 1466103 2100
3600 1300 900 80 0 667536 2100
3700 1300 900 80 0 145183 2100
T 477 478 1111 2431 4 15 480517998 0 14572398 895 66 2 1105 68 10
477 900 700 0 3 19649186 477
477 900 800 0 3 71470603 477
477 950 800 0 3 7334975 477
1150 1100 900 0 3 38037135 1111
1350 1100 800 1 3 34422409 1111
1350 1100 900 1 3 32953343 1111
1350 1100 900 4 3 50272576 1111
2000 1200 800 4 0 49134534 1111
2000 1200 900 12 0 51353591 1111
2000 1100 900 12 0 12062024 1500
2000 1100 1000 12 0 9202311 1500
2000 1200 1000 12 0 7962655 1500
2200 1100 1000 32 0 7460888 1800
2300 1200 900 12 0 7026274 1500
2300 1200 1000 32 0 13643893 1800
2400 1200 900 12 0 5013762 1500
2431 1200 800 12 0 10913993 1500
2431 1100 900 32 0 3687562 1800
2431 1100 1000 32 0 3055557 1800
2431 1200 1000 32 0 7478742 1800
2600 1100 1000 32 0 2394782 2100
2700 1200 900 32 0 2418543 1800
2700 1200 1000 32 0 909892 2100
2700 1200 1000 80 0 155532 2100
2800 1200 1000 32 0 768824 2100
2800 1200 1000 80 0 4966515 2100
2900 1200 1000 32 0 4390117 2100
2900 1200 1000 80 0 2150114 2100
3000 1200 1000 32 0 2970940 2100
3000 1200 1000 80 0 2245041 2100
3100 1200 900 80 0 2485621 2100
3100 1200 1000 32 0 564723 2100
3300 1200 900 80 0 900360 2100
3400 1300 900 80 0 4114652 2100
3500 1300 900 80 0 1470979 2100
3600 1300 900 80 0 674114 2100
3700 1300 900 80 0 170553 2100
T 478 481 1105 2415 4 15 479062753 0 14764582 900 65 2 1110 67 10
478 900 700 0 3 19523251 478
478 900 800 0 3 54110893 478
478 950 800 0 3 6953893 478
478 1000 900 0 3 19125023 478
1150 1100 900 0 3 38505226 1105
1350 1100 800 1 3 34223441 1105
1350 1100 900 1 3 33320437 1105
1350 1100 900 4 3 49185462 1105
2000 1200 800 4 0 52003938 1105
2000 1200 900 12 0 51385899 1105
2000 1100 900 12 0 10874878 1500
2000 1100 1000 12 0 10816603 1500
2000 1200 1000 12 0 7553265 1500
2200 1100 1000 32 0 8676131 1800
2300 1200 900 12 0 7545442 1500
2300 1200 1000 32 0 13929505 1800
2400 1200 900 12 0 1113073 1500
2400 1100 1000 32 0 2555003 1800
2415 1200 800 12 0 10723468 1500
2415 1200 900 12 0 3266177 1500
2415 1100 900 32 0 3128932 1800
2415 1100 1000 32 0 829451 1800
2415 1200 1000 32 0 5596139 1800
2600 1100 900 32 0 917369 1800
2600 1100 1000 32 0 1235209 2100
2700 1200 900 32 0 4568510 1800
2700 1200 1000 80 0 122190 2100
2800 1200 1000 32 0 434605 2100
2800 1200 1000 80 0 4946071 2100
2900 1200 1000 32 0 4469846 2100
2900 1200 1000 80 0 2146347 2100
3000 1200 1000 32 0 3060601 2100
3000 1200 1000 80 0 2349337 2100
3100 1200 900 80 0 2673233 2100
3100 1200 1000 32 0 587403 2100
3300 1200 900 80 0 892552 2100
3400 1300 900 80 0 3974904 2100
3500 1300 900 80 0 1348848 2100
3600 1300 900 80 0 649072 2100
3700 1300 900 80 0 169011 2100
T 481 484 1098 2400 4 15 473311123 0 14568028 910 66 2 1115 67 10
481 900 700 0 3 20051328 481
481 900 800 0 3 36152855 481
481 950 800 0 3 7151052 481
481 1000 900 0 3 39396606 481
1150 1100 900 0 3 37409073 1098
1350 1100 800 1 3 33419051 1098
1350 1100 800 4 3 12174660 1098
1350 1100 900 1 3 34433086 1098
1350 1100 900 4 3 43532880 1098
1900 1100 800 12 0 11923054 1098
1900 1200 800 4 0 41376711 1098
1900 1200 900 12 0 51007142 1098
1900 1100 900 12 0 10692859 1500
1900 1100 1000 12 0 9816459 1500
2200 1200 900 12 0 9856546 1500
2200 1100 1000 32 0 5580693 1800
2300 1200 900 12 0 5859171 1500
2300 1200 1000 32 0 18274129 1800
2400 1200 900 12 0 13304035 1500
2400 1100 900 32 0 1585518 1800
2400 1100 1000 32 0 3244784 1800
2400 1200 1000 32 0 5913801 1800
2500 1100 900 32 0 1010608 1800
2600 1100 900 32 0 2321626 1800
2600 1200 900 32 0 2015410 1800
2700 1200 900 32 0 3036971 1800
2800 1200 1000 32 0 1381419 2100
2800 1200 1000 80 0 3968024 2100
2900 1200 1000 32 0 4522043 2100
2900 1200 1000 80 0 3418123 2100
3000 1200 900 80 0 847267 2100
3000 1200 1000 32 0 2529919 2100
3000 1200 1000 80 0 1653259 2100
3100 1200 900 80 0 1615254 2100
3200 1300 1000 32 0 315263 2100
3300 1200 900 80 0 1397177 2100
3300 1300 900 80 0 714777 2100
3400 1300 900 80 0 3658823 2100
3500 1300 900 80 0 1272422 2100
3600 1300 900 80 0 732992 2100
3700 1300 900 80 0 169820 2100
T 484 487 1092 2384 4 15 467685282 0 14549181 915 65 2 1125 68 10
484 900 700 0 3 19277998 484
484 900 800 0 3 6182177 484
484 950 800 0 3 6955139 484
484 1000 900 0 3 71183938 484
1150 1100 900 0 3 36119828 1092
1350 1100 800 1 3 33720805 1092
1350 1100 800 4 3 15097809 1092
1350 1100 900 1 3 35956799 1092
1350 1100 900 4 3 40735457 1092
1900 1100 800 12 0 8819615 1092
1900 1200 800 4 0 41687680 1092
1900 1200 900 12 0 51796363 1092
1900 1100 900 12 0 9258547 1500
1900 1100 1000 12 0 14806450 1500
2100 1100 900 12 0 1017633 1500
2200 1200 900 12 0 7745848 1500
2200 1100 1000 32 0 9943940 1800
2300 1200 900 12 0 5821563 1500
2300 1200 1000 32 0 14638387 1800
2384 1200 900 12 0 2981347 1500
2384 1100 1000 32 0 2129732 1800
2400 1200 900 12 0 10667955 1500
2400 1100 900 32 0 1337076 1800
2400 1100 1000 32 0 1503926 1800
2400 1200 1000 32 0 5271400 1800
2500 1100 900 32 0 1067075 1800
2600 1100 900 32 0 1484213 1800
2600 1200 900 32 0 2125134 1800
2600 1100 1000 32 0 173238 2100
2700 1200 900 32 0 3617656 1800
2800 1200 1000 32 0 1010929 2100
2800 1200 1000 80 0 4276171 2100
2900 1200 1000 32 0 4866918 2100
2900 1200 1000 80 0 3170415 2100
3000 1200 1000 32 0 2644059 2100
3000 1200 1000 80 0 2487235 2100
3100 1200 900 80 0 1629724 2100
3200 1200 900 80 0 7616 2100
3200 1300 1000 32 0 90767 2100
3300 1200 900 80 0 1442903 2100
3300 1300 900 80 0 740251 2100
3400 1300 900 80 0 3649173 2100
3500 1300 900 80 0 1286192 2100
3600 1300 900 80 0 716380 2100
3700 1300 900 80 0 171584 2100
T 487 488 1090 2380 4 15 461601105 0 14572634 915 65 2 1125 67 10
487 900 700 0 3 18957721 487
487 900 800 0 3 5498753 487
487 950 800 0 3 7515082 487
487 1000 900 0 3 71957863 487
1150 1100 900 0 3 36630680 1090
1350 1100 800 1 3 34173284 1090
1350 1100 800 4 3 16375048 1090
1350 1100 900 1 3 34666544 1090
1350 1100 900 4 3 40006306 1090
1900 1100 800 12 0 10758481 1090
1900 1200 800 4 0 41320417 1090
1900 1200 900 12 0 50254061 1090
1900 1100 900 12 0 11918853 1500
1900 1100 1000 12 0 11710531 1500
2100 1100 900 12 0 868705 1500
2200 1200 900 12 0 7999652 1500
2200 1100 1000 32 0 10047316 1800
2300 1200 900 12 0 5931361 1500
2300 1200 1000 32 0 14148928 1800
2380 1200 900 12 0 2613052 1500
2380 1100 1000 32 0 3016835 1800
2400 1200 900 12 0 10875846 1500
2400 1100 900 32 0 2167155 1800
2400 1200 1000 32 0 5551600 1800
2500 1100 900 32 0 1160873 1800
2600 1100 900 32 0 1471797 1800
2600 1200 900 32 0 1912453 1800
2600 1100 1000 32 0 603611 2100
2700 1200 900 32 0 3453136 1800
2800 1200 1000 32 0 982606 2100
2800 1200 1000 80 0 4098413 2100
2900 1200 1000 32 0 4815711 2100
2900 1200 1000 80 0 3355473 2100
3000 1200 900 80 0 848313 2100
3000 1200 1000 32 0 2573338 2100
3000 1200 1000 80 0 1627493 2100
3100 1200 900 80 0 1596440 2100
3200 1300 1000 32 0 117485 2100
3300 1200 900 80 0 1383816 2100
3300 1300 900 80 0 758264 2100
3300 1300 1000 32 0 19587 2100
3400 1300 900 80 0 3652641 2100
3500 1300 900 80 0 1297180 2100
3600 1300 900 80 0 719733 2100
3700 1300 900 80 0 168455 2100
T 488 491 1084 2365 4 15 460250945 0 14589011 915 64 2 1105 67 9
488 900 700 0 3 18898374 488
488 900 800 0 3 6373434 488
488 950 800 0 3 7076110 488
488 1000 900 0 3 73461032 488
1150 1100 900 0 3 36777885 1084
1350 1100 800 1 3 34035988 1084
1350 1100 800 4 3 16464097 1084
1350 1100 900 1 3 35159216 1084
1350 1100 900 4 3 40317327 1084
1900 1100 800 12 0 9726916 1084
1900 1200 800 4 0 41590192 1084
1900 1200 900 12 0 51514083 1084
1900 1100 900 12 0 9225923 1500
1900 1100 1000 12 0 14836113 1500
2200 1200 900 12 0 9532791 1500
2200 1100 1000 32 0 8123700 1800
2300 1200 900 12 0 4079416 1500
2300 1200 1000 32 0 13706556 1800
2365 1200 900 12 0 3294824 1500
2365 1100 1000 32 0 2889568 1800
2365 1200 1000 32 0 2758351 1800
2400 1200 900 12 0 11235342 1500
2400 1100 900 32 0 2031136 1800
2400 1100 1000 32 0 935236 1800
2400 1200 1000 32 0 4662964 1800
2500 1100 900 32 0 952071 1800
2600 1100 900 32 0 2254639 1800
2600 1200 900 32 0 1503615 1800
2700 1200 900 32 0 3457630 1800
2800 1200 1000 32 0 946337 2100
2800 1200 1000 80 0 4297273 2100
2900 1200 1000 32 0 4993813 2100
2900 1200 1000 80 0 3177367 2100
3000 1200 900 80 0 472070 2100
3000 1200 1000 32 0 2593693 2100
3000 1200 1000 80 0 2017475 2100
3100 1200 900 80 0 1558007 2100
3200 1200 900 80 0 122875 2100
3200 1300 1000 32 0 48945 2100
3300 1200 900 80 0 1231844 2100
3300 1300 900 80 0 770444 2100
3400 1300 900 80 0 3750481 2100
3500 1300 900 80 0 1287772 2100
3600 1300 900 80 0 701770 2100
3700 1300 900 80 0 172574 2100
T 491 494 1078 2351 4 15 454773207 0 14621279 920 64 2 1110 67 9
491 900 700 0 3 19028915 491
491 950 800 0 3 12747369 491
491 1000 900 0 3 76148541 491
1150 1100 900 0 3 36644306 1078
1350 1100 800 1 3 34633901 1078
1350 1100 800 4 3 16388932 1078
1350 1100 900 1 3 34756688 1078
1350 1100 900 4 3 40156849 1078
1900 1100 800 12 0 11444351 1078
1900 1200 800 4 0 41998869 1078
1900 1200 900 12 0 50454318 1078
1900 1100 900 12 0 11849005 1500
1900 1100 1000 12 0 11736629 1500
2200 1200 900 12 0 9010216 1500
2200 1100 1000 32 0 10167030 1800
2300 1200 900 12 0 7146642 1500
2300 1200 1000 32 0 5204783 1800
2351 1200 900 12 0 2663025 1500
2351 1100 1000 32 0 2782107 1800
2351 1200 1000 32 0 8957044 1800
2400 1200 900 12 0 9348304 1500
2400 1100 900 32 0 3599797 1800
2400 1100 1000 32 0 569642 1800
2400 1200 1000 32 0 4975978 1800
2500 1100 900 32 0 1109802 1800
2600 1100 900 32 0 3098119 1800
2700 1200 900 32 0 3313836 1800
2800 1200 1000 32 0 1055100 2100
2800 1200 1000 80 0 4073358 2100
2900 1200 900 32 0 4646 1800
2900 1200 1000 32 0 5019449 2100
2900 1200 1000 80 0 3262064 2100
3000 1200 900 80 0 645212 2100
3000 1200 1000 32 0 2473484 2100
3000 1200 1000 80 0 1813320 2100
3100 1200 900 80 0 1517542 2100
3200 1200 900 80 0 84612 2100
3200 1300 1000 32 0 114501 2100
3300 1200 900 80 0 1273450 2100
3300 1300 900 80 0 852323 2100
3400 1300 900 80 0 3711690 2100
3500 1300 900 80 0 1286450 2100
3600 1300 900 80 0 715316 2100
3700 1300 900 80 0 138179 2100
T 494 510 1047 2275 4 15 452771329 0 14526243 910 64 0 1150 68 9
494 900 700 0 3 20521957 494
494 950 800 0 3 12671581 494
494 1000 900 0 3 86091953 494
1100 1100 900 0 3 34624328 1047
1350 1100 800 1 3 38950144 1047
1350 1100 800 4 3 16292496 1047
1350 1100 900 1 3 33553097 1047
1350 1100 900 4 3 44864918 1047
1900 1200 800 4 0 43773791 1047
1900 1200 1000 12 0 56919441 1200
1900 1100 900 12 0 9480816 1500
1900 1100 1000 12 0 18352687 1500
2200 1200 900 12 0 9766256 1500
2200 1100 1000 32 0 3973813 1800
2275 1200 900 12 0 1481920 1500
2275 1200 1000 32 0 5871328 1800
2300 1200 900 12 0 9041061 1500
2300 1100 1000 32 0 2401011 1800
2300 1200 1000 32 0 14410458 1800
2400 1200 900 12 0 9266830 1500
2400 1100 900 32 0 3761961 1800
2400 1100 1000 32 0 2152236 1800
2400 1200 1000 32 0 4212902 1800
2600 1100 900 32 0 4003308 1800
2700 1200 900 32 0 3227272 1800
2800 1200 1000 32 0 1057277 2100
2800 1200 1000 80 0 3221741 2100
2900 1200 900 32 0 132696 1800
2900 1200 1000 32 0 4952326 2100
2900 1200 1000 80 0 4306950 2100
3000 1200 900 80 0 1254014 2100
3000 1200 1000 32 0 2033644 2100
3000 1200 1000 80 0 1314893 2100
3100 1200 900 80 0 1087101 2100
3200 1200 900 80 0 753834 2100
3200 1300 1000 32 0 261328 2100
3300 1200 900 80 0 1486249 2100
3300 1300 900 80 0 854812 2100
3400 1300 900 80 0 3061008 2100
3500 1300 900 80 0 1390596 2100
3600 1300 900 80 0 765742 2100
3700 1300 900 80 0 131492 2100
T 510 526 1019 2208 4 15 425494653 0 14540331 940 64 0 1150 66 8
510 900 700 0 3 19203429 510
510 950 800 0 3 12389223 510
510 1000 900 0 3 97787494 510
1050 1100 900 0 3 39720610 1019
1400 1100 800 1 3 70035845 1019
1400 1100 800 4 3 14447295 1019
1400 1100 900 4 3 47655941 1019
1900 1200 800 4 0 41987171 1019
1900 1100 900 12 0 8881002 1200
1900 1200 1000 12 0 55726038 1200
1900 1100 900 12 0 744773 1500
1900 1100 1000 12 0 18331338 1500
2200 1100 1000 32 0 2107892 1800
2208 1200 900 12 0 5897359 1500
2208 1200 1000 12 0 7150707 1500
2208 1100 1000 32 0 5842321 1800
2300 1200 900 12 0 9829451 1500
2300 1100 1000 32 0 2059428 1800
2300 1200 1000 32 0 16117102 1800
2400 1200 900 12 0 9134143 1500
2400 1100 900 32 0 3476469 1800
2400 1100 1000 32 0 2191315 1800
2400 1200 1000 32 0 4457085 1800
2500 1100 900 32 0 756118 1800
2600 1100 900 32 0 1799396 1800
2700 1200 900 32 0 4798805 1800
2800 1200 1000 32 0 472926 2100
2800 1200 1000 80 0 3771870 2100
2900 1200 1000 32 0 5491969 2100
2900 1200 1000 80 0 3718704 2100
3000 1200 900 80 0 1492513 2100
3000 1200 1000 32 0 2189338 2100
3000 1200 1000 80 0 1367300 2100
3100 1200 900 80 0 589807 2100
3200 1200 900 80 0 1150876 2100
3200 1300 1000 32 0 276523 2100
3300 1200 900 80 0 1598630 2100
3300 1300 900 80 0 694132 2100
3400 1300 900 80 0 3043000 2100
3500 1300 900 80 0 1313055 2100
3600 1300 900 80 0 765912 2100
3700 1300 900 80 0 126711 2100
T 526 542 990 2141 4 15 400585984 0 14427697 970 64 0 1180 64 8
526 900 700 0 3 23871896 526
526 950 800 0 3 12974805 526
526 1000 900 0 3 110162157 526
1000 1100 900 0 3 25770992 990
1400 1100 800 1 3 81138652 990
1400 1100 800 4 3 92960200 990
1800 1100 900 12 0 80045525 1200
1800 1100 1000 12 0 13290447 1500
2141 1200 1000 12 0 2708125 1500
2200 1200 900 12 0 5731801 1500
2200 1200 1000 12 0 12231843 1500
2200 1100 1000 32 0 3490636 1800
2300 1200 900 12 0 10392195 1500
2300 1100 1000 32 0 2693719 1800
2300 1200 1000 32 0 18469644 1800
2400 1200 900 12 0 9549184 1500
2400 1100 900 32 0 4462581 1800
2400 1100 1000 32 0 1288353 1800
2400 1200 1000 32 0 4004315 1800
2600 1100 900 32 0 1997642 1800
2700 1200 900 32 0 4829270 1800
2700 1200 1000 80 0 2368942 2100
2800 1200 1000 32 0 184240 2100
2800 1200 1000 80 0 3584613 2100
2900 1200 1000 32 0 5254508 2100
2900 1200 1000 80 0 2189936 2100
3000 1200 900 80 0 839904 2100
3000 1200 1000 32 0 1742122 2100
3000 1200 1000 80 0 1683622 2100
3100 1200 900 80 0 1375291 2100
3200 1200 900 80 0 681884 2100
3200 1300 1000 32 0 933858 2100
3300 1200 900 80 0 2321453 2100
3300 1300 900 80 0 710394 2100
3400 1300 900 80 0 2592316 2100
3500 1300 900 80 0 1196967 2100
3600 1300 900 80 0 786912 2100
3700 1300 900 80 0 120745 2100
T 542 558 962 2084 4 15 377375150 0 14282068 970 60 0 1180 64 7
542 900 700 0 3 29756293 542
542 950 800 0 3 13328811 542
542 1000 900 0 3 122702854 542
1250 1100 800 0 3 21730539 962
1400 1100 800 1 3 78246687 962
1400 1100 800 4 3 95355209 962
1800 1100 900 12 0 82340814 1200
1800 1100 1000 12 0 13042139 1500
2200 1200 900 12 0 6242967 1500
2200 1200 1000 12 0 15116940 1500
2300 1200 900 12 0 10890749 1500
2300 1100 1000 32 0 2943476 1800
2300 1200 1000 32 0 21481255 1800
2400 1200 900 12 0 8524453 1500
2400 1100 900 32 0 4867633 1800
2400 1100 1000 32 0 1104443 1800
2400 1200 1000 32 0 4498767 1800
2600 1100 900 32 0 1620660 1800
2600 1100 1000 32 0 725038 2100
2700 1200 900 32 0 4071413 1800
2700 1200 1000 80 0 3087838 2100
2800 1200 1000 80 0 2672644 2100
2900 1200 1000 32 0 5491441 2100
2900 1200 1000 80 0 2424225 2100
3000 1200 900 80 0 1194051 2100
3000 1200 1000 32 0 1306010 2100
3000 1200 1000 80 0 1599926 2100
3100 1200 900 80 0 1522025 2100
3200 1200 900 80 0 185749 2100
3200 1300 1000 32 0 1315777 2100
3300 1200 900 80 0 3214549 2100
3400 1300 900 80 0 2648377 2100
3500 1300 900 80 0 1220701 2100
3600 1300 900 80 0 823691 2100
3700 1300 900 80 0 66294 2100
T 558 574 935 2028 4 15 356123483 0 14439893 1000 60 0 1210 66 6
558 900 700 0 3 22255946 558
558 950 800 0 3 13837642 558
558 1000 900 0 3 135146962 558
1250 1100 800 0 3 39079138 935
1450 1100 700 4 3 44041866 935
1450 1100 800 1 3 67298085 935
1450 1100 800 4 3 59717175 935
1800 1100 1000 12 0 85298712 1500
2200 1100 800 12 0 1159396 1500
2200 1200 900 12 0 7463818 1500
2200 1200 1000 12 0 13674556 1500
2300 1200 900 12 0 12514360 1500
2300 1200 1000 32 0 20930303 1800
2400 1200 800 12 0 5170125 1500
2400 1100 900 32 0 4299699 1800
2400 1100 1000 32 0 378385 1800
2400 1200 1000 32 0 6463440 1800
2400 1100 1000 32 0 5463829 2100
2600 1100 1000 32 0 1121092 2100
2700 1200 1000 32 0 2301237 2100
2700 1200 1000 80 0 2485452 2100
2800 1200 1000 80 0 2605040 2100
2900 1200 1000 32 0 5439142 2100
2900 1200 1000 80 0 2800919 2100
3000 1200 900 80 0 1661677 2100
3000 1200 1000 32 0 2536983 2100
3000 1200 1000 80 0 1305348 2100
3100 1200 900 80 0 615404 2100
3200 1200 900 80 0 1792750 2100
3300 1200 900 80 0 1743570 2100
3300 1300 1000 32 0 419606 2100
3400 1300 900 80 0 2870600 2100
3500 1300 900 80 0 1312041 2100
3600 1300 900 80 0 847974 2100
3700 1300 900 80 0 47091 2100
T 574 590 907 1976 4 15 336524621 0 14399917 1030 60 0 1240 66 6
574 900 700 0 3 21146797 574
574 950 800 0 3 14048489 574
574 1000 900 0 3 150021074 574
1200 1100 800 0 3 36632751 907
1450 1100 800 1 3 68671719 907
1450 1100 800 4 3 60976243 907
1450 1100 900 4 3 49056754 1200
1800 1100 1000 12 0 83543833 1500
2200 1200 900 12 0 6761549 1500
2200 1200 1000 12 0 14479619 1500
2300 1200 900 12 0 14572161 1500
2300 1200 1000 32 0 21216822 1800
2400 1200 800 12 0 4575320 1500
2400 1100 900 32 0 4666965 1800
2400 1200 1000 32 0 6552452 1800
2400 1100 1000 32 0 6142861 2100
2700 1200 1000 32 0 1947767 2100
2700 1200 1000 80 0 2743829 2100
2800 1200 1000 80 0 2443658 2100
2900 1200 1000 32 0 5856891 2100
2900 1200 1000 80 0 2868873 2100
3000 1200 900 80 0 2299112 2100
3000 1200 1000 32 0 2734486 2100
3000 1200 1000 80 0 653656 2100
3100 1200 900 80 0 538686 2100
3200 1200 900 80 0 1732072 2100
3300 1200 900 80 0 1824910 2100
3300 1300 1000 32 0 403907 2100
3400 1300 900 80 0 2863792 2100
3500 1300 900 80 0 1353118 2100
3600 1300 900 80 0 861469 2100
3700 1300 900 80 0 32588 2100
T 590 606 880 1927 4 15 318487092 0 14041055 1060 62 0 1240 66 5
590 900 700 0 3 20122826 590
590 950 800 0 3 11123490 590
590 1000 900 0 3 170107998 590
1150 1100 800 0 3 33822749 880
1450 1100 700 1 3 22539495 880
1450 1100 700 4 3 6196081 880
1450 1100 800 1 3 53361819 880
1450 1100 800 4 3 58983237 880
1450 1100 900 4 3 45211708 1200
1700 1100 1000 12 0 72651440 1500
2200 1200 900 12 0 4408488 1500
2200 1200 1000 12 0 26161971 1500
2300 1200 900 12 0 13953394 1500
2300 1100 1000 32 0 2779548 1800
2300 1200 1000 32 0 21068052 1800
2400 1200 800 12 0 7039612 1500
2400 1100 900 32 0 2255222 1800
2400 1100 1000 32 0 1571613 1800
2400 1200 1000 32 0 4486941 1800
2400 1100 1000 32 0 4185456 2100
2600 1100 1000 32 0 4936607 2100
2700 1200 1000 32 0 2176692 2100
2700 1200 1000 80 0 1415229 2100
2800 1200 1000 80 0 4050432 2100
2900 1200 1000 32 0 3312089 2100
2900 1200 1000 80 0 2255181 2100
3000 1200 900 80 0 2969098 2100
3000 1200 1000 32 0 2729087 2100
3100 1200 900 80 0 573099 2100
3200 1200 900 80 0 1332020 2100
3200 1300 1000 32 0 392455 2100
3300 1200 900 80 0 2463385 2100
3300 1300 1000 32 0 232426 2100
3400 1300 900 80 0 1982908 2100
3500 1300 900 80 0 1846683 2100
3600 1300 900 80 0 1037034 2100
3700 1300 900 80 0 91635 2100
T 606 622 856 1882 4 15 301788615 0 14048023 1060 58 0 1270 66 5
606 900 700 0 3 17791038 606
606 950 800 0 3 7361358 606
606 1000 800 0 3 3801568 606
606 1000 900 0 3 186218566 606
1150 1100 800 0 3 31770928 856
1500 1100 700 1 3 43446496 856
1500 1100 700 4 3 6985153 856
1500 1100 800 1 3 42649059 856
1500 1100 800 4 3 54933810 856
1500 1100 800 4 3 10791631 1200
1500 1100 900 4 3 28618687 1200
1500 1100 1000 12 3 73977092 1500
2200 1200 900 12 0 4368396 1500
2200 1200 1000 12 0 25299772 1500
2300 1200 900 12 0 14594558 1500
2300 1100 1000 32 0 2824143 1800
2300 1200 1000 32 0 21315258 1800
2400 1200 800 12 0 6341141 1500
2400 1100 900 32 0 2339245 1800
2400 1100 1000 32 0 1429679 1800
2400 1200 1000 32 0 4467643 1800
2400 1100 1000 32 0 4763535 2100
2600 1100 1000 32 0 1905538 2100
2700 1200 1000 32 0 3092766 2100
2700 1200 1000 80 0 755962 2100
2800 1200 1000 32 0 1133964 2100
2800 1200 1000 80 0 1833966 2100
2900 1200 1000 32 0 3312882 2100
2900 1200 1000 80 0 4328325 2100
3000 1200 900 80 0 789880 2100
3000 1200 1000 32 0 3716325 2100
3000 1200 1000 80 0 1813772 2100
3100 1200 900 80 0 1500970 2100
3200 1200 900 80 0 2293011 2100
3200 1300 1000 32 0 161728 2100
3300 1200 900 80 0 3346551 2100
3400 1300 900 80 0 123307 2100
3500 1300 900 80 0 1798606 2100
3600 1300 900 80 0 1028592 2100
3700 1300 900 80 0 77755 2100
T 622 638 828 1838 4 15 286522410 0 14043088 1090 58 0 1270 64 4
622 900 700 0 3 31652843 622
622 950 800 0 3 2423485 622
622 1000 800 0 3 7418170 622
622 1000 900 0 3 161661339 622
622 1050 900 0 3 8678536 622
622 1100 1000 0 3 33685931 622
1100 1100 800 0 3 4898010 828
1500 1100 700 1 3 49798125 828
1500 1100 700 4 3 10139397 828
1500 1100 800 4 3 54031617 828
1500 1200 800 1 3 47365443 828
1500 1100 800 4 3 10639577 1200
1500 1100 900 4 3 30504250 1200
1500 1100 1000 12 3 74366773 1500
2200 1200 900 12 0 5224505 1500
2200 1200 1000 12 0 24706674 1500
2300 1200 900 12 0 13493702 1500
2300 1100 1000 32 0 2747245 1800
2300 1200 1000 32 0 21796813 1800
2400 1200 800 12 0 6405089 1500
2400 1100 900 32 0 2258004 1800
2400 1100 1000 32 0 1586405 1800
2400 1200 1000 32 0 4478454 1800
2400 1100 1000 32 0 4123880 2100
2600 1100 1000 32 0 3236147 2100
2700 1200 1000 32 0 3274188 2100
2700 1200 1000 80 0 952392 2100
2800 1200 1000 32 0 975728 2100
2800 1200 1000 80 0 1490381 2100
2900 1200 1000 32 0 2812201 2100
2900 1200 1000 80 0 4654451 2100
3000 1200 900 80 0 2491902 2100
3000 1200 1000 32 0 3475917 2100
3100 1200 900 80 0 1462059 2100
3200 1200 900 80 0 1925031 2100
3200 1300 1000 32 0 243768 2100
3300 1200 900 80 0 3329739 2100
3400 1300 900 80 0 486038 2100
3500 1300 900 80 0 1769001 2100
3600 1300 900 80 0 1006501 2100
3700 1300 900 80 0 87614 2100
T 638 650 809 1806 4 15 271313618 0 14077343 1090 56 0 1300 64 4
638 900 700 0 3 33144119 638
638 950 800 0 3 8001723 638
638 1000 800 0 3 6783609 638
638 1000 900 0 3 17573962 638
638 1050 900 0 3 7482978 638
638 1100 1000 0 3 186136372 638
1500 1100 700 1 3 49744247 809
1500 1100 700 4 3 10884787 809
1500 1100 800 4 3 55738626 809
1500 1200 800 1 3 46553940 809
1500 1100 900 4 3 41076168 1200
1500 1100 1000 12 3 75254622 1500
2100 1200 1000 12 0 3463036 1500
2200 1100 800 12 0 7554677 1500
2200 1200 900 12 0 8355582 1500
2200 1200 1000 12 0 20835346 1500
2200 1100 1000 32 0 3613297 1800
2300 1200 900 12 0 5554465 1500
2300 1200 1000 32 0 18681010 1800
2400 1200 800 12 0 6172435 1500
2400 1100 900 32 0 4994989 1800
2400 1100 1000 32 0 2242708 1800
2400 1200 1000 32 0 5865855 1800
2600 1100 1000 32 0 5011686 2100
2700 1200 1000 32 0 3167910 2100
2800 1200 1000 32 0 115229 2100
2800 1200 1000 80 0 3068620 2100
2900 1200 1000 32 0 3602244 2100
2900 1200 1000 80 0 4066923 2100
3000 1200 900 80 0 2448186 2100
3000 1200 1000 32 0 3092097 2100
3100 1200 900 80 0 1430442 2100
3200 1200 900 80 0 1955820 2100
3200 1300 1000 32 0 286475 2100
3300 1200 900 80 0 3090653 2100
3400 1300 900 80 0 708054 2100
3500 1300 900 80 0 1799439 2100
3600 1300 900 80 0 935562 2100
3700 1300 900 80 0 103054 2100
R 15 18 3816 4000 4 10 981113904 0 15458573 0 0 0 0 0 0
4000 1300 1000 32 1 3227525 3816
R 18 20 3720 4000 4 15 979193927 0 16266151 0 0 0 0 0 0
4000 1300 1000 32 1 4339923 3720
R 20 23 3593 4000 4 10 976158678 0 16731029 0 0 0 0 0 0
3593 1300 1000 32 1 931892 3593
3700 1300 1000 32 1 5745205 3593
3800 1300 1000 32 1 125144 3593
R 23 25 3519 4000 4 10 963484511 0 16722957 0 0 0 0 0 0
3519 1300 1000 32 1 3986161 3519
3600 1300 1000 32 1 1475044 3519
3700 1300 1000 32 1 1931482 3519
3800 1300 1000 32 1 925138 3519
R 25 28 3417 4000 4 10 955216196 0 16851994 0 0 0 0 0 0
3417 1200 1000 32 1 873134 3417
3417 1300 1000 32 1 7456523 3417
3900 1300 1000 32 1 2562566 3417
R 28 30 3354 4000 4 10 942817589 0 16811752 0 0 0 0 0 0
3354 1200 1000 32 1 2426452 3354
3354 1200 1000 80 1 90707 3354
3354 1300 1000 32 1 7994165 3354
4000 1300 1000 32 1 2448841 3354
R 30 40 3086 4000 4 10 956803295 0 16386643 0 0 0 0 0 0
3086 1200 1000 32 1 3858204 3086
3086 1200 1000 80 1 3301479 3086
3086 1300 1000 12 1 5761615 3086
3086 1300 1000 32 1 4590637 3086
3100 1300 1000 32 1 3813806 3086
3200 1200 1000 80 1 524210 3086
3300 1300 1000 12 1 192138 3086
3400 1200 1000 80 1 508730 3086
3700 1300 1000 32 1 387165 3086
3900 1300 1000 32 1 3612807 3086
R 40 55 2787 3740 4 10 910747011 0 16470634 0 0 0 0 0 0
2800 1100 1000 32 1 4982570 2787
2800 1100 1000 80 1 309297 2787
2800 1200 1000 12 1 9139800 2787
2800 1200 1000 32 1 3365975 2787
2800 1300 1000 12 1 13207407 2787
2900 1100 1000 32 1 1534087 2787
3000 1100 1000 32 1 681196 2787
3300 1200 1000 32 1 1496005 2787
3300 1300 1000 12 1 1937549 2787
3400 1200 900 80 1 590974 2787
3500 1200 900 80 1 3939994 2787
3600 1200 1000 32 1 2878838 2787
3600 1300 1000 32 1 1429109 2787
R 55 70 2555 3383 4 10 909856958 0 24918847 0 0 0 0 0 0
2555 1200 1000 12 1 26208753 2555
2555 1200 1000 32 1 707315 2555
2800 1200 1000 12 1 3990865 2555
2800 1200 1000 32 1 6656284 2555
2800 1300 1000 12 1 1814059 2555
2900 1200 1000 32 1 1694577 2555
3100 1300 1000 12 1 880705 2555
3200 1300 1000 12 1 7083900 2555
3383 1200 900 32 1 3850030 2555
3383 1200 900 80 1 3551275 2555
3383 1200 1000 32 1 976613 2555
3383 1300 1000 12 1 3998882 2555
3383 1300 1000 32 1 3203110 2555
R 70 90 2314 3008 4 10 850638888 0 29534349 0 0 0 0 0 0
2314 1200 1000 4 1 31938753 2314
2314 1200 1000 12 1 7649409 2314
2400 1200 1000 12 1 1645503 2314
2700 1300 1000 4 1 11277415 2314
2800 1200 1000 12 1 1539998 2314
2800 1300 1000 12 1 7834327 2314
2900 1200 1000 32 1 1859543 2314
2900 1300 1000 12 1 731549 2314
3008 1100 800 80 1 1360960 2314
3008 1100 900 32 1 3165615 2314
3008 1200 900 32 1 870214 2314
3008 1200 900 80 1 11699493 2314
3008 1200 1000 12 1 5006108 2314
3008 1200 1000 32 1 2458265 2314
3008 1300 1000 12 1 1530854 2314
3008 1300 1000 32 1 4972557 2314
R 90 110 2119 2707 4 15 767687247 0 26742989 0 0 0 0 0 0
2119 1200 1000 4 1 49168913 2119
2200 1200 1000 4 1 13825995 2119
2500 1200 1000 12 1 3440583 2119
2707 1100 800 32 1 3684068 2119
2707 1100 900 32 1 2861718 2119
2707 1200 900 32 1 742318 2119
2707 1200 1000 12 1 15488011 2119
2707 1200 1000 32 1 12496568 2119
2707 1300 1000 4 1 8855069 2119
2707 1300 1000 12 1 8426244 2119
3000 1200 800 80 0 11765597 2119
3400 1300 800 80 0 5659710 2119
3500 1300 800 80 0 3949351 2119
3600 1300 800 80 0 620338 2119
3800 1300 800 80 0 231160 2119
3900 1300 800 80 0 480398 2119
R 110 130 1958 2455 4 15 732861355 0 27684353 0 0 0 0 0 0
1958 1200 1000 1 1 51927193 1958
1958 1200 1000 4 1 8202917 1958
2200 1200 1000 4 1 4603513 1958
2300 1200 1000 4 1 3109710 1958
2455 1100 800 32 1 5338325 1958
2455 1100 900 12 1 13121339 1958
2455 1100 900 32 1 17898344 1958
2455 1200 1000 4 1 8026164 1958
2455 1200 1000 12 1 21848400 1958
2455 1300 1000 4 1 21118848 1958
2800 1200 800 80 0 14604937 1958
3100 1200 800 80 0 5597241 1958
3100 1300 800 80 0 972689 1958
3200 1200 700 80 0 286652 1958
3200 1300 800 80 0 2479390 1958
3300 1300 800 80 0 3063640 1958
3400 1300 800 80 0 3312252 1958
3500 1300 800 80 0 2095709 1958
3600 1300 800 80 0 1068647 1958
3700 1300 700 80 0 829193 1958
3800 1300 700 80 0 700351 1958
R 130 150 1819 2238 4 15 705775437 0 44830864 0 0 0 0 0 0
1819 1200 1000 0 1 44847711 1819
1819 1200 1000 1 1 28272623 1819
2238 1100 900 12 1 19164575 1819
2238 1200 1000 4 1 42245358 1819
2238 1200 1000 12 1 26317876 1819
2700 1100 700 32 0 6825031 1819
2700 1100 700 80 0 3239673 1819
2700 1200 800 32 0 7994070 1819
2700 1200 900 32 0 1767135 1819
2700 1300 900 32 0 18994895 1819
2900 1200 800 80 0 2266916 1819
3000 1200 700 80 0 6871803 1819
3000 1200 800 32 0 952736 1819
3100 1200 700 32 0 3995075 1819
3200 1300 800 32 0 1803006 1819
3300 1300 800 32 0 2161904 1819
3400 1300 800 32 0 2116112 1819
3500 1300 800 32 0 275611 1819
3600 1300 800 32 0 1744541 1819
3700 1300 800 32 0 1377996 1819
R 150 170 1696 2050 4 15 654155859 0 35241899 0 0 0 0 0 0
1696 1200 1000 0 1 60600751 1696
1700 1200 1000 1 1 4812417 1696
1800 1200 1000 1 1 15831284 1696
2050 1100 900 4 1 13082342 1696
2050 1100 900 12 1 16563340 1696
2050 1100 1000 12 1 39819758 1696
2050 1200 1000 4 1 36923431 1696
2050 1300 1000 1 1 15995278 1696
2500 1100 800 32 0 7465787 1696
2500 1200 800 32 0 3155167 1696
2500 1200 900 32 0 31073958 1696
2800 1200 800 32 0 5399647 1696
2900 1200 700 32 0 6076536 1696
2900 1200 700 80 0 9401136 1696
3000 1200 700 32 0 3160519 1696
3000 1200 1000 80 0 6856508 2100
3100 1200 1000 80 0 5491372 2100
3200 1300 700 32 0 2149649 1696
3200 1200 1000 80 0 148819 2100
3300 1300 700 32 0 141733 1696
3300 1300 1000 80 0 3831979 2100
3500 1300 1000 80 0 1833373 2100
3600 1300 700 32 0 1971594 1696
3700 1300 700 32 0 892554 1696
R 170 190 1590 1882 4 15 576365220 0 14006653 0 0 0 0 0 0
1600 1200 1000 0 1 13715762 1590
1700 1200 1000 0 1 49943720 1590
1882 1100 900 4 1 20406717 1590
1882 1100 900 12 1 5720742 1590
1882 1100 1000 12 1 25189783 1590
1882 1200 1000 1 1 22437446 1590
1882 1200 1000 4 1 23369302 1590
1882 1300 1000 0 1 3823914 1590
2400 1100 800 32 0 8696569 1590
2400 1200 800 12 0 16414785 1590
2400 1200 800 32 0 13005071 1590
2400 1200 900 32 0 9186832 1590
2800 1200 700 32 0 3311416 1590
2800 1200 800 32 0 2028790 1590
2800 1200 900 80 0 6283210 1800
2900 1200 700 32 0 4538828 1590
2900 1200 1000 80 0 3198811 2100
3000 1200 700 32 0 1009759 1590
3000 1200 1000 80 0 2222532 2100
3100 1200 700 32 0 708292 1590
3100 1200 1000 80 0 1927595 2100
3200 1300 700 32 0 1053700 1590
3200 1200 1000 80 0 1855783 2100
3300 1200 1000 80 0 1653918 2100
3400 1300 1000 80 0 1481482 2100
3500 1300 1000 80 0 1946420 2100
3600 1300 1000 80 0 1746284 2100
3700 1300 1000 80 0 204290 2100
R 190 210 1494 1731 4 15 556712483 0 14610429 0 0 0 0 0 0
1494 1200 1000 0 1 6116033 1494
1550 1200 1000 0 1 62020660 1494
1600 1200 1000 0 1 2261452 1494
1731 1100 900 4 1 34561556 1494
1731 1100 900 12 1 33209236 1494
1731 1200 1000 1 1 25263972 1494
1731 1200 1000 4 1 13274779 1494
1731 1300 1000 0 1 8141023 1494
2300 1100 800 32 0 10185127 1494
2300 1200 800 12 0 20947959 1494
2300 1200 800 32 0 20753894 1494
2300 1200 900 12 0 4906607 1494
2600 1200 800 32 0 1501554 1494
2700 1200 700 32 0 3253813 1494
2700 1200 800 32 0 3754817 1494
2800 1200 700 32 0 100860 1494
2800 1200 900 32 0 7308224 1800
2800 1200 900 80 0 5607553 1800
2800 1200 1000 80 0 2541685 2100
2900 1200 1000 80 0 2396246 2100
3000 1200 900 32 0 272832 1800
3000 1200 1000 80 0 2360223 2100
3100 1200 900 32 0 2194172 1800
3100 1200 1000 80 0 1721832 2100
3200 1300 900 32 0 348591 1800
3200 1200 1000 80 0 3583692 2100
3300 1200 1000 80 0 104789 2100
3400 1300 1000 80 0 851659 2100
3500 1300 1000 80 0 2434099 2100
3600 1300 1000 80 0 1492490 2100
3700 1300 1000 80 0 103650 2100
R 210 230 1406 1673 4 15 526248331 0 13554698 0 0 0 0 0 0
1406 1200 1000 0 1 25817008 1406
1450 1200 1000 0 1 59606052 1406
1500 1200 1000 0 1 1550123 1406
1673 1100 900 4 1 50567357 1406
1673 1200 900 1 1 21668168 1406
1673 1200 1000 1 1 13791298 1406
1673 1300 1000 0 1 8415964 1406
2300 1100 800 32 0 8717241 1406
2300 1200 800 12 0 21916782 1406
2300 1200 800 32 0 23748798 1406
2300 1200 900 12 0 40477140 1406
2600 1200 800 32 0 3285713 1406
2700 1200 800 32 0 5097048 1406
2700 1100 800 32 0 1121429 1800
2700 1200 900 32 0 3636444 1800
2700 1200 1000 32 0 853369 1800
2800 1200 900 32 0 3434982 1800
2800 1200 900 80 0 4618282 1800
2800 1200 1000 80 0 2508517 2100
2900 1200 900 32 0 177160 1800
2900 1200 1000 80 0 1984506 2100
3000 1200 900 32 0 1136833 1800
3000 1200 1000 80 0 2647758 2100
3100 1200 900 32 0 2403582 1800
3100 1200 1000 80 0 1631789 2100
3200 1300 900 32 0 616498 1800
3200 1200 1000 80 0 2332091 2100
3400 1300 1000 80 0 611785 2100
3500 1300 1000 80 0 2802007 2100
3600 1300 1000 80 0 2985640 2100
3700 1300 1000 80 0 107335 2100
R 230 250 1328 1628 4 15 496934263 0 13693576 0 0 0 0 0 0
1328 1200 1000 0 1 5859568 1328
1350 1200 1000 0 1 37843340 1328
1400 1200 1000 0 1 60439678 1328
1628 1100 800 4 1 25555078 1328
1628 1100 900 4 1 33385799 1328
1628 1200 900 1 1 34862997 1328
1628 1300 1000 0 1 12896063 1328
2200 1100 700 12 0 13760824 1328
2200 1100 800 12 0 6788998 1328
2200 1100 800 32 0 27243511 1328
2200 1200 800 12 0 3760186 1328
2200 1200 900 12 0 45091459 1328
2600 1200 700 12 0 1987201 1328
2600 1200 800 32 0 5454743 1328
2600 1200 1000 32 0 5006912 1800
2700 1100 800 32 0 1596556 1800
2700 1100 900 32 0 3734038 1800
2700 1200 900 32 0 3283324 1800
2700 1200 900 80 0 876158 1800
2700 1200 1000 32 0 4015087 1800
2800 1200 900 80 0 3983077 1800
2800 1200 1000 80 0 2139248 2100
2900 1200 900 32 0 265455 1800
2900 1200 1000 80 0 2146483 2100
3000 1200 900 32 0 1663847 1800
3000 1200 1000 80 0 2436635 2100
3100 1200 900 32 0 2810584 1800
3100 1200 1000 80 0 1653898 2100
3200 1200 1000 80 0 1434578 2100
3400 1300 1000 80 0 937791 2100
3500 1300 1000 80 0 4410282 2100
3600 1300 1000 80 0 1704496 2100
3700 1300 1000 80 0 111284 2100
R 250 270 1256 1587 4 15 470063398 0 14151416 0 0 0 0 0 0
1256 1100 1000 0 1 55934583 1256
1256 1200 1000 0 1 13063070 1256
1400 1200 1000 0 1 53890171 1256
1587 1100 800 4 1 27595420 1256
1587 1100 900 4 1 35927091 1256
1587 1200 900 0 1 13483673 1256
1587 1200 900 1 1 33850941 1256
1587 1300 1000 0 1 6542960 1256
2100 1100 700 12 0 15723291 1256
2100 1100 800 12 0 4528807 1256
2100 1200 800 12 0 14386127 1256
2100 1200 900 12 0 35343431 1256
2100 1100 900 32 0 18142781 1500
2100 1100 1000 32 0 6817830 1800
2500 1200 700 12 0 6609825 1256
2500 1200 1000 32 0 7972358 1800
2600 1200 700 12 0 6309011 1256
2600 1100 900 32 0 2726311 1800
2600 1200 1000 32 0 6879520 1800
2700 1100 900 32 0 2743275 1800
2700 1200 900 32 0 906800 1800
2700 1200 1000 80 0 4442782 2100
2800 1200 900 32 0 2223358 1800
2800 1200 1000 80 0 2750463 2100
2900 1200 1000 80 0 1826423 2100
3000 1200 900 32 0 2039116 1800
3000 1200 1000 80 0 2688296 2100
3100 1200 900 32 0 2765339 1800
3100 1200 1000 80 0 2017851 2100
3400 1300 1000 80 0 3005031 2100
3500 1300 1000 80 0 3630678 2100
3600 1300 1000 80 0 948767 2100
3700 1300 1000 80 0 252522 2100
R 270 290 1188 1548 4 15 445741271 0 14557391 0 0 0 0 0 0
1188 1100 1000 0 1 101062413 1188
1400 1200 1000 0 1 42681476 1188
1548 1100 800 4 1 30218464 1188
1548 1100 900 4 1 40368911 1188
1548 1200 900 0 1 15341749 1188
1548 1200 900 1 1 34833046 1188
1548 1300 1000 0 1 7690269 1188
2000 1100 700 12 0 4583575 1188
2000 1100 800 12 0 17488351 1188
2000 1200 800 12 0 1056560 1188
2000 1200 900 12 0 46634977 1188
2400 1200 700 12 0 11902671 1188
2400 1200 900 32 0 19325936 1500
2500 1200 700 12 0 3321760 1188
2500 1200 900 12 0 8540568 1500
2500 1200 1000 32 0 5962332 1800
2600 1200 900 12 0 3454190 1500
2600 1100 900 32 0 3634984 1800
2600 1200 1000 32 0 6343890 1800
2600 1100 1000 80 0 3967518 2100
2700 1100 900 32 0 2431373 1800
2700 1200 1000 80 0 1978668 2100
2800 1200 900 32 0 2813381 1800
2800 1200 1000 80 0 2771122 2100
3000 1200 900 32 0 2364339 1800
3000 1200 1000 80 0 3757384 2100
3100 1200 900 32 0 2053175 1800
3100 1200 1000 80 0 1303028 2100
3300 1300 900 32 0 99596 1800
3300 1300 1000 80 0 823283 2100
3400 1300 1000 80 0 4124612 2100
3500 1300 1000 80 0 1960526 2100
3600 1300 1000 80 0 1173257 2100
3700 1300 1000 80 0 199187 2100
R 290 310 1127 1510 4 15 423932558 0 14706149 0 0 0 0 0 0
1127 1100 1000 0 1 108473114 1127
1400 1200 1000 0 1 54071387 1127
1510 1100 800 1 1 27506127 1127
1510 1100 800 4 1 33813562 1127
1510 1100 900 4 1 34180572 1127
1510 1200 900 0 1 18744164 1127
1510 1200 900 1 1 19988274 1127
1510 1300 1000 0 1 3451125 1127
2000 1100 700 12 0 14302567 1127
2000 1100 800 12 0 7689908 1127
2000 1200 800 12 0 55840894 1127
2400 1200 900 12 0 5701105 1500
2400 1200 900 32 0 19031322 1500
2400 1200 1000 12 0 8622849 1500
2500 1200 900 12 0 13275680 1500
2500 1200 1000 32 0 9176298 1800
2600 1100 900 32 0 4261426 1800
2600 1200 1000 32 0 3713902 1800
2600 1100 1000 80 0 3574458 2100
2700 1200 1000 80 0 2538159 2100
2800 1200 900 32 0 3531108 1800
2800 1200 1000 80 0 1665342 2100
2900 1200 900 32 0 714874 1800
2900 1200 1000 80 0 2383714 2100
3000 1200 900 32 0 3561183 1800
3000 1200 1000 80 0 2149842 2100
3100 1200 1000 80 0 1776125 2100
3300 1300 900 32 0 866161 1800
3300 1300 1000 80 0 609962 2100
3400 1300 1000 80 0 4563386 2100
3500 1300 1000 80 0 1677891 2100
3600 1300 1000 80 0 970669 2100
3700 1300 1000 80 0 269014 2100
R 310 330 1070 1475 4 15 403943927 0 14478098 0 0 0 0 0 0
1070 1100 1000 0 1 113433651 1070
1350 1200 1000 0 1 70240890 1070
1475 1100 800 1 1 28756045 1070
1475 1100 800 4 1 39095606 1070
1475 1100 900 4 1 35520269 1070
1475 1200 900 0 1 23999518 1070
1475 1200 900 1 1 21429789 1070
1900 1100 800 12 0 79838496 1070
2400 1200 900 12 0 6105400 1500
2400 1200 900 32 0 20439192 1500
2400 1200 1000 12 0 16497035 1500
2500 1200 900 12 0 12742563 1500
2500 1100 900 32 0 2392972 1800
2500 1100 1000 32 0 3224277 1800
2500 1200 1000 32 0 7787205 1800
2500 1100 1000 80 0 1283926 2100
2600 1100 900 32 0 3083502 1800
2700 1200 1000 80 0 4482676 2100
2800 1200 900 32 0 2775889 1800
2800 1200 1000 80 0 2460906 2100
2900 1200 900 32 0 174822 1800
2900 1200 1000 80 0 2351017 2100
3000 1200 900 32 0 3097462 1800
3000 1200 1000 80 0 2609027 2100
3100 1200 1000 80 0 897001 2100
3200 1300 900 32 0 483045 1800
3200 1200 1000 80 0 877627 2100
3300 1300 900 32 0 1124794 1800
3300 1300 1000 80 0 485993 2100
3400 1300 1000 80 0 4150647 2100
3500 1300 1000 80 0 1470304 2100
3600 1300 1000 80 0 1412161 2100
3700 1300 1000 80 0 300351 2100
R 330 350 1016 1440 4 15 386259710 0 14400056 0 0 0 0 0 0
1016 1100 800 0 1 96529446 330
1016 1100 1000 0 1 29076231 1016
1350 1200 1000 0 1 71760611 1016
1440 1100 800 1 1 53559107 1016
1440 1100 800 4 1 79846594 1016
1440 1200 900 0 1 27557837 1016
1900 1100 900 12 0 75759375 1200
1900 1100 900 12 0 10509814 1500
1900 1100 1000 12 0 8668998 1500
2300 1200 900 12 0 4585891 1500
2300 1200 900 32 0 9193612 1500
2300 1200 1000 12 0 8134490 1500
2400 1200 900 12 0 13965567 1500
2400 1200 900 32 0 12017005 1500
2400 1200 1000 32 0 2530834 1800
2500 1200 900 12 0 1599926 1500
2500 1100 900 32 0 2458093 1800
2500 1100 1000 32 0 3302862 1800
2500 1200 1000 32 0 7092963 1800
2600 1100 900 32 0 1286125 1800
2700 1200 1000 80 0 4961401 2100
2800 1200 900 32 0 2187426 1800
2800 1200 1000 80 0 3388962 2100
2900 1200 900 32 0 4351873 1800
2900 1200 1000 80 0 1529851 2100
3000 1200 900 32 0 2919573 1800
3000 1200 1000 80 0 3481301 2100
3300 1200 1000 80 0 1214558 2100
3300 1300 1000 80 0 1218996 2100
3400 1300 1000 80 0 3430628 2100
3500 1300 1000 80 0 2207392 2100
3600 1300 1000 80 0 989145 2100
3700 1300 1000 80 0 172941 2100
R 350 370 965 1408 4 15 369962221 0 14564472 0 0 0 0 0 0
965 1100 800 0 1 154203767 350
1350 1200 1000 0 1 61392598 965
1408 1100 800 1 1 57989886 965
1408 1100 800 4 1 83434730 965
1408 1200 900 0 1 32079785 965
1800 1100 900 12 0 89562822 1200
2200 1200 1000 12 0 18545509 1500
2300 1200 900 12 0 8393104 1500
2300 1200 900 32 0 20434452 1500
2300 1200 1000 12 0 3382573 1500
2400 1200 900 12 0 11763434 1500
2400 1100 1000 32 0 2899875 1800
2400 1200 1000 32 0 7887313 1800
2500 1100 900 32 0 4243709 1800
2500 1100 1000 32 0 1094367 1800
2500 1200 1000 32 0 2104683 1800
2600 1100 900 32 0 269397 1800
2700 1200 900 32 0 972349 1800
2700 1200 1000 80 0 4673301 2100
2800 1200 900 32 0 1782906 1800
2800 1200 1000 80 0 3095565 2100
2900 1200 900 32 0 4195458 1800
2900 1200 1000 80 0 2061704 2100
3000 1200 900 32 0 2186596 1800
3000 1200 1000 80 0 2545502 2100
3100 1200 1000 80 0 1144612 2100
3200 1300 900 32 0 1104592 1800
3200 1200 1000 80 0 470103 2100
3300 1200 1000 80 0 2302649 2100
3300 1300 1000 80 0 942125 2100
3400 1300 1000 80 0 2859707 2100
3500 1300 1000 80 0 1283885 2100
3600 1300 1000 80 0 920642 2100
3700 1300 1000 80 0 151916 2100
R 370 380 941 1393 4 15 324303987 0 14568628 0 0 0 0 0 0
370 900 800 0 1 147802507 370
941 1100 800 0 1 25889996 370
1300 1200 1000 0 1 74516121 941
1393 1100 800 1 1 58401361 941
1393 1100 800 4 1 88587850 941
1393 1200 900 0 1 31414121 941
1800 1100 900 12 0 91106763 1200
1800 1100 1000 12 0 1286641 1500
2200 1200 900 12 0 8026779 1500
2200 1200 1000 12 0 16051531 1500
2200 1100 1000 32 0 9973936 1800
2300 1200 900 12 0 2503331 1500
2300 1200 900 32 0 11761599 1500
2400 1200 900 12 0 16216588 1500
2400 1200 900 32 0 775485 1500
2400 1100 1000 32 0 2146017 1800
2400 1200 1000 32 0 4702352 1800
2500 1100 900 32 0 777122 1800
2500 1100 1000 32 0 2940542 1800
2500 1200 1000 32 0 3264610 1800
2600 1100 900 32 0 2374636 1800
2700 1100 900 32 0 219597 1800
2700 1200 900 32 0 1461111 1800
2700 1200 1000 80 0 4898970 2100
2800 1200 900 32 0 846284 1800
2800 1200 1000 80 0 2648164 2100
2900 1200 900 32 0 4804551 1800
2900 1200 1000 80 0 2250730 2100
3000 1200 900 32 0 1539595 1800
3000 1200 1000 80 0 2526007 2100
3100 1200 1000 80 0 1423005 2100
3200 1300 900 32 0 840363 1800
3200 1200 1000 80 0 780406 2100
3300 1300 900 32 0 325265 1800
3300 1200 1000 80 0 2151030 2100
3300 1300 1000 80 0 294892 2100
3400 1300 1000 80 0 3011861 2100
3500 1300 1000 80 0 1268659 2100
3600 1300 1000 80 0 941177 2100
3700 1300 1000 80 0 177914 2100
R 380 390 919 1377 3 15 305103047 0 14817080 0 0 0 0 0 0
380 900 800 0 1 209818283 380
1300 1200 1000 0 1 20885385 919
1350 1200 1000 0 1 29537397 919
1377 1100 700 4 1 30792095 919
1377 1100 800 1 1 51781367 919
1377 1100 800 4 1 61588634 919
1377 1200 800 0 1 21843119 919
1377 1200 900 0 1 23095656 919
1800 1100 900 12 0 83853031 1200
1800 1100 1000 12 0 15696711 1500
2200 1100 900 12 0 3239784 1500
2200 1100 900 32 0 14910038 1500
2200 1200 900 12 0 7348721 1500
2200 1200 1000 12 0 11073384 1500
2200 1100 1000 32 0 10904904 1800
2300 1200 900 12 0 2373974 1500
2400 1200 900 12 0 14204483 1500
2400 1100 1000 32 0 2483756 1800
2400 1200 1000 32 0 3386303 1800
2500 1100 900 32 0 809716 1800
2500 1100 1000 32 0 2724615 1800
2500 1200 1000 32 0 2855411 1800
2600 1100 900 32 0 799292 1800
2700 1200 900 32 0 2706566 1800
2800 1200 900 32 0 1796511 1800
2800 1200 1000 80 0 6890332 2100
2900 1200 900 32 0 5202857 1800
2900 1200 1000 80 0 2285252 2100
3000 1200 900 32 0 1083308 1800
3000 1200 1000 80 0 2728953 2100
3200 1300 900 32 0 1031735 1800
3200 1200 1000 80 0 593922 2100
3300 1300 900 32 0 39904 1800
3300 1200 1000 80 0 1519187 2100
3300 1300 1000 80 0 1450801 2100
3400 1300 1000 80 0 3885366 2100
3500 1300 1000 80 0 934127 2100
3600 1300 1000 80 0 880818 2100
3700 1300 1000 80 0 161768 2100
R 390 400 897 1362 3 15 292804186 0 14710488 0 0 0 0 0 0
390 900 800 0 1 191271461 390
390 950 800 0 1 39436656 390
1300 1200 1000 0 1 44984741 897
1362 1100 700 4 1 43022079 897
1362 1100 800 1 1 51562527 897
1362 1100 800 4 1 55509269 897
1362 1200 800 0 1 21936747 897
1362 1200 900 0 1 23225461 897
1700 1100 900 12 0 85562875 1200
2100 1200 900 12 0 13701178 1200
2200 1200 900 12 0 6041839 1200
2200 1100 900 12 0 5121430 1500
2200 1100 900 32 0 17847033 1500
2200 1200 900 12 0 6903620 1500
2200 1200 1000 12 0 5836386 1500
2200 1100 1000 32 0 9827065 1800
2300 1200 900 12 0 2189006 1500
2400 1200 900 12 0 11848114 1500
2400 1100 1000 32 0 4729217 1800
2400 1200 1000 32 0 4183845 1800
2500 1100 900 32 0 1412979 1800
2500 1100 1000 32 0 2366903 1800
2600 1100 900 32 0 4394278 1800
2700 1200 900 32 0 811972 1800
2700 1200 1000 80 0 3555791 2100
2800 1200 1000 80 0 3292397 2100
2900 1200 900 32 0 5073355 1800
2900 1200 1000 80 0 2357037 2100
3000 1200 900 32 0 681221 1800
3000 1200 1000 80 0 2413343 2100
3100 1200 900 32 0 2027 1800
3100 1200 1000 80 0 1877269 2100
3200 1300 900 32 0 969192 1800
3200 1200 1000 80 0 932712 2100
3300 1300 900 32 0 829088 1800
3300 1200 1000 80 0 2022348 2100
3400 1300 1000 80 0 3028690 2100
3500 1300 1000 80 0 1371800 2100
3600 1300 1000 80 0 758644 2100
3700 1300 1000 80 0 149710 2100
R 400 410 875 1347 3 15 282427025 0 14186298 0 0 0 0 0 0
400 900 800 0 1 200856038 400
400 950 800 0 1 42236225 400
1300 1200 1000 0 1 45658616 875
1347 1100 700 4 1 6290143 875
1347 1100 800 1 1 52318887 875
1347 1100 800 4 1 57278114 875
1347 1200 800 0 1 22865683 875
1347 1200 900 0 1 19574359 875
1347 1100 900 4 1 43807540 1200
1700 1100 900 12 0 71924516 1200
1700 1100 1000 12 0 17088662 1500
2100 1200 1000 12 0 8204544 1500
2200 1100 800 12 0 6666558 1500
2200 1200 900 12 0 8947999 1500
2200 1200 1000 12 0 11732398 1500
2200 1100 1000 32 0 24473147 1800
2300 1200 900 12 0 2449923 1500
2400 1200 900 12 0 10623453 1500
2400 1100 900 32 0 3234031 1800
2400 1100 1000 32 0 2608628 1800
2400 1200 1000 32 0 4397258 1800
2500 1100 900 32 0 1647466 1800
2600 1100 900 32 0 4364915 1800
2700 1200 900 32 0 2028025 1800
2700 1200 1000 80 0 1064562 2100
2800 1200 1000 80 0 4096282 2100
2900 1200 1000 32 0 5990426 2100
2900 1200 1000 80 0 2404164 2100
3000 1200 900 80 0 665688 2100
3000 1200 1000 32 0 1304623 2100
3000 1200 1000 80 0 1910643 2100
3100 1200 900 80 0 1725599 2100
3200 1200 900 80 0 914791 2100
3200 1300 1000 32 0 1039665 2100
3300 1200 900 80 0 3090479 2100
3300 1300 900 80 0 209219 2100
3400 1300 900 80 0 1693369 2100
3500 1300 900 80 0 1408416 2100
3600 1300 900 80 0 851744 2100
3700 1300 900 80 0 139707 2100
R 410 420 854 1332 3 15 266114260 0 14212962 0 0 0 0 0 0
410 900 800 0 1 222507429 410
410 950 800 0 1 44519339 410
1300 1100 800 1 1 50977538 854
1300 1100 800 4 1 59039413 854
1300 1200 1000 0 1 10896979 854
1332 1100 700 4 1 10222746 854
1332 1200 800 0 1 24004679 854
1332 1200 900 0 1 43071241 854
1332 1100 900 4 1 45155032 1200
1700 1100 900 12 0 78217098 1200
1700 1100 1000 12 0 8504037 1500
2100 1200 1000 12 0 16271180 1500
2200 1100 800 12 0 7762495 1500
2200 1100 900 12 0 1248268 1500
2200 1200 900 12 0 8930595 1500
2200 1200 1000 12 0 5234634 1500
2200 1100 1000 32 0 25884051 1800
2300 1200 900 12 0 1479777 1500
2400 1200 900 12 0 8994222 1500
2400 1100 900 32 0 2873277 1800
2400 1100 1000 32 0 2318192 1800
2400 1200 1000 32 0 4230450 1800
2500 1100 900 32 0 4602277 1800
2600 1100 900 32 0 2105636 1800
2600 1100 1000 32 0 1784547 2100
2700 1200 1000 32 0 622410 2100
2700 1200 1000 80 0 2149173 2100
2800 1200 1000 80 0 3521121 2100
2900 1200 1000 32 0 5877301 2100
2900 1200 1000 80 0 2143743 2100
3000 1200 900 80 0 516152 2100
3000 1200 1000 32 0 408542 2100
3000 1200 1000 80 0 1997992 2100
3100 1200 900 80 0 1742482 2100
3200 1200 900 80 0 60418 2100
3200 1300 1000 32 0 1557820 2100
3300 1200 900 80 0 2743597 2100
3300 1300 900 80 0 518635 2100
3400 1300 900 80 0 2453090 2100
3500 1300 900 80 0 1435151 2100
3600 1300 900 80 0 761269 2100
3700 1300 900 80 0 128773 2100
R 420 430 833 1318 3 15 256469525 0 13947687 0 0 0 0 0 0
420 900 800 0 1 203174044 420
420 950 800 0 1 58880763 420
833 1100 900 0 1 2091137 420
1250 1200 1000 0 1 39988054 833
1318 1100 700 1 1 27861649 833
1318 1100 800 0 1 7732057 833
1318 1100 800 1 1 35495552 833
1318 1100 800 4 1 55935319 833
1318 1200 800 0 1 19268190 833
1318 1200 900 0 1 17533078 833
1318 1100 900 4 1 50939401 1200
1700 1100 900 12 0 87884786 1200
1700 1100 1000 12 0 3712349 1500
2200 1100 800 12 0 2726017 1500
2200 1100 900 12 0 2282556 1500
2200 1200 900 12 0 8384721 1500
2200 1200 1000 12 0 19614167 1500
2200 1100 1000 32 0 24744673 1800
2300 1200 900 12 0 5184237 1500
2400 1200 900 12 0 9575271 1500
2400 1100 900 32 0 3396238 1800
2400 1100 1000 32 0 2350654 1800
2400 1200 1000 32 0 4489796 1800
2500 1100 900 32 0 1972879 1800
2600 1100 900 32 0 3822528 1800
2700 1200 900 32 0 1324863 1800
2700 1200 1000 32 0 912015 2100
2800 1200 1000 32 0 743098 2100
2800 1200 1000 80 0 4977821 2100
2900 1200 1000 32 0 5498115 2100
2900 1200 1000 80 0 2132652 2100
3000 1200 900 80 0 599849 2100
3000 1200 1000 32 0 677731 2100
3000 1200 1000 80 0 1932709 2100
3100 1200 900 80 0 1946468 2100
3200 1200 900 80 0 365057 2100
3200 1300 1000 32 0 1529471 2100
3300 1200 900 80 0 3332073 2100
3300 1300 900 80 0 164356 2100
3400 1300 900 80 0 1640603 2100
3500 1300 900 80 0 1485323 2100
3600 1300 900 80 0 958287 2100
3700 1300 900 80 0 122203 2100
R 430 440 813 1305 3 15 251797016 0 14033475 0 0 0 0 0 0
430 950 850 0 1 243812330 430
813 1100 850 0 1 36461964 430
1305 1100 700 1 1 36341941 813
1305 1100 800 1 1 31301339 813
1305 1100 800 4 1 55774728 813
1305 1150 800 0 1 19301010 813
1305 1150 850 0 1 5274702 813
1305 1200 850 0 1 3597056 813
1305 1200 900 0 1 8352974 813
1305 1200 950 0 1 35428487 813
1305 1100 900 4 1 37906474 1200
1700 1100 900 7 0 64852290 1200
1700 1100 1000 12 0 37780697 1500
2100 1200 1000 12 0 7856808 1500
2200 1100 900 20 0 9294692 1500
2200 1150 900 12 0 10737807 1500
2200 1200 1000 12 0 15422073 1500
2200 1200 1000 20 0 12471390 1500
2300 1150 1000 32 0 4320768 1800
2400 1200 900 20 0 8334225 1500
2400 1100 900 32 0 3033142 1800
2400 1150 1000 32 0 10929369 1800
2500 1100 900 32 0 531464 1800
2500 1150 900 32 0 820087 1800
2600 1150 900 32 0 3353081 1800
2700 1200 900 32 0 245861 1800
2700 1200 1000 32 0 1913922 2100
2800 1200 1000 32 0 3074025 2100
2800 1200 1000 80 0 4088575 2100
2900 1200 1000 32 0 2168458 2100
2900 1200 1000 80 0 2165753 2100
3000 1200 1000 32 0 1771713 2100
3000 1200 1000 80 0 2207031 2100
3100 1200 900 80 0 2146264 2100
3100 1200 1000 32 0 1388718 2100
3200 1200 900 80 0 1512524 2100
3200 1300 1000 32 0 1403596 2100
3300 1200 900 80 0 2251789 2100
3400 1300 900 80 0 1499918 2100
3500 1300 900 80 0 1641690 2100
3600 1300 900 80 0 1051897 2100
3700 1300 900 80 0 146901 2100
R 440 450 793 1291 3 15 242166933 0 13686561 0 0 0 0 0 0
440 950 850 0 1 240503439 440
800 1100 850 0 1 17082155 440
800 1100 900 0 1 2372814 440
850 1100 950 0 1 37679490 793
1291 1100 700 1 1 36159557 793
1291 1100 800 1 1 33135092 793
1291 1100 800 4 1 55452770 793
1291 1150 800 0 1 21751771 793
1291 1150 850 0 1 7840931 793
1291 1150 900 0 1 10725686 793
1291 1200 900 0 1 4819237 793
1291 1200 950 0 1 12139290 793
1291 1100 900 4 1 38124872 1200
1600 1100 900 7 0 65248078 1200
1600 1100 1000 12 0 8429159 1500
1700 1100 1000 12 0 35613348 1500
2200 1100 900 20 0 4482438 1500
2200 1150 900 12 0 6059763 1500
2200 1200 1000 12 0 26598752 1500
2200 1200 1000 20 0 13290513 1500
2300 1200 900 20 0 3094125 1500
2300 1150 1000 32 0 4778421 1800
2400 1200 900 20 0 9918148 1500
2400 1100 900 32 0 2951051 1800
2400 1150 1000 32 0 10575704 1800
2500 1150 900 32 0 1039146 1800
2600 1150 900 32 0 3603107 1800
2700 1200 900 32 0 213437 1800
2700 1200 1000 32 0 1969324 2100
2800 1200 1000 32 0 3246499 2100
2800 1200 1000 80 0 4191635 2100
2900 1200 1000 32 0 1446681 2100
2900 1200 1000 80 0 2138780 2100
3000 1200 1000 32 0 2049606 2100
3000 1200 1000 80 0 2192010 2100
3100 1200 900 80 0 2228479 2100
3100 1200 1000 32 0 1156327 2100
3100 1300 1000 32 0 522631 2100
3200 1200 900 80 0 505599 2100
3200 1300 1000 32 0 1156089 2100
3300 1200 900 80 0 2627044 2100
3400 1300 900 80 0 1799058 2100
3500 1300 900 80 0 1731161 2100
3600 1300 900 80 0 1082714 2100
3700 1300 900 80 0 220601 2100
R 450 460 774 1278 3 15 235072320 0 13720485 0 0 0 0 0 0
450 950 850 0 1 233315444 450
800 1100 850 0 1 16785191 450
800 1100 900 0 1 14092111 450
800 1100 950 0 1 34001957 774
1000 1100 900 0 1 10815749 774
1278 1100 700 1 1 37059165 774
1278 1100 800 1 1 33208849 774
1278 1100 800 4 1 58302408 774
1278 1150 800 0 1 22868286 774
1278 1150 850 0 1 7431112 774
1278 1150 900 0 1 7839013 774
1278 1200 900 0 1 6841666 774
1278 1100 900 4 1 40561421 1200
1600 1100 900 7 0 65000355 1200
1600 1100 1000 12 0 11260011 1500
1700 1100 1000 12 0 35884091 1500
2200 1100 900 20 0 6499065 1500
2200 1150 900 12 0 9499622 1500
2200 1200 1000 12 0 22148078 1500
2200 1200 1000 20 0 13003772 1500
2300 1200 900 20 0 864924 1500
2300 1150 1000 32 0 7005060 1800
2400 1200 900 20 0 9714178 1500
2400 1100 900 32 0 3505270 1800
2400 1150 1000 32 0 8792841 1800
2500 1150 900 32 0 301007 1800
2600 1150 900 32 0 4131945 1800
2600 1150 1000 32 0 383369 2100
2700 1200 1000 32 0 1337280 2100
2800 1200 1000 32 0 3456461 2100
2800 1200 1000 80 0 4193551 2100
2900 1200 1000 32 0 1404255 2100
2900 1200 1000 80 0 2148374 2100
3000 1200 1000 32 0 1944850 2100
3000 1200 1000 80 0 2208510 2100
3100 1200 900 80 0 2228993 2100
3100 1200 1000 32 0 1060138 2100
3100 1300 1000 32 0 660837 2100
3200 1200 900 80 0 539735 2100
3200 1300 1000 32 0 1243297 2100
3300 1200 900 80 0 2802044 2100
3400 1300 900 80 0 1734916 2100
3500 1300 900 80 0 1613954 2100
3600 1300 900 80 0 1130967 2100
3700 1300 900 80 0 183095 2100
R 460 470 756 1264 3 15 228251591 0 13683717 0 0 0 0 0 0
460 950 800 0 1 3131144 460
460 950 850 0 1 225778438 460
800 1100 850 0 1 14234036 460
800 1100 900 0 1 21457748 460
800 1100 950 0 1 33036890 756
950 1100 900 0 1 1708582 756
1000 1100 900 0 1 6102057 756
1150 1100 850 0 1 11211473 756
1264 1100 700 1 1 38491145 756
1264 1100 800 1 1 33086828 756
1264 1100 800 4 1 61329242 756
1264 1150 800 0 1 22918157 756
1264 1150 850 0 1 11717123 756
1264 1150 900 0 1 2219793 756
1264 1100 900 4 1 42090375 1200
1600 1100 900 7 0 67282359 1200
1600 1100 1000 12 0 10448988 1500
1700 1100 1000 12 0 33469155 1500
2200 1100 900 20 0 6878521 1500
2200 1150 900 12 0 8158666 1500
2200 1200 1000 12 0 24955028 1500
2200 1200 1000 20 0 13770417 1500
2300 1200 900 20 0 501921 1500
2300 1150 1000 32 0 7894546 1800
2400 1200 900 20 0 9584051 1500
2400 1100 900 32 0 3531176 1800
2400 1150 1000 32 0 8192479 1800
2500 1100 900 32 0 606566 1800
2600 1150 900 32 0 4202125 1800
2700 1200 900 32 0 51476 1800
2700 1200 1000 32 0 944383 2100
2800 1200 900 32 0 83919 1800
2800 1200 1000 32 0 3806147 2100
2800 1200 1000 80 0 4280953 2100
2900 1200 1000 32 0 1092231 2100
2900 1200 1000 80 0 2150878 2100
3000 1200 1000 32 0 1796412 2100
3000 1200 1000 80 0 2215312 2100
3100 1200 900 80 0 2264884 2100
3100 1200 1000 32 0 701583 2100
3100 1300 1000 32 0 1036087 2100
3200 1200 900 80 0 412168 2100
3200 1300 1000 32 0 1465172 2100
3300 1200 900 80 0 2718868 2100
3400 1300 900 80 0 1749725 2100
3500 1300 900 80 0 1741398 2100
3600 1300 900 80 0 1149634 2100
3700 1300 900 80 0 214461 2100
R 470 476 746 1257 3 15 214900261 0 13821124 0 0 0 0 0 0
470 950 800 0 1 210357760 470
470 1000 900 0 1 46025889 470
800 1100 900 0 1 33050746 470
950 1100 900 0 1 29513416 746
1250 1100 800 0 1 11001743 746
1257 1100 700 1 1 40031127 746
1257 1100 800 1 1 30398482 746
1257 1100 800 4 1 57324119 746
1257 1200 800 0 1 20810399 746
1257 1200 900 0 1 9642425 746
1257 1100 900 4 1 15280023 1200
1257 1100 1000 4 1 12167475 1200
1600 1100 800 4 0 39701422 1200
1600 1100 900 4 0 16096075 1200
1600 1100 900 12 0 14283121 1200
1600 1100 1000 12 0 43172516 1200
1700 1100 900 12 0 19267758 1200
2200 1200 900 12 0 7112545 1500
2200 1200 1000 12 0 24646992 1500
2200 1100 1000 32 0 20039476 1800
2300 1200 900 12 0 9948047 1500
2300 1100 1000 32 0 2815327 1800
2300 1200 1000 32 0 5077292 1800
2400 1200 900 12 0 8771248 1500
2400 1100 900 32 0 5179431 1800
2400 1100 1000 32 0 1766676 1800
2400 1200 1000 32 0 3838870 1800
2600 1100 900 32 0 4182445 1800
2700 1200 900 32 0 790513 1800
2800 1200 1000 32 0 1176594 2100
2800 1200 1000 80 0 4751151 2100
2900 1200 900 32 0 152500 1800
2900 1200 1000 32 0 4941507 2100
2900 1200 1000 80 0 2151633 2100
3000 1200 900 80 0 981923 2100
3000 1200 1000 32 0 2508385 2100
3000 1200 1000 80 0 1499349 2100
3100 1200 900 80 0 1409020 2100
3200 1200 900 80 0 1076961 2100
3200 1300 1000 32 0 810711 2100
3300 1200 900 80 0 2162176 2100
3300 1300 900 80 0 345717 2100
3400 1300 900 80 0 1821236 2100
3500 1300 900 80 0 1873266 2100
3600 1300 900 80 0 996778 2100
3700 1300 900 80 0 126372 2100
R 476 482 735 1249 3 15 211654804 0 13786173 0 0 0 0 0 0
476 950 800 0 1 194855446 476
476 1000 900 0 1 59416589 476
800 1100 900 0 1 36899882 476
1000 1100 900 0 1 25902746 735
1200 1100 800 0 1 9764478 735
1249 1100 700 1 1 41183582 735
1249 1100 800 1 1 30908328 735
1249 1100 800 4 1 57447867 735
1249 1200 800 0 1 21559628 735
1249 1200 900 0 1 10740193 735
1249 1100 900 4 1 15741683 1200
1249 1100 1000 4 1 13169034 1200
1600 1100 800 4 0 38278588 1200
1600 1100 900 4 0 18260293 1200
1600 1100 900 12 0 17248991 1200
1600 1100 1000 12 0 45839500 1200
1700 1100 900 12 0 9568437 1200
2100 1200 1000 12 0 7607698 1500
2200 1200 900 12 0 6327447 1500
2200 1200 1000 12 0 22909321 1500
2200 1100 1000 32 0 21181745 1800
2300 1200 900 12 0 8004702 1500
2300 1100 1000 32 0 4098300 1800
2300 1200 1000 32 0 5632981 1800
2400 1200 900 12 0 10135180 1500
2400 1100 900 32 0 5235550 1800
2400 1100 1000 32 0 2053046 1800
2400 1200 1000 32 0 898485 1800
2500 1100 900 32 0 63794 1800
2600 1100 900 32 0 3438593 1800
2700 1200 900 32 0 618706 1800
2800 1200 1000 32 0 1187354 2100
2800 1200 1000 80 0 4883840 2100
2900 1200 900 32 0 733958 1800
2900 1200 1000 32 0 4854218 2100
2900 1200 1000 80 0 2103819 2100
3000 1200 900 80 0 636698 2100
3000 1200 1000 32 0 2545217 2100
3000 1200 1000 80 0 1836614 2100
3100 1200 900 80 0 1465274 2100
3200 1200 900 80 0 1108712 2100
3200 1300 1000 32 0 697399 2100
3300 1200 900 80 0 2097871 2100
3300 1300 900 80 0 301065 2100
3400 1300 900 80 0 1843162 2100
3500 1300 900 80 0 1910889 2100
3600 1300 900 80 0 1022386 2100
3700 1300 900 80 0 139762 2100
R 482 488 725 1241 3 15 207282907 0 13690786 0 0 0 0 0 0
482 950 800 0 1 207877482 482
482 1000 900 0 1 44723514 482
800 1100 900 0 1 40581159 482
1000 1100 900 0 1 22319445 725
1200 1100 800 0 1 11156736 725
1241 1100 700 0 1 20360680 725
1241 1100 700 1 1 42408532 725
1241 1100 800 1 1 23962438 725
1241 1100 800 4 1 56439498 725
1241 1200 800 0 1 8413820 725
1241 1200 900 0 1 12484077 725
1241 1100 900 4 1 16289479 1200
1241 1100 1000 4 1 13275333 1200
1600 1100 800 4 0 38159611 1200
1600 1100 900 4 0 19353942 1200
1600 1100 900 12 0 21453480 1200
1600 1100 1000 12 0 45628880 1200
1700 1100 900 12 0 2143367 1200
2100 1200 1000 12 0 10719403 1500
2200 1200 900 12 0 7767688 1500
2200 1200 1000 12 0 22629505 1500
2200 1100 1000 32 0 19759461 1800
2300 1200 900 12 0 10168123 1500
2300 1100 1000 32 0 2826605 1800
2300 1200 1000 32 0 6913475 1800
2400 1200 900 12 0 7902062 1500
2400 1100 900 32 0 7555429 1800
2400 1100 1000 32 0 1649594 1800
2400 1200 1000 32 0 2139368 1800
2600 1100 900 32 0 558759 1800
2700 1200 900 32 0 21431 1800
2700 1200 1000 80 0 506025 2100
2800 1200 1000 32 0 1264375 2100
2800 1200 1000 80 0 4606681 2100
2900 1200 1000 32 0 7063540 2100
2900 1200 1000 80 0 2121420 2100
3000 1200 900 80 0 466274 2100
3000 1200 1000 32 0 2591434 2100
3000 1200 1000 80 0 1897013 2100
3100 1200 900 80 0 1481608 2100
3200 1200 900 80 0 1515025 2100
3200 1300 1000 32 0 578393 2100
3300 1200 900 80 0 2210879 2100
3300 1300 900 80 0 231611 2100
3400 1300 900 80 0 1410028 2100
3500 1300 900 80 0 2164289 2100
3600 1300 900 80 0 957876 2100
3700 1300 900 80 0 117482 2100
R 488 494 715 1233 3 15 204922385 0 13712471 0 0 0 0 0 0
488 950 800 0 1 165472413 488
488 1000 900 0 1 74471744 488
750 1100 900 0 1 30631703 488
800 1100 900 0 1 24296041 488
1050 1100 900 0 1 14557982 715
1200 1100 800 0 1 2297566 715
1233 1100 700 0 1 19829972 715
1233 1100 700 1 1 43460429 715
1233 1100 800 0 1 8236322 715
1233 1100 800 1 1 23205072 715
1233 1100 800 4 1 57777972 715
1233 1200 800 0 1 9919769 715
1233 1200 900 0 1 16924490 715
1233 1100 900 4 1 14129015 1200
1233 1100 1000 4 1 14448783 1200
1600 1100 800 4 0 37928698 1200
1600 1100 900 4 0 22720232 1200
1600 1100 900 12 0 22039638 1200
1600 1100 1000 12 0 46121929 1200
2100 1200 1000 12 0 13546825 1500
2200 1200 900 12 0 6532141 1500
2200 1200 1000 12 0 21796617 1500
2200 1100 1000 32 0 25057668 1800
2300 1200 900 12 0 10169287 1500
2300 1100 1000 32 0 2631407 1800
2300 1200 1000 32 0 1910520 1800
2400 1200 900 12 0 7899168 1500
2400 1100 900 32 0 7135466 1800
2400 1100 1000 32 0 1951092 1800
2400 1200 1000 32 0 2231409 1800
2600 1100 1000 32 0 213637 2100
2700 1200 1000 32 0 749990 2100
2800 1200 1000 32 0 1608428 2100
2800 1200 1000 80 0 4921690 2100
2900 1200 1000 32 0 6543143 2100
2900 1200 1000 80 0 2133335 2100
3000 1200 900 80 0 813984 2100
3000 1200 1000 32 0 2762931 2100
3000 1200 1000 80 0 1526405 2100
3100 1200 900 80 0 1483154 2100
3200 1200 900 80 0 1484987 2100
3200 1300 1000 32 0 505908 2100
3300 1200 900 80 0 2200378 2100
3300 1300 900 80 0 228371 2100
3400 1300 900 80 0 1463751 2100
3500 1300 900 80 0 2144715 2100
3600 1300 900 80 0 929150 2100
3700 1300 900 80 0 119840 2100
R 494 500 705 1226 3 15 200800212 0 13695318 0 0 0 0 0 0
494 950 800 0 1 165150000 494
494 1000 900 0 1 73197667 494
750 1100 900 0 1 29518480 494
800 1100 900 0 1 29147579 494
1050 1100 900 0 1 5981317 705
1226 1100 700 0 1 20749530 705
1226 1100 700 1 1 43078942 705
1226 1100 800 0 1 10317047 705
1226 1100 800 1 1 24475606 705
1226 1100 800 4 1 58287962 705
1226 1200 800 0 1 9786088 705
1226 1200 900 0 1 23737350 705
1226 1100 900 4 1 15198628 1200
1226 1100 1000 4 1 14959914 1200
1600 1100 800 4 0 39085656 1200
1600 1100 900 4 0 22151864 1200
1600 1100 900 12 0 22913616 1200
1600 1100 1000 12 0 45801161 1200
2100 1200 1000 12 0 9608986 1500
2200 1200 900 12 0 6330430 1500
2200 1200 1000 12 0 25337875 1500
2200 1100 1000 32 0 22218807 1800
2300 1200 900 12 0 9850054 1500
2300 1100 1000 32 0 2764045 1800
2300 1200 1000 32 0 4608683 1800
2400 1200 900 12 0 8112689 1500
2400 1100 900 32 0 7288666 1800
2400 1100 1000 32 0 1828804 1800
2400 1200 1000 32 0 2120792 1800
2700 1200 1000 32 0 621784 2100
2800 1200 1000 32 0 1985957 2100
2800 1200 1000 80 0 4924010 2100
2900 1200 1000 32 0 6358331 2100
2900 1200 1000 80 0 2106493 2100
3000 1200 900 80 0 556014 2100
3000 1200 1000 32 0 2809517 2100
3000 1200 1000 80 0 1763146 2100
3100 1200 900 80 0 1496503 2100
3200 1200 900 80 0 1481057 2100
3200 1300 1000 32 0 494620 2100
3300 1200 900 80 0 2049384 2100
3300 1300 900 80 0 361683 2100
3400 1300 900 80 0 1437639 2100
3500 1300 900 80 0 2142685 2100
3600 1300 900 80 0 984870 2100
3700 1300 900 80 0 122565 2100
R 500 506 695 1218 3 15 201975315 0 13513046 0 0 0 0 0 0
500 950 850 0 1 190237885 500
500 1000 900 0 1 30965077 500
750 1100 900 0 1 25198939 500
750 1100 950 0 1 7047211 695
800 1100 900 0 1 15052727 500
850 1100 900 0 1 13090096 500
1200 1150 900 0 1 38896948 695
1218 1100 700 0 1 28905166 695
1218 1100 700 1 1 56577732 695
1218 1150 800 0 1 12073998 695
1218 1150 850 0 1 15798043 695
1218 1100 900 2 1 55438355 1200
1218 1100 900 4 1 17372116 1200
1218 1100 1000 4 1 28709963 1200
1550 1100 900 4 0 28600842 1200
1600 1100 900 4 0 5753769 1200
1600 1100 900 7 0 60915350 1200
2100 1200 900 7 0 9097156 1200
2100 1200 1000 12 0 19873637 1500
2200 1200 900 7 0 6611879 1200
2200 1100 900 20 0 1768587 1500
2200 1150 900 12 0 8582376 1500
2200 1200 1000 12 0 25038888 1500
2200 1200 1000 20 0 12517048 1500
2300 1200 900 20 0 6032672 1500
2300 1150 1000 32 0 6042938 1800
2400 1200 900 20 0 9697438 1500
2400 1100 900 32 0 3900470 1800
2400 1150 1000 32 0 9891768 1800
2600 1150 900 32 0 4980530 1800
2700 1200 900 32 0 56394 1800
2700 1200 1000 32 0 66285 2100
2800 1200 1000 32 0 4406369 2100
2800 1200 1000 80 0 4668265 2100
2900 1200 1000 32 0 1089014 2100
2900 1200 1000 80 0 2153343 2100
3000 1200 1000 32 0 2128780 2100
3000 1200 1000 80 0 2303705 2100
3100 1200 900 80 0 2282406 2100
3100 1300 1000 32 0 1187528 2100
3200 1300 1000 32 0 1412300 2100
3300 1200 900 80 0 2142404 2100
3300 1300 900 80 0 23352 2100
3400 1300 900 80 0 1572119 2100
3500 1300 900 80 0 2808276 2100
3600 1300 900 80 0 1139291 2100
3700 1300 900 80 0 202231 2100
R 506 512 685 1211 3 15 197857116 0 13445469 0 0 0 0 0 0
506 950 800 0 1 11284590 506
506 950 850 0 1 180090639 506
506 1000 900 0 1 30715624 506
750 1100 900 0 1 24536455 506
750 1100 950 0 1 22320259 506
750 1100 950 0 1 1017320 685
900 1100 900 0 1 9387827 506
1200 1150 900 0 1 41059859 685
1211 1100 700 0 1 29384570 685
1211 1100 700 1 1 57592673 685
1211 1150 800 0 1 12103237 685
1211 1150 850 0 1 16588781 685
1211 1100 900 2 1 58064086 1200
1211 1100 900 4 1 14888146 1200
1211 1100 1000 4 1 26120977 1200
1550 1100 900 4 0 33270699 1200
1600 1100 900 4 0 5856712 1200
1600 1100 900 7 0 60344641 1200
2100 1200 900 7 0 16182757 1200
2100 1200 1000 12 0 11191348 1500
2200 1100 900 20 0 2119076 1500
2200 1150 900 12 0 10521713 1500
2200 1200 1000 12 0 32681487 1500
2200 1200 1000 20 0 11363846 1500
2300 1200 900 20 0 5720825 1500
2300 1150 1000 32 0 6912975 1800
2400 1200 900 20 0 9579296 1500
2400 1100 900 32 0 3769101 1800
2400 1150 1000 32 0 9261619 1800
2600 1150 900 32 0 3742030 1800
2700 1200 900 32 0 1237629 1800
2800 1200 900 32 0 850673 1800
2800 1200 1000 32 0 3521989 2100
2800 1200 1000 80 0 4784625 2100
2900 1200 1000 32 0 1101877 2100
2900 1200 1000 80 0 2155314 2100
3000 1200 1000 32 0 2399712 2100
3000 1200 1000 80 0 2225636 2100
3100 1200 900 80 0 2352392 2100
3100 1300 1000 32 0 1206274 2100
3200 1300 1000 32 0 1113886 2100
3300 1200 900 80 0 2087049 2100
3400 1300 900 80 0 1499156 2100
3500 1300 900 80 0 2853532 2100
3600 1300 900 80 0 1275942 2100
3700 1300 900 80 0 158587 2100
R 512 518 675 1204 3 15 194575156 0 13521138 0 0 0 0 0 0
512 950 850 0 1 215681753 512
750 1100 900 0 1 6197609 512
750 1100 950 0 1 18285234 512
750 1100 950 0 1 26248963 675
900 1100 900 0 1 16599719 512
1050 1150 900 0 1 17472728 512
1200 1150 900 0 1 20716735 675
1204 1100 700 0 1 29148742 675
1204 1100 700 1 1 59185081 675
1204 1150 800 0 1 12311372 675
1204 1150 850 0 1 16534140 675
1204 1100 900 2 1 61494257 1200
1204 1100 1000 4 1 32483154 1200
1550 1100 900 4 0 41177386 1200
1600 1100 900 4 0 3157772 1200
1600 1100 900 7 0 56579844 1200
2100 1200 900 7 0 28429659 1200
2100 1200 1000 12 0 3391467 1500
2200 1100 900 20 0 2198509 1500
2200 1150 900 12 0 10500506 1500
2200 1200 1000 12 0 32426140 1500
2200 1200 1000 20 0 11529280 1500
2300 1200 900 20 0 6102778 1500
2300 1150 1000 32 0 8716909 1800
2400 1200 900 20 0 9000832 1500
2400 1100 900 32 0 3865429 1800
2400 1150 1000 32 0 7773365 1800
2600 1150 900 32 0 2451051 1800
2700 1200 900 32 0 2511947 1800
2700 1200 1000 32 0 427754 2100
2800 1200 900 32 0 390794 1800
2800 1200 1000 32 0 3820546 2100
2800 1200 1000 80 0 4427188 2100
2900 1200 1000 32 0 349628 2100
2900 1200 1000 80 0 2158522 2100
3000 1200 1000 32 0 2804786 2100
3000 1200 1000 80 0 2239340 2100
3100 1200 900 80 0 2169762 2100
3100 1200 1000 32 0 676019 2100
3100 1300 1000 32 0 799233 2100
3200 1200 900 80 0 775181 2100
3200 1300 1000 32 0 1098553 2100
3300 1200 900 80 0 2425956 2100
3400 1300 900 80 0 1063966 2100
3500 1300 900 80 0 2440940 2100
3600 1300 900 80 0 1300826 2100
3700 1300 900 80 0 162376 2100
R 518 524 666 1197 3 15 190165847 0 13443358 0 0 0 0 0 0
518 950 800 0 1 13336618 518
518 950 850 0 1 180925444 518
518 1000 900 0 1 25740076 518
750 1100 900 0 1 22266430 518
750 1100 950 0 1 23677153 518
900 1100 900 0 1 4276578 518
1050 1150 900 0 1 32177911 518
1150 1150 900 0 1 18715625 666
1197 1100 700 0 1 28506905 666
1197 1100 700 1 1 66237076 666
1197 1100 700 4 1 83012845 666
1197 1150 800 0 1 13289627 666
1197 1150 850 0 1 16314824 666
1550 1100 900 4 0 50631974 1200
1600 1100 900 4 0 4950545 1200
1600 1100 900 7 0 56376614 1200
2100 1200 900 7 0 23848583 1200
2100 1200 1000 12 0 6288596 1500
2200 1100 900 20 0 2162329 1500
2200 1150 900 12 0 10151841 1500
2200 1200 1000 12 0 31677017 1500
2200 1200 1000 20 0 12184778 1500
2300 1200 900 20 0 5724400 1500
2300 1150 1000 32 0 8973993 1800
2400 1200 900 20 0 8974888 1500
2400 1100 900 32 0 3737301 1800
2400 1150 1000 32 0 7551721 1800
2600 1150 900 32 0 4000445 1800
2700 1200 900 32 0 473206 1800
2800 1200 900 32 0 2144618 1800
2800 1200 1000 32 0 3219622 2100
2800 1200 1000 80 0 4672219 2100
2900 1200 1000 80 0 1855364 2100
3000 1200 1000 32 0 3041470 2100
3000 1200 1000 80 0 2393737 2100
3100 1200 900 80 0 2201048 2100
3100 1200 1000 32 0 375795 2100
3100 1300 1000 32 0 893410 2100
3200 1200 900 80 0 594857 2100
3200 1300 1000 32 0 1142746 2100
3300 1200 900 80 0 2268238 2100
3400 1300 900 80 0 1188478 2100
3500 1300 900 80 0 2546097 2100
3600 1300 900 80 0 1288074 2100
3700 1300 900 80 0 179702 2100
R 524 530 656 1190 3 15 186639427 0 13491899 0 0 0 0 0 0
524 950 800 0 1 19534289 524
524 950 850 0 1 172974345 524
524 1000 900 0 1 25966753 524
750 1100 900 0 1 21646862 524
750 1100 950 0 1 24859661 524
1050 1150 900 0 1 38601863 524
1150 1150 900 0 1 18661212 656
1190 1100 700 0 1 29287686 656
1190 1100 700 1 1 67620134 656
1190 1100 700 4 1 83690922 656
1190 1100 800 0 1 5917287 656
1190 1150 800 0 1 9851119 656
1190 1150 850 0 1 12531798 656
1550 1100 900 4 0 52463061 1200
1600 1100 900 4 0 4196105 1200
1600 1100 900 7 0 53713612 1200
2100 1200 900 7 0 29468337 1200
2100 1200 1000 12 0 1540885 1500
2200 1100 900 20 0 2248136 1500
2200 1150 900 12 0 11045293 1500
2200 1200 1000 12 0 32872598 1500
2200 1200 1000 20 0 9246045 1500
2300 1100 800 20 0 3636380 1500
2300 1200 900 20 0 7851036 1500
2300 1150 1000 32 0 6450943 1800
2400 1200 900 20 0 6477130 1500
2400 1100 900 32 0 4512636 1800
2400 1150 1000 32 0 8951742 1800
2600 1150 900 32 0 2868072 1800
2700 1200 900 32 0 693167 1800
2800 1200 900 32 0 1767987 1800
2800 1200 1000 32 0 3944946 2100
2800 1200 1000 80 0 4297426 2100
2900 1200 1000 80 0 2056573 2100
3000 1200 1000 32 0 3117803 2100
3000 1200 1000 80 0 2279723 2100
3100 1200 900 80 0 2110944 2100
3100 1200 1000 32 0 1008273 2100
3100 1300 1000 32 0 380994 2100
3200 1200 900 80 0 959160 2100
3200 1300 1000 32 0 1113816 2100
3300 1200 900 80 0 2402451 2100
3400 1300 900 80 0 1003648 2100
3500 1300 900 80 0 2420509 2100
3600 1300 900 80 0 1284924 2100
3700 1300 900 80 0 140414 2100
R 530 536 647 1183 3 15 183041811 0 13519799 0 0 0 0 0 0
530 950 800 0 1 16901835 530
530 950 850 0 1 175709901 530
530 1000 900 0 1 23997319 530
750 1100 900 0 1 15839707 530
750 1100 950 0 1 25213901 530
1050 1100 850 0 1 12811397 530
1050 1150 900 0 1 30465418 530
1100 1100 850 0 1 5650360 647
1150 1150 900 0 1 19068255 647
1183 1100 700 0 1 29627049 647
1183 1100 700 1 1 68138076 647
1183 1100 700 4 1 82403809 647
1183 1150 800 0 1 13492096 647
1183 1150 850 0 1 13076234 647
1500 1100 900 4 0 51110114 1200
1600 1100 900 4 0 7424267 1200
1600 1100 900 7 0 50684788 1200
2100 1200 900 7 0 33330678 1200
2200 1200 900 7 0 4016681 1200
2200 1100 900 20 0 1597375 1500
2200 1150 900 12 0 12390020 1500
2200 1200 1000 12 0 30593952 1500
2200 1200 1000 20 0 5852688 1500
2300 1100 800 20 0 2719671 1500
2300 1200 900 20 0 10068672 1500
2300 1150 1000 32 0 7446137 1800
2400 1200 900 20 0 6951498 1500
2400 1100 900 32 0 5867853 1800
2400 1150 1000 32 0 7855715 1800
2600 1150 900 32 0 1492081 1800
2700 1200 900 32 0 269286 1800
2800 1200 900 32 0 1944595 1800
2800 1200 1000 32 0 4133348 2100
2800 1200 1000 80 0 3893580 2100
2900 1200 1000 32 0 1135857 2100
2900 1200 1000 80 0 2315193 2100
3000 1200 1000 32 0 2851733 2100
3000 1200 1000 80 0 2151594 2100
3100 1200 900 80 0 2177379 2100
3100 1200 1000 32 0 1500005 2100
3200 1200 900 80 0 1159486 2100
3200 1300 1000 32 0 796410 2100
3300 1200 900 80 0 2761600 2100
3400 1300 900 80 0 822401 2100
3500 1300 900 80 0 2202647 2100
3600 1300 900 80 0 1231593 2100
3700 1300 900 80 0 94158 2100
R 536 542 637 1176 3 15 179715391 0 13521055 0 0 0 0 0 0
536 950 800 0 1 27095622 536
536 950 850 0 1 166946620 536
536 1000 900 0 1 24350630 536
750 1100 900 0 1 93125 536
750 1100 950 0 1 38497952 536
1050 1150 900 0 1 48805902 536
1100 1100 850 0 1 3297243 637
1100 1150 900 0 1 13106750 637
1176 1100 700 0 1 30112319 637
1176 1100 700 1 1 68898164 637
1176 1100 700 4 1 83707521 637
1176 1150 800 0 1 12241373 637
1176 1150 850 0 1 15726094 637
1500 1100 900 4 0 59354439 1200
1500 1100 1000 7 0 2035602 1200
1600 1100 900 7 0 50852104 1200
2100 1200 900 7 0 33300083 1200
2200 1200 900 7 0 3370851 1200
2200 1100 900 20 0 1446792 1500
2200 1150 900 12 0 9197387 1500
2200 1200 1000 12 0 32715872 1500
2200 1200 1000 20 0 8925407 1500
2300 1100 800 20 0 2370802 1500
2300 1200 900 20 0 8663173 1500
2300 1150 1000 32 0 8232571 1800
2400 1200 900 20 0 7233660 1500
2400 1100 900 32 0 4274936 1800
2400 1100 1000 32 0 1047797 1800
2400 1150 1000 32 0 7456421 1800
2600 1150 900 32 0 1611067 1800
2700 1200 900 32 0 470346 1800
2800 1200 900 32 0 2284267 1800
2800 1200 1000 32 0 3966740 2100
2800 1200 1000 80 0 4071320 2100
2900 1200 1000 32 0 664090 2100
2900 1200 1000 80 0 2177190 2100
3000 1200 1000 32 0 2935968 2100
3000 1200 1000 80 0 2032616 2100
3100 1200 900 80 0 2272492 2100
3100 1200 1000 32 0 1541329 2100
3200 1200 900 80 0 1120416 2100
3200 1300 1000 32 0 929913 2100
3300 1200 900 80 0 2743880 2100
3400 1300 900 80 0 834390 2100
3500 1300 900 80 0 2200906 2100
3600 1300 900 80 0 1215167 2100
3700 1300 900 80 0 134266 2100
R 542 548 629 1169 3 15 175266310 0 13567901 0 0 0 0 0 0
542 950 800 0 1 1695765 542
542 950 850 0 1 35791674 542
542 1000 850 0 1 156453225 542
542 1000 900 0 1 23870404 542
750 1100 950 0 1 38674912 542
1050 1150 900 0 1 48523754 542
1050 1100 850 0 1 14895867 629
1100 1150 900 0 1 4262586 542
1169 1100 700 2 1 17839288 542
1169 1100 700 0 1 30146140 629
1169 1100 700 1 1 60140520 629
1169 1100 700 4 1 77371341 629
1169 1150 800 0 1 12658449 629
1169 1150 850 0 1 13503337 629
1500 1100 900 4 0 57948535 1200
1500 1100 1000 7 0 13196627 1200
1600 1100 900 7 0 43594663 1200
2100 1200 900 7 0 30032152 1200
2200 1200 900 7 0 5935581 1200
2200 1150 900 12 0 11976178 1500
2200 1200 1000 12 0 30333438 1500
2200 1200 1000 20 0 3704788 1500
2300 1100 800 20 0 3005634 1500
2300 1200 900 20 0 14598015 1500
2300 1150 1000 32 0 7383699 1800
2400 1200 900 20 0 6899837 1500
2400 1100 900 32 0 4197211 1800
2400 1100 1000 32 0 1098426 1800
2400 1150 1000 32 0 7911418 1800
2600 1150 900 32 0 1945717 1800
2700 1200 900 32 0 1282364 1800
2800 1200 900 32 0 1324586 1800
2800 1200 1000 32 0 4307288 2100
2800 1200 1000 80 0 3942739 2100
2900 1200 1000 80 0 2027738 2100
3000 1200 1000 32 0 2924798 2100
3000 1200 1000 80 0 2247569 2100
3100 1200 900 80 0 2132160 2100
3100 1200 1000 32 0 1584471 2100
3200 1200 900 80 0 1163983 2100
3200 1300 1000 32 0 1318641 2100
3300 1200 900 80 0 2726616 2100
3400 1300 900 80 0 835812 2100
3500 1300 900 80 0 2202535 2100
3600 1300 900 80 0 1241022 2100
3700 1300 900 80 0 114313 2100
R 548 554 620 1162 3 15 171799312 0 13721716 0 0 0 0 0 0
548 950 800 0 1 17556211 548
548 950 850 0 1 7068182 548
548 1000 850 0 1 169634267 548
548 1000 900 0 1 33113765 548
750 1100 950 0 1 34400569 548
1050 1150 900 0 1 44864735 548
1050 1100 850 0 1 5745058 620
1100 1150 900 0 1 10269818 620
1162 1100 700 2 1 67890204 548
1162 1100 700 0 1 30567922 620
1162 1100 700 1 1 45628341 620
1162 1150 800 0 1 12386537 620
1162 1150 850 0 1 14111073 620
1500 1100 900 4 0 99490578 1200
1500 1100 1000 7 0 26306644 1200
1600 1100 900 7 0 36660223 1200
2100 1200 900 7 0 27895321 1200
2200 1200 900 7 0 6593408 1200
2200 1150 900 12 0 9726750 1500
2200 1200 1000 12 0 34177945 1500
2300 1100 800 20 0 6296470 1500
2300 1200 900 20 0 14743114 1500
2300 1200 1000 20 0 1338387 1500
2300 1150 1000 32 0 3948555 1800
2400 1200 900 20 0 4875013 1500
2400 1100 900 32 0 4503881 1800
2400 1100 1000 32 0 1190200 1800
2400 1150 1000 32 0 9744141 1800
2600 1150 900 32 0 3091093 1800
2700 1200 900 32 0 932569 1800
2700 1200 1000 32 0 20609 2100
2800 1200 1000 32 0 3659316 2100
2800 1200 1000 80 0 1669885 2100
2900 1200 1000 32 0 452853 2100
2900 1200 1000 80 0 4949997 2100
3000 1200 900 80 0 491981 2100
3000 1200 1000 32 0 4654137 2100
3000 1200 1000 80 0 1727180 2100
3100 1300 900 32 0 1501787 1800
3100 1200 900 80 0 2052632 2100
3200 1200 900 80 0 1356307 2100
3200 1300 1000 32 0 84086 2100
3300 1200 900 80 0 2633734 2100
3400 1300 900 80 0 842922 2100
3500 1300 900 80 0 2228965 2100
3600 1300 900 80 0 1139835 2100
3700 1300 900 80 0 61797 2100
R 554 560 612 1156 2 15 172667258 0 14900648 0 0 0 0 0 0
554 1000 900 0 1 213391946 554
800 1100 900 0 1 14466979 554
850 1100 900 0 1 15879157 554
950 1100 900 0 1 1677833 554
1000 1100 900 0 1 54055566 612
1050 1100 800 0 1 15031545 554
1050 1100 800 0 1 13760059 612
1156 1100 700 0 1 32692484 612
1156 1100 700 1 1 87530973 612
1500 1100 800 4 0 42694382 1200
1500 1100 900 4 0 116149497 1200
1500 1100 1000 12 0 51748870 1500
1600 1100 1000 12 0 33052826 1500
2100 1200 1000 12 0 4866761 1500
2200 1100 800 12 0 8975237 1500
2200 1200 900 12 0 8565354 1500
2200 1200 1000 12 0 18177291 1500
2200 1100 1000 32 0 19002347 1800
2300 1200 900 12 0 5871543 1500
2300 1200 1000 32 0 4913881 1800
2400 1200 800 12 0 4288420 1500
2400 1100 900 32 0 2803479 1800
2400 1100 1000 32 0 1358610 1800
2400 1200 1000 32 0 4399832 1800
2400 1100 1000 32 0 6749854 2100
2600 1100 1000 32 0 401796 2100
2600 1100 1000 80 0 223067 2100
2800 1200 1000 80 0 3024460 2100
2900 1200 1000 32 0 5673623 2100
2900 1200 1000 80 0 3503556 2100
3000 1200 900 80 0 783976 2100
3000 1200 1000 32 0 3546969 2100
3000 1200 1000 80 0 1771896 2100
3000 1300 1000 32 0 1240772 2100
3100 1200 900 80 0 1843351 2100
3200 1200 900 80 0 2779351 2100
3300 1200 900 80 0 2688236 2100
3500 1300 900 80 0 1594420 2100
3600 1300 900 80 0 917736 2100
R 560 566 603 1149 2 15 169834625 0 14636741 0 0 0 0 0 0
560 1000 900 0 1 211323590 560
800 1100 900 0 1 14575435 560
850 1100 900 0 1 14242058 560
950 1100 900 0 1 2764083 560
1000 1100 900 0 1 57698047 603
1050 1100 800 0 1 11588772 560
1050 1100 800 0 1 13636258 603
1100 1100 800 0 1 1769705 560
1100 1100 700 0 1 6642437 603
1149 1100 700 0 1 26006211 603
1149 1100 700 1 1 87481826 603
1500 1100 800 4 0 42280332 1200
1500 1100 900 4 0 98073864 1200
1500 1100 1000 4 0 21363324 1200
1500 1100 1000 12 0 62370101 1500
1600 1100 1000 12 0 22101519 1500
2100 1200 1000 12 0 6425367 1500
2200 1100 800 12 0 14101280 1500
2200 1200 900 12 0 8278205 1500
2200 1200 1000 12 0 17348937 1500
2200 1100 1000 32 0 12958699 1800
2300 1200 900 12 0 1955034 1500
2300 1200 1000 32 0 10571585 1800
2400 1200 800 12 0 4122952 1500
2400 1100 900 32 0 2820772 1800
2400 1100 1000 32 0 1568384 1800
2400 1200 1000 32 0 4228833 1800
2400 1100 1000 32 0 6902734 2100
2800 1200 1000 32 0 293395 2100
2800 1200 1000 80 0 3577796 2100
2900 1200 1000 32 0 5873695 2100
2900 1200 1000 80 0 3278887 2100
3000 1200 900 80 0 588267 2100
3000 1200 1000 32 0 3473717 2100
3000 1200 1000 80 0 1724882 2100
3000 1300 1000 32 0 990600 2100
3100 1200 900 80 0 1893348 2100
3200 1200 900 80 0 2831990 2100
3300 1200 900 80 0 2692862 2100
3400 1300 900 80 0 108186 2100
3500 1300 900 80 0 1630094 2100
3600 1300 900 80 0 909985 2100
3700 1300 900 80 0 89242 2100
R 566 572 595 1142 3 15 163337123 0 13820942 0 0 0 0 0 0
566 950 800 0 1 10929700 566
566 950 850 0 1 6383809 566
566 1000 850 0 1 174653639 566
566 1000 900 0 1 28967638 566
750 1100 950 0 1 41919146 566
1050 1100 850 0 1 740300 595
1100 1100 800 0 1 19428863 595
1100 1150 850 0 1 9760409 595
1100 1150 900 0 1 53867587 595
1142 1100 700 2 1 72179292 566
1142 1100 700 0 1 31874195 595
1142 1100 700 1 1 49067571 595
1142 1150 850 0 1 1073870 595
1450 1100 900 4 0 95670842 1200
1450 1100 900 7 0 45144760 1200
1600 1100 900 7 0 20801057 1200
2100 1200 1000 7 0 29831686 1500
2200 1150 900 12 0 11416420 1500
2200 1200 1000 7 0 12602898 1500
2200 1200 1000 12 0 26793291 1500
2300 1100 800 20 0 1816606 1500
2300 1200 900 12 0 166130 1500
2300 1200 900 20 0 16545573 1500
2300 1150 1000 32 0 10722046 1800
2400 1200 900 20 0 6546393 1500
2400 1100 900 32 0 3288062 1800
2400 1150 1000 32 0 4343592 1800
2400 1100 1000 32 0 5634246 2100
2700 1200 1000 32 0 1089979 2100
2800 1200 1000 32 0 3139420 2100
2800 1200 1000 80 0 1027797 2100
2900 1200 1000 32 0 1925428 2100
2900 1200 1000 80 0 5498196 2100
3000 1200 900 80 0 764060 2100
3000 1200 1000 32 0 3723524 2100
3000 1200 1000 80 0 1346825 2100
3100 1200 900 80 0 2163852 2100
3100 1300 1000 32 0 1519569 2100
3200 1200 900 80 0 1221163 2100
3300 1200 900 80 0 3485070 2100
3400 1300 900 80 0 827517 2100
3500 1300 900 80 0 1612817 2100
3600 1300 900 80 0 1063420 2100
3700 1300 900 80 0 63700 2100
R 572 578 587 1135 3 15 160532084 0 13790926 0 0 0 0 0 0
572 950 800 0 1 14393713 572
572 1000 850 0 1 174110648 572
572 1000 900 0 1 30638430 572
750 1100 950 0 1 47410495 572
1100 1100 800 0 1 11870320 587
1100 1150 900 0 1 49038213 587
1135 1100 700 2 1 73057244 572
1135 1100 700 0 1 31022883 587
1135 1100 700 1 1 50578911 587
1135 1150 800 0 1 10705506 587
1135 1150 850 0 1 9305249 587
1450 1100 900 4 0 97630063 1200
1450 1100 900 7 0 54503491 1200
1600 1100 900 7 0 8961290 1200
2100 1200 1000 7 0 30612397 1500
2200 1150 900 12 0 7777201 1500
2200 1200 1000 7 0 14451060 1500
2200 1200 1000 12 0 26847593 1500
2300 1200 900 12 0 3698933 1500
2300 1200 900 20 0 16172775 1500
2300 1150 1000 32 0 11031328 1800
2400 1200 800 20 0 2896044 1500
2400 1200 900 20 0 5067424 1500
2400 1100 900 32 0 3360993 1800
2400 1150 1000 32 0 4198971 1800
2400 1100 1000 32 0 4475765 2100
2600 1150 1000 32 0 1886667 2100
2700 1200 1000 32 0 1001067 2100
2800 1200 1000 32 0 3061557 2100
2800 1200 1000 80 0 1427300 2100
2900 1200 1000 32 0 1584830 2100
2900 1200 1000 80 0 5045981 2100
3000 1200 1000 32 0 3617160 2100
3000 1200 1000 80 0 2183193 2100
3100 1200 900 80 0 2099976 2100
3100 1200 1000 32 0 237640 2100
3100 1300 1000 32 0 1194174 2100
3200 1200 900 80 0 1039333 2100
3200 1300 1000 32 0 3532 2100
3300 1200 900 80 0 3640052 2100
3400 1300 900 80 0 841128 2100
3500 1300 900 80 0 1683663 2100
3600 1300 900 80 0 1034577 2100
3700 1300 900 80 0 78244 2100
R 578 584 579 1129 3 15 157778527 0 13801921 0 0 0 0 0 0
578 950 800 0 1 22136473 578
578 950 850 0 1 4002722 578
578 1000 850 0 1 163058386 578
578 1000 900 0 1 28720387 578
750 1100 950 0 1 43662663 578
800 1100 950 0 1 5669041 578
1050 1100 850 0 1 13224312 579
1100 1100 800 0 1 4744879 579
1129 1100 700 2 1 74494638 578
1129 1100 700 0 1 30322509 579
1129 1100 700 1 1 51563008 579
1129 1150 800 0 1 12438559 579
1129 1150 850 0 1 49965761 579
1450 1100 900 4 0 99257276 1200
1450 1100 900 7 0 56497092 1200
1600 1100 900 7 0 6204321 1200
2100 1200 1000 7 0 30036246 1500
2200 1150 900 12 0 3208357 1500
2200 1200 1000 7 0 15164406 1500
2200 1200 1000 12 0 28700368 1500
2300 1200 900 12 0 6128482 1500
2300 1200 900 20 0 16361376 1500
2300 1150 1000 32 0 10235143 1800
2400 1200 800 20 0 5242335 1500
2400 1200 900 20 0 3075125 1500
2400 1100 900 32 0 3427497 1800
2400 1150 1000 32 0 4628292 1800
2400 1100 1000 32 0 3556747 2100
2600 1150 1000 32 0 3271430 2100
2700 1200 1000 32 0 946381 2100
2800 1200 1000 32 0 3049393 2100
2800 1200 1000 80 0 1297803 2100
2900 1200 1000 32 0 1051108 2100
2900 1200 1000 80 0 5126755 2100
3000 1200 900 80 0 665677 2100
3000 1200 1000 32 0 3731782 2100
3000 1200 1000 80 0 1575900 2100
3100 1200 900 80 0 2086115 2100
3100 1200 1000 32 0 310619 2100
3100 1300 1000 32 0 1067150 2100
3200 1200 900 80 0 950607 2100
3200 1300 1000 32 0 18386 2100
3300 1200 900 80 0 3751874 2100
3400 1300 900 80 0 843722 2100
3500 1300 900 80 0 1597862 2100
3600 1300 900 80 0 1058615 2100
3700 1300 900 80 0 92000 2100
R 584 590 584 1122 3 15 157754936 0 13940795 0 0 0 0 0 0
584 950 800 0 1 20149465 584
584 1000 900 0 1 187346634 584
750 1100 1000 0 1 12037519 584
800 1100 900 0 1 10024973 584
950 1100 900 0 1 68572424 584
1050 1100 800 0 1 10299844 584
1100 1100 700 0 1 29754932 584
1100 1100 700 1 1 30211513 584
1100 1100 800 0 1 22296792 584
1122 1100 700 1 1 57838296 584
1450 1100 800 4 0 39243744 1200
1450 1100 900 4 0 20753247 1200
1450 1100 1000 4 0 106184306 1200
1450 1100 1000 12 0 76122731 1200
2100 1200 1000 12 0 15787708 1500
2200 1100 800 12 0 16108829 1500
2200 1200 900 12 0 8188758 1500
2200 1200 1000 12 0 23008934 1500
2200 1100 1000 32 0 3433973 1800
2300 1200 900 12 0 635345 1500
2300 1200 1000 32 0 19949041 1800
2400 1200 800 12 0 3237978 1500
2400 1100 900 32 0 3167974 1800
2400 1100 1000 32 0 1305581 1800
2400 1200 1000 32 0 6251034 1800
2400 1100 1000 32 0 6832657 2100
2800 1200 1000 32 0 1248003 2100
2800 1200 1000 80 0 4953739 2100
2900 1200 1000 32 0 5990687 2100
2900 1200 1000 80 0 2300445 2100
3000 1200 900 80 0 2065914 2100
3000 1200 1000 32 0 1704265 2100
3100 1200 900 80 0 1971271 2100
3100 1300 1000 32 0 396861 2100
3200 1200 900 80 0 2077920 2100
3200 1300 1000 32 0 950322 2100
3300 1200 900 80 0 60753 2100
3400 1300 900 80 0 1920575 2100
3500 1300 900 80 0 2615814 2100
3600 1300 900 80 0 1008279 2100
3700 1300 900 80 0 95210 2100
R 590 596 590 1116 3 15 156204577 0 13974505 0 0 0 0 0 0
590 1000 900 0 1 204326037 590
750 1100 1000 0 1 20944652 590
800 1100 900 0 1 5215315 590
950 1100 900 0 1 68948109 590
1050 1100 800 0 1 31283938 590
1100 1100 700 0 1 30385575 590
1100 1100 700 1 1 49100046 590
1116 1100 700 1 1 38561094 590
1450 1100 800 4 0 40664574 1200
1450 1100 900 4 0 20795634 1200
1450 1100 1000 4 0 106758209 1200
1450 1100 1000 12 0 67820252 1200
1600 1100 1000 12 0 7414128 1500
2100 1200 1000 12 0 17566771 1500
2200 1100 800 12 0 16654308 1500
2200 1200 900 12 0 8242042 1500
2200 1200 1000 12 0 21077727 1500
2200 1100 1000 32 0 5346811 1800
2300 1200 1000 32 0 18217739 1800
2400 1200 800 12 0 3477608 1500
2400 1100 900 32 0 3174391 1800
2400 1100 1000 32 0 1340992 1800
2400 1200 1000 32 0 5939833 1800
2400 1100 1000 32 0 6809791 2100
2800 1200 1000 32 0 1271073 2100
2800 1200 1000 80 0 5009193 2100
2900 1200 1000 32 0 6169907 2100
2900 1200 1000 80 0 2308921 2100
3000 1200 900 80 0 2076589 2100
3000 1200 1000 32 0 1665831 2100
3100 1200 900 80 0 1982690 2100
3100 1300 1000 32 0 313373 2100
3200 1200 900 80 0 1939209 2100
3200 1300 1000 32 0 943422 2100
3300 1200 900 80 0 271569 2100
3400 1300 900 80 0 1959835 2100
3500 1300 900 80 0 2560829 2100
3600 1300 900 80 0 986391 2100
3700 1300 900 80 0 96533 2100
R 596 602 596 1110 3 15 153602337 0 14069041 0 0 0 0 0 0
596 950 800 0 1 14871547 596
596 1000 900 0 1 189822653 596
750 1100 1000 0 1 21637896 596
800 1100 900 0 1 4858272 596
950 1100 900 0 1 72669047 596
1050 1100 800 0 1 27441794 596
1100 1100 700 0 1 30926712 596
1100 1100 700 1 1 29998301 596
1110 1100 700 1 1 57809611 596
1450 1100 800 4 0 39617600 1200
1450 1100 900 4 0 20942584 1200
1450 1100 1000 4 0 106272260 1200
1450 1100 1000 12 0 68943500 1200
1500 1100 1000 12 0 4296071 1500
1600 1100 1000 12 0 8503863 1500
2100 1200 1000 12 0 11915688 1500
2200 1100 800 12 0 16001353 1500
2200 1200 900 12 0 8272477 1500
2200 1200 1000 12 0 22428865 1500
2200 1100 1000 32 0 3480697 1800
2300 1200 900 12 0 948111 1500
2300 1200 1000 32 0 20428018 1800
2400 1200 800 12 0 2912271 1500
2400 1100 900 32 0 3222153 1800
2400 1100 1000 32 0 1321172 1800
2400 1200 1000 32 0 6201277 1800
2400 1100 1000 32 0 6890955 2100
2800 1200 1000 32 0 1215887 2100
2800 1200 1000 80 0 4925380 2100
2900 1200 1000 32 0 5993933 2100
2900 1200 1000 80 0 2316192 2100
3000 1200 900 80 0 2076547 2100
3000 1200 1000 32 0 1714990 2100
3100 1200 900 80 0 1990182 2100
3100 1300 1000 32 0 388578 2100
3200 1200 900 80 0 1929048 2100
3200 1300 1000 32 0 1041137 2100
3300 1200 900 80 0 299384 2100
3400 1300 900 80 0 2117255 2100
3500 1300 900 80 0 2385734 2100
3600 1300 900 80 0 1006252 2100
3700 1300 900 80 0 93396 2100
R 602 608 602 1104 3 15 148449358 0 13403155 0 0 0 0 0 0
602 950 800 0 1 104268122 602
602 1000 900 0 1 112715132 602
800 1100 900 0 1 104164887 602
1050 1100 700 0 1 21418659 602
1050 1100 800 0 1 20982271 602
1100 1100 700 0 1 10499101 602
1100 1100 700 1 1 13455557 602
1104 1100 700 1 1 74217969 602
1450 1100 900 4 0 18889341 1200
1450 1100 1000 4 0 106649631 1200
1500 1100 800 4 0 53186154 1200
1500 1100 900 4 0 5332902 1200
1500 1100 1000 12 0 38876693 1500
2100 1200 1000 12 0 22758456 1500
2200 1100 800 12 0 5477634 1500
2200 1200 900 12 0 7156938 1500
2200 1200 1000 12 0 34085394 1500
2300 1200 900 12 0 9561502 1500
2300 1100 1000 32 0 2972467 1800
2300 1200 1000 32 0 21023112 1800
2400 1200 800 12 0 4003717 1500
2400 1100 900 32 0 3218509 1800
2400 1100 1000 32 0 753659 1800
2400 1200 1000 32 0 4945232 1800
2400 1100 1000 32 0 6864720 2100
2800 1200 1000 32 0 750798 2100
2800 1200 1000 80 0 5684156 2100
2900 1200 900 80 0 474485 2100
2900 1200 1000 32 0 7635519 2100
2900 1200 1000 80 0 1898114 2100
3000 1200 900 80 0 2713739 2100
3000 1200 1000 32 0 1435171 2100
3100 1200 900 80 0 679762 2100
3200 1200 900 80 0 1605090 2100
3200 1300 1000 32 0 129112 2100
3300 1200 900 80 0 1660402 2100
3300 1300 1000 32 0 218093 2100
3400 1300 900 80 0 839800 2100
3500 1300 900 80 0 3570839 2100
3600 1300 900 80 0 1094412 2100
3700 1300 900 80 0 80255 2100
R 608 610 608 1102 3 15 146113555 0 13474999 0 0 0 0 0 0
608 950 800 0 1 98018814 608
608 1000 900 0 1 107998284 608
608 1050 900 0 1 9492056 608
800 1100 900 0 1 106236838 608
1050 1100 700 0 1 22426037 608
1050 1100 800 0 1 22196926 608
1102 1100 700 0 1 9061704 608
1102 1100 700 1 1 88398606 608
1450 1100 900 4 0 17670974 1200
1450 1100 1000 4 0 105825121 1200
1500 1100 800 4 0 53069906 1200
1500 1100 900 4 0 7405846 1200
1500 1100 1000 12 0 37457005 1500
2100 1200 1000 12 0 22405191 1500
2200 1100 800 12 0 3452753 1500
2200 1200 900 12 0 7186500 1500
2200 1200 1000 12 0 35974677 1500
2300 1200 900 12 0 12185706 1500
2300 1100 1000 32 0 754525 1800
2300 1200 1000 32 0 21789490 1800
2400 1200 800 12 0 2798819 1500
2400 1100 900 32 0 3503424 1800
2400 1100 1000 32 0 972829 1800
2400 1200 1000 32 0 6541558 1800
2400 1100 1000 32 0 6870087 2100
2800 1200 1000 32 0 523612 2100
2800 1200 1000 80 0 5733214 2100
2900 1200 900 80 0 597896 2100
2900 1200 1000 32 0 7793581 2100
2900 1200 1000 80 0 1807500 2100
3000 1200 900 80 0 2769696 2100
3000 1200 1000 32 0 1414693 2100
3100 1200 900 80 0 631225 2100
3200 1200 900 80 0 1421826 2100
3200 1300 1000 32 0 224677 2100
3300 1200 900 80 0 1756004 2100
3300 1300 1000 32 0 156251 2100
3400 1300 900 80 0 909447 2100
3500 1300 900 80 0 3631497 2100
3600 1300 900 80 0 1146675 2100
R 610 620 610 1091 3 15 142365166 0 13554730 0 0 0 0 0 0
610 950 800 0 1 194692404 610
610 1000 900 0 1 29112444 610
610 1050 900 0 1 3576699 610
750 1100 900 0 1 11374609 610
750 1100 1000 0 1 88402466 610
1050 1100 800 0 1 17975420 610
1091 1100 700 0 1 31296098 610
1091 1100 700 1 1 87358594 610
1450 1100 800 4 0 15402227 1200
1450 1100 900 4 0 19747444 1200
1450 1100 1000 4 0 108531341 1200
1500 1100 800 4 0 36801075 1200
1500 1100 1000 12 0 52289231 1500
1550 1100 800 4 0 830187 1200
1550 1100 1000 12 0 2314073 1500
2100 1200 1000 12 0 20740883 1500
2200 1100 800 12 0 8293823 1500
2200 1200 900 12 0 8120122 1500
2200 1200 1000 12 0 25516453 1500
2300 1200 900 12 0 7288735 1500
2300 1100 1000 32 0 2786534 1800
2300 1200 1000 32 0 21225233 1800
2400 1200 800 12 0 3924691 1500
2400 1100 900 32 0 2972145 1800
2400 1100 1000 32 0 1043366 1800
2400 1200 1000 32 0 4955694 1800
2400 1100 1000 32 0 6656524 2100
2800 1200 1000 32 0 1546480 2100
2800 1200 1000 80 0 4415379 2100
2900 1200 1000 32 0 7004501 2100
2900 1200 1000 80 0 3323582 2100
3000 1200 900 80 0 2441441 2100
3000 1200 1000 32 0 1525430 2100
3100 1200 900 80 0 1276024 2100
3200 1200 900 80 0 1486606 2100
3200 1300 1000 32 0 465254 2100
3300 1200 900 80 0 2308156 2100
3400 1300 900 80 0 781728 2100
3500 1300 900 80 0 2959386 2100
3600 1300 900 80 0 1019531 2100
3700 1300 900 80 0 98114 2100
R 620 630 620 1081 3 15 141453580 0 13802534 0 0 0 0 0 0
620 950 800 0 1 66044835 620
620 1000 800 0 1 18418137 620
620 1000 900 0 1 16378691 620
620 1050 900 0 1 106797026 620
750 1100 900 0 1 17974507 620
750 1100 1000 0 1 102681357 620
1050 1100 800 0 1 11418781 620
1081 1100 700 0 1 31988721 620
1081 1100 700 1 1 87822624 620
1450 1100 800 4 0 26510528 1200
1450 1100 900 4 0 39447916 1200
1450 1100 1000 4 0 106624762 1200
1500 1100 1000 12 0 67383870 1500
1550 1100 1000 12 0 10637394 1500
2100 1200 1000 12 0 18207782 1500
2200 1100 800 12 0 15325717 1500
2200 1200 900 12 0 8248084 1500
2200 1200 1000 12 0 16737489 1500
2200 1100 1000 32 0 3355061 1800
2300 1200 900 12 0 2476249 1500
2300 1200 1000 32 0 19756891 1800
2400 1200 800 12 0 2285112 1500
2400 1100 900 32 0 3617659 1800
2400 1100 1000 32 0 1165438 1800
2400 1200 1000 32 0 6200290 1800
2400 1100 1000 32 0 6560827 2100
2800 1200 1000 32 0 1572295 2100
2800 1200 1000 80 0 4514179 2100
2900 1200 1000 32 0 6732108 2100
2900 1200 1000 80 0 2911649 2100
3000 1200 900 80 0 2107115 2100
3000 1200 1000 32 0 1073507 2100
3100 1200 900 80 0 2066960 2100
3200 1200 900 80 0 928478 2100
3200 1300 1000 32 0 1274951 2100
3300 1200 900 80 0 2855590 2100
3400 1300 900 80 0 1089188 2100
3500 1300 900 80 0 2338957 2100
3600 1300 900 80 0 931123 2100
3700 1300 900 80 0 82057 2100
R 630 640 630 1071 3 15 137761395 0 13948576 0 0 0 0 0 0
630 950 800 0 1 61436334 630
630 1000 800 0 1 19160249 630
630 1000 900 0 1 19468807 630
630 1050 900 0 1 103459215 630
750 1100 900 0 1 21788275 630
750 1100 1000 0 1 102641606 630
1050 1100 700 0 1 32556006 630
1050 1100 800 0 1 10460386 630
1071 1100 700 1 1 88041690 630
1450 1100 800 4 0 47418290 1200
1450 1100 900 4 0 21966780 1200
1450 1100 1000 4 0 106271687 1200
1500 1100 1000 12 0 45934134 1500
1550 1100 1000 12 0 34213212 1500
2100 1200 1000 12 0 12230763 1500
2200 1100 800 12 0 15892721 1500
2200 1200 900 12 0 8814912 1500
2200 1200 1000 12 0 17521895 1500
2200 1100 1000 32 0 975090 1800
2300 1200 900 12 0 1297690 1500
2300 1200 1000 32 0 22389515 1800
2400 1200 800 12 0 2193835 1500
2400 1100 900 32 0 2978471 1800
2400 1100 1000 32 0 1490531 1800
2400 1200 1000 32 0 6630287 1800
2400 1100 1000 32 0 7161850 2100
2800 1200 1000 32 0 1254658 2100
2800 1200 1000 80 0 5044724 2100
2900 1200 1000 32 0 6414423 2100
2900 1200 1000 80 0 2312405 2100
3000 1200 900 80 0 2135151 2100
3000 1200 1000 32 0 1550922 2100
3100 1200 900 80 0 1883611 2100
3200 1200 900 80 0 703737 2100
3200 1300 1000 32 0 1261049 2100
3300 1200 900 80 0 2487157 2100
3300 1300 900 80 0 295856 2100
3400 1300 900 80 0 1664086 2100
3500 1300 900 80 0 2092810 2100
3600 1300 900 80 0 940585 2100
3700 1300 900 80 0 91719 2100
R 640 650 640 1061 3 15 133540666 0 13936312 0 0 0 0 0 0
640 950 700 0 1 9722717 640
640 950 800 0 1 45757646 640
640 1000 800 0 1 25887695 640
640 1050 900 0 1 117710117 640
750 1100 900 0 1 26732113 640
750 1100 1000 0 1 112375583 640
1050 1100 700 0 1 20079280 640
1050 1100 800 0 1 1034240 640
1061 1100 700 0 1 11484606 640
1061 1100 700 1 1 83292592 640
1450 1100 700 4 0 89639380 640
1450 1100 800 4 0 41100086 1200
1450 1100 900 4 0 19729032 1200
1450 1100 1000 4 0 22122697 1200
1500 1100 800 4 0 5550240 1200
1500 1100 1000 12 0 45645390 1500
1550 1100 1000 12 0 39845019 1500
2100 1200 1000 12 0 8014512 1500
2200 1100 800 12 0 16470409 1500
2200 1200 900 12 0 9580500 1500
2200 1200 1000 12 0 17757980 1500
2300 1200 900 12 0 698523 1500
2300 1200 1000 32 0 22925605 1800
2400 1200 800 12 0 2284685 1500
2400 1100 900 32 0 3153837 1800
2400 1100 1000 32 0 1618517 1800
2400 1200 1000 32 0 6788989 1800
2400 1100 1000 32 0 6235784 2100
2800 1200 1000 32 0 3429005 2100
2800 1200 1000 80 0 3581553 2100
2900 1200 1000 32 0 4915229 2100
2900 1200 1000 80 0 3503787 2100
3000 1200 900 80 0 2115410 2100
3000 1200 1000 32 0 1600706 2100
3100 1200 900 80 0 2058992 2100
3200 1200 900 80 0 846966 2100
3200 1300 1000 32 0 1270132 2100
3300 1200 900 80 0 2883504 2100
3300 1300 900 80 0 53248 2100
3400 1300 900 80 0 1430193 2100
3500 1300 900 80 0 1935280 2100
3600 1300 900 80 0 956951 2100
3700 1300 900 80 0 96657 2100
"""
if __name__=="__main__":
    import sys
    if len(sys.argv)==1:
        main()
    elif len(sys.argv)==3 and sys.argv[1]=='--check-release':
        main(sys.argv[2])
    else:
        raise SystemExit('Usage: verify.py [--check-release main.tex]')
