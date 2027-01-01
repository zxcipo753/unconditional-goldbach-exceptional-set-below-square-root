#!/usr/bin/env python3
"""Offline verifier for the finite inequalities in the accompanying manuscript. Python 3.9+, standard library.
No computed zero data, floating-point comparisons, network or external files.
Values in the certificate are integers. See parse() for the field order.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute")

S = pow(10, 42)
C = pow(10, 9)
A = Q(400,159)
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
        s=sum(Q(pow((-1), i),(2*i+1)*pow(d, (2*i+1))) for i in range(60))
        return s,s+Q(1,121*pow(d, 121))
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
    h+=up(2*S*pow(v, 6),720*pow((100*x), 6))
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
            c=0 if i<cut else max(up(3*i,P)+1,3+up(P,i-cut))
            k=6+up(c*c,4)
            h=min(last-i,isqrt((8*P*P)//(9000*k)))
            assert h>0 and k*h*h*9000<=8*P*P
            if i>cut:
                assert c*P>=3*(i+h) and (c-3)*(i-cut)>=P
            nodal[i]=nodal.get(i,0)+h
            i+=h
            nodal[i]=nodal.get(i,0)+h
    return [(i,i*i,w,max(i-cut,0),i+cut) for i,w in nodal.items()]
mesh=grid()

@cache
def integral(h,x,y,m,s):
    assert 0<y<=x<=1150 and 0<=s<=h<=3000 and m>=0
    if not m and x==y:
        return J(x,s-2*h)[1]
    # integrate F / (R+m omega). F rounded up, R rounded down.
    den=pow((1000*P), 2)
    a,b,c,d=x*x*D,h*1000*P*D,(x*x-y*y)*D,(h-s)*1000*P*D
    tot=0
    for i,j,w,p,q in mesh:
        f=eu(-((a*j-b*i)//den))
        g=el((c*j-d*i)//den)+m*p*S//q
        assert g>0
        tot+=up(w*f*S,g)
    v=up(tot*9000,2*P*8999)+up(192*S,P)
    a,b=2*x*x-y*y,1000*(2*h-s)
    assert 20*a>b
    return v+up(pow(10, 6)*expq(-100*a+10*b,pow(10, 6))[1],20*a-b)

@cache
def target(t):
    return expq(-A.numerator*t,1000*A.denominator)[1]

XW=(Q(1,3),Q(1,16),Q(1,6),Q(1,9))
XZ=(Q(1,3),Q(3,100),Q(17,200),Q(11,200))
XV=(0,Q(1,36),Q(1,12),Q(1,18))

def params(spec):
    b,x,y,z=spec
    return (Q(1,3)+x+y,z,2*(b+Q(1,3)+3*x+y+z),(Q(1,2)+(Q(1,3)+x)/y)/(x*z))

@cache
def det(spec,t):
    r,z,k,c=params(spec)
    u=Q(t,1000)
    def B(v):
        s=ex(-v*u)[0]
        return ceilq((S-ex(-2*v*u)[0])/(6*u)+pow((S-s), 2)/(S*u*u))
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
    return pow(pos(6*J(x,t-h)[0]-S), 2)*S//pow((6*J(x,-h)[1]), 2)

def shift_tail(t):
    # A mixture of V and the universal shifted Gaussian
    return (405*local_det(t)+55*loc(1800,3000,t))//900

class Test:
    def __init__(self,head,row):
        kind,a,b,t0,t1,*_=head
        h,x,y,m,mark,w=row
        self.h,self.x,self.w,self.mark=h,x,w,mark
        self.I=integral(h,x,y,m,a)
        self.D=J(y,-a)[1]+m*J(x,-h)[1]
        assert self.D>=J(x,0)[1] and 3*self.D>=S and w>0
        self.d=6*self.D-S
        self.B=self.I*self.d
        self.C2=6*self.I*S
        self.memo={}
        self.offset=0
        if mark:
            assert mark=={'A':2,'R':1,'T':3}[kind]
            assert h<=(a if kind=='T' else t1)
            mult=1+pow((1+Q(S,self.d)), 2) if mark==3 else Q(mark)
            r=self.resp(b)
            assert r>0 and r*r>self.C2
            den=6*self.B+mult*self.C2
            frac=1-mult*r*r/den
            assert 0<frac<1
            self.offset=ceilq(mult*r*self.C2/den)
            self.C2=ceilq(self.C2*frac*(6*self.B)/den)
            self.B=ceilq(self.B*frac)
        self.cut=self.C2*pow((self.d+S), 2)
        self.den=6*self.B*self.d*self.d
    def resp(self,t):
        v=self.memo.get(t)
        if v is None:
            v=6*J(self.x,t-self.h)[0]-S
            self.memo[t]=v
        return v
    def first(self,t):
        return pos(pow(pos(self.resp(t)-self.offset), 2)-self.C2)*S//(6*self.B)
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
            return pos(pow(pos(z-off), 2)*S//den-sub)
        initial,low,g,high=(1070,490,69,441) if kind=='A' else (1420,700,30,270)
        unused=S-loc(initial,l,r)
        assert unused>0
        def ell(t):
            return (low*S*loc(initial,l,t)//unused+g*shift_tail(t)+high*fresh(t))//1000
    elif kind in ('R','T'):
        x,g=(1310,200) if kind=='T' else ((1200,300 if a<90 else 90) if a<190 else (1400,35))
        unused=S-n*loc(x,l,r)
        assert unused>0
        def ell(t):
            return ((1000-g)*S*loc(x,l,t)//unused+g*shift_tail(t))//1000
    else:
        x=1400 if n==2 else 2450 if not n else 1500 if l<680 else 1340+(3*(l-680)+5)//10
        g=90 if not n else 18 if l<680 else 19 if l>=1650 else 29 if l>=1000 else 26 if l>=700 else 25
        f=0 if not n or l<680 or n==2 or l>=1650 else 20 if l>=1200 else 45 if l>=750 else 67
        def ell(t):
            return ((1000-f-g)*loc(x,l,t)+g*shift_tail(t)+f*loc(850,l,t))//1000
    return ell,g

nchecks=nbins=0
def check_case(head,rows):
    global nchecks,nbins
    kind,a,b,t0,t1,step,gap,allow,w,z=head
    assert min(allow,w,z)>=0 and step>0 and gap>0 and w+z>0
    assert t0<=t1<=4000 and a<=t0 and a<=b
    cost=allow+w+z+sum(row[-1] for row in rows)
    assert cost<999000000 and (kind!='H' or not allow)
    tests=[Test(head,t) for t in rows]
    def band(mode,l,r,n,start):
        global nchecks,nbins
        nbins+=1
        ell,v=local_weight(mode,a,l,r,n)
        u=S if mode else S-n*ell(r)
        assert 0<u<=S
        assert 0<l<=r and 0<start<=12000 and n in (0,1,2)
        p=n*target(l)
        leader=mode in ('A','T','R')
        H=0 if not leader else allow*S//(2 if mode=='A' else 1)
        H+=n*(w*det(XW,r)+z*det(XZ,r))
        incl=[]
        for test in tests:
            if n and not (test.mark and leader) and test.h<=(start if n==1 else l):
                H+=test.w*test.first(r)
                if n==2:
                    H+=test.w*test.extra(r,test.resp(r))
            if test.h<=l:
                incl.append((test,test.resp(r) if n else None))
        H//=C
        assert S*H>=p*p,(head,l,'base')
        # Omit charges beyond a per-row cutoff. This is conservative
        # even if a lower enclosure rounded to zero prematurely.
        terms=[]
        for test,r0 in incl:
            if r0 is None:
                terms.append((4200,test,None))
                continue
            top=4200
            while top>=start+250 and test.extra(top-250,r0)==0:
                top-=250
            terms.append((top,test,r0))
        terms.sort(key=lambda part:-part[0])
        def G(t):
            dw,dz=global_det(t)
            x=w*dw+z*dz
            for top,j,r0 in terms:
                if t>top:
                    break
                x+=j.w*(j.first(t) if r0 is None else j.extra(t,r0))
            return x//C
        def good(t1,t2,tail=False):
            global nchecks
            nchecks+=1
            e=ell(t2) if not tail else v*45*local_det(t2)//100000
            assert e>0
            f=target(t1)
            left=pow((p*e+u*f), 2)
            if left<=S*H*e*e:
                return True
            if tail and n:
                return False
            return left<=S*e*(H*e+u*G(t2))
        # Try long intervals first. Every failed cell is subdivided.
        def cover(i,j):
            if good(i,j):
                return
            if j-i==1:
                raise AssertionError(('interval',head,mode,l,r,start,i,j))
            mid=(i+j)//2
            cover(i,mid)
            cover(mid,j)
        cover(start,12000)
        assert good(12000,12000,True),(head,l,'tail')
    if kind!='H':
        band(kind,a,b,2 if kind=='T' else 1,t1)
    for l in range(t0,3000,step):
        r=min(l+step,3000)
        if r>850:
            band('',l,r,1,l)
            continue
        # R-type packet. Use (7.0) at the packet minimum.
        def excluded(t):
            return 3*J(1450,-r)[1]+S<3*(J(1450,0)[0]+J(1450,t-r)[0])
        lo,hi=l,2000
        while hi-lo>1:
            mid=(lo+hi)//2
            if excluded(mid):lo=mid
            else:hi=mid
        assert lo==l or excluded(lo)
        band('',l,r,1,lo)
        # T-type packet. Apply the local polynomial at its own minimum.
        assert poly('T',True,850,0,0,1370,60,1500)
        band('',l,r,2,1370)
        # A-type packet. B means nonleading, one local real-part charge.
        if kind=='R' and r<682:
            assert poly('A',False,a,682-a,b-a,0,55,900,reverse=True)
        else:
            band('B',l,r,1,l)
    band('',3000,3000,0,max(3000,t0))
    return cost

def parse():
    data=[]
    for line in CERT.strip().splitlines():
        fields=line.split()
        if not fields: continue
        if fields[0] in ('H','T','A','R'):
            assert len(fields)==10
            data.append(((fields[0],*map(int,fields[1:])),[]))
        else:
            assert len(fields)==6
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

def poly(kind,local,shift,first,second,level,c,x,reverse=False):
    # 1+p Re z+q Re z^2. For forward tests, level is an absolute floor.
    # For reverse tests first and second are the two offset bounds.
    p=Q(400*c,10000+2*c*c)
    q=Q(2*c*c,10000+2*c*c)
    assert kind in ('T','A') and not (local and reverse)
    if kind=='T':
        k=1+p+q+(0 if local else p)
    else:
        k=1+p+2*q+(p/2 if local else p)
    j=J(x,first)[0]
    w=J(x,second if reverse else level-shift)[0]
    d=J(x,-shift)[1]
    return (p*j+w>d+k*S/6 and q*d<p*j and (reverse or p*d<2*j))

def coverage(data):
    first_floor(286,635,[214,503,634,503,214],False)
    first_floor(448,910,[149,391,570,570,391,149],True)
    assert [h[:5] for h,_ in data if h[0]=='H']==[('H',610,610,610,610)]
    def tilted(x,b,h,m):
        d=J(x,-h)[1]-J(x,b-h)[0]
        return 6*m*d+(4-m)*S<6*J(x,0)[0]
    def paired(x,b,h,units):
        # units in twelfths
        d=J(x,-b)[1]
        j=J(x,0)[0]
        k=J(x,h-b)[0]
        return 12*d+units*S<12*(j+k)
    for k,start in [('A',286),('T',448),('R',15)]:
        for (mode,a,b,t,h,*rest),_ in (p for p in data if p[0][0]==k):
            assert a==start and b>a and h>=t>=a
            if k=='R':
                assert t==a or any(tilted(x,b,t,1) for x in range(900,1600,50))
                assert paired(1200,b,h,4) or any(tilted(x,b,h,2) for x in range(1200,2501,50))
            else:
                for local,level in [(False,t),(True,h)]:
                    assert any(poly(k,local,b,0,0,level,c,x)
                               for c in range(32,72,3) for x in range(650,1460,30)),(k,a,b,level)
            start=b
        assert start==610

def tiny():
    assert expq(921,100)[1]<10000*S
    for r,g,m in [(Q(11,10),Q(85,100),1),(Q(8,10),Q(11,10),2)]:
        L=Q(921,100)
        assert r*g<1
        assert m*ex(-(1-r*g)*L)[1]/pow((g*L), 2)+Q((4-m)*S,6)<r*S/2
    v,z=params(XV)[2],params(XZ)[2]
    assert Q(11,10)*(A-v)>1 and Q(85,100)*(2*A-v-z)>1
    y=Q(target(10120),det(XV,10120))
    d=Q(pow(target(7820), 2),det(XV,7820)*det(XZ,7820))
    assert 2*A*A/10000+(2*y+d)*Q(expq(921,100)[1],S)<2*A-1
    a=1
    for b,t,h in [(2,7050,10420),(4,6630,9760),(8,6190,9060),(15,5760,8390),
                  (30,5270,7610),(60,4730,6760),(90,4400,6230),(120,4160,5840),
                  (150,3960,5530)]:
        assert h>=t>=3000
        repulsion(1510,t,b,0)
        repulsion(2300,h,b,1)
        def ratio(i,j,pair):
            v=det(XV,j)
            l=0 if i==j else loc(1800,3000,j)
            if pair:
                if t>=5500 and i!=j: l=loc(2500,5500,j)
                return Q(10*pow(target(i), 2),det(XZ,j)*(3*v+7*l))
            return Q(900*target(i),288*v+68*l)
        def bound(h,pair):
            peak=max([ratio(i,i+10,pair) for i in range(h,12000,10)]
                     +[ratio(12000,12000,pair)])
            detonly=Q(target(h),det(XV,h))
            if pair:
                detonly*=Q(target(h),det(XZ,h))
            return min(peak,detonly)
        p=Q(ex(-A*Q(a,10000))[1],S)
        assert pow((p+bound(h,False)), 2)+bound(t,True)<1-Q(a,20000)
        a=b
    assert a==150

def shifted():
    # Re J_{1.8}(-s+iv), s,v on a grid of tenths.
    # Error bounds are in scaled units. For z=(-s+iv)/1.8 we have |z|^2<28.
    # Both parity recursions start with coefficient magnitude <= 3.
    bound=3*S
    for j in range(1,81):
        bound=up(bound*7,j)
    # omitted terms start at 160,161 and successive ratios in each strand <.1
    assert 4*bound*pow(10, 25)<S and Q(pow(30, 2)+pow(90, 2),pow(18, 2))<28
    def value(i,j):
        # z=(-i + imaginary_unit*j)/18, multiply by 1/1.8 at the end
        e=(pi0//2,0)
        o=(i*S//36,-j*S//36)
        out=e[0]+o[0]
        u,v=i*i-j*j,-2*i*j
        def step(w,k):
            a,b=w
            return ((u*a-v*b)//(648*k),(v*a+u*b)//(648*k))
        for k in range(2,160,2):
            e=step(e,k)
            o=step(o,k+1)
            out+=e[0]+o[0]
        # Per complex step rounding <2. Propagation on each strand <= exp(7).
        return 5*out//9-pow(10, 19)
    assert 4*bound+2*160*160*1100+1<pow(10, 19) and expq(7,1)[1]<1100*S
    D=J(1800,-3000)[0]
    assert 0<D<=J(1800,-3000)[1]<2*S
    # full line second absolute moment < 2 by completing a square
    assert Q(pi1, S)*Q(expq(25,36)[1],S)*Q(5,9)*(pow(Q(25,54), 2)+Q(25,162))<2
    table=[[value(i,j) for j in range(91)] for i in range(31)]
    for i in range(30):
        L=loc(1400,0,3000-100*i)
        # Bound the sum on the omitted early rows separately.
        Jtop=J(1800,-100*(i+1))[1]
        assert pow((6*Jtop-S), 2)*S <= 2*L*pow((6*D), 2),i
        for j in range(90):
            loss=pos(S//200-min(table[m][n] for m in (i,i+1) for n in (j,j+1)))
            assert pow(loss, 2)*(5200+pow((j+1), 2))*5*S*S <= 4800*pow((3*L*D), 2)//4,(i,j)
        # For v>=9 rotate the positive-s integral; the bound times the
        # square root kernel decreases. sqrt(pi)/x * (exp(25/36)+1/2)< 2.5.
        assert pi1*(2*expq(25,36)[1]+S)*5<45*S*S
        loss=up(5*expq(-25,4)[1],2)+up(2*(i+1)*S,810)
        assert pow(loss, 2)*133*5*S*S <= 48*pow((3*L*D), 2)//4,i
    print('Uniform Gaussian shift checked on 2700 cells and the infinite tail.',flush=True)

def scales():
    s=Q(53,100)
    assert A*s*3==4 and 1-s==Q(47,100)<Q(12,25)
    assert [params(k)[2] for k in (XW,XZ,XV)]==[Q(163,72),Q(269,150),Q(10,9)]
    for k in (XW,XZ,XV):
        r,z,a,_=params(k)
        assert r+z<=a and a<A
    assert Q(25,4)+2<9
    assert 2*pow(Q(115,100), 2)<Q(3) and 4*pow(Q(115,100), 2)<Q(6)
    assert 2*J(900,0)[0]>J(900,-610)[1]
    assert expq(204,100)[1]<8*S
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
    assert Q('.75')*s>Q('.2') and s<1-e<cap
    assert Q(12,25)-(1-s)==Q(1,100)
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
        base=pow(p, m)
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
        base=pow(p, m)
        order=base*pow(p, odd)
        q=base*order
        half=pow(2,-1,order)
        for x in range(base):
            values={}
            for a in tuples:
                if any((x+b)%p==0 for b in a):
                    continue
                inv0=pow(prod(x+b for b in a),-1,q)
                first=sum(pow(x+b,-1,order) for b in a)
                deriv=-sum(pow(pow(x+b,-1,p), 2) for b in a)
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
                    mode,expected='constant',pow(order, 2)
                coeff[0]-=expected
                # Divisibility by 1 + Z^(order/p) + ... + Z^((p-1)order/p).
                assert all(v==coeff[i%(order//p)] for i,v in enumerate(coeff))
                results[mode]+=1
    assert len(results)==4 and sum(results.values())==3860
    print(sum(results.values()),'finite prime-power lift checks passed.',flush=True)

def obstruction(data):
    # At this point of the certificate the new target is valid.
    # At the 0.45 target the very same inequality fails.
    head, rows=next(r for r in data if r[0][:2]==('R',15))
    assert not rows and head[8]==0 and head[3]>3000
    t=head[3]
    u=Q(t,1000)
    def upper_det(spec):
        r,z,k,c=params(spec)
        def lower_B(v):
            return ((1-Q(ex(-2*v*u)[1],S))/(6*u)
                    +pow((1-Q(ex(-v*u)[1],S)), 2)/pow(u, 2))
        root=Q(isqrt(floorq(S*S*lower_B(r)*lower_B(z))),S)
        return Q(ex(-k*u)[1],S)/(c*root)
    def upper_local(x,h):
        return pow(Q(pos(6*J(x,t-h)[1]-S),6*J(x,-h)[0]), 2)
    l=Q('.91')*upper_local(2450,3000)+Q('.09')*(
          Q('.45')*upper_det(XV)+Q('.55')*upper_local(1800,3000)/9)
    g=Q(head[-1],C)*upper_det(XZ)
    low_l=Q(910*loc(2450,3000,t)+90*shift_tail(t),1000*S)
    low_g=Q(head[-1]*det(XZ,t),C*S)
    assert l*g>=low_l*low_g>0
    for a in (A,Q(80,33)):
        lo=Q(ex(-2*a*u)[0],S)/(l*g)
        hi=Q(ex(-2*a*u)[1],S)/(low_l*low_g)
        if a==A:
            assert Q('.983781')<lo<=hi<Q('.983782')
        else:
            assert Q('1.941286')<lo<=hi<Q('1.941287')
        print("Ratio at A =",a,"lies between",floorq(lo*1000000),"and",ceilq(hi*1000000),"millionths.")
    assert Q(80,33)*3*Q('.55')==4
    assert 2-Q('2.58')*Q('.771')==Q('.01082')
    assert Q('2.58')*(Q('.770')+Q('.001'))<2
    assert 2*(1-Q(2)/Q('2.58'))==Q(58,129)<Q('.45')
    assert 4*Q(1,2)==2 and 4*Q('.552')>2
    assert Q('.86')+Q('.31')==Q('1.17')
    assert 2*(1-Q(2)/Q('2.575'))==Q(46,103)<Q('.45')
    # At an odd prime cube the odd faithful character gives sign -1
    # on multiples, represented by the exponent phi(q)/2 in the cyclic group.
    for p in (3,5,7,11,13):
        q=pow(p, 3)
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

def main():
    scales()
    shifted()
    precision_examples()
    lift_examples()
    data=parse()
    coverage(data)
    obstruction(data)
    tiny()
    print('First-zero comparisons and small real parameters passed.',flush=True)
    costs=[]
    for head,rows in data:
        costs.append(check_case(head,rows))
    assert len(costs)==76 and sum(len(r) for _,r in data)==2898
    assert max(costs)==998950032 and nbins==18869 and nchecks==3167840
    print(len(costs),'records,',sum(len(r) for _,r in data),'Gaussian rows,',
          nbins,'packet ranges,',nchecks,'interval tests including subdivisions')
    print('Largest cost',max(costs),'/',C,'< 999/1000')
    print('PASS for the finite inequalities. Analytic inputs and deductions require proof.')

# kind, a, b, global floor, local floor, minimum-bin step, discovery step,
# allowance, W and Z coefficients. The last three are in billionths.
# Rows: h, x, y in thousandths, sieve multiplier, conditioning code, cost in billionths.
CERT="""
A 286 296 1353 1804 10 9 640689016 28913431 20870047
1478 850 400 32 0 15157930
1534 850 400 32 0 8734729
1534 900 400 32 0 7399714
1702 900 400 32 0 5030266
1758 900 400 32 0 9423088
1758 900 400 64 0 12378726
1870 900 400 64 0 6933267
1926 950 400 32 0 3340184
1982 900 400 64 0 98275
1982 950 400 32 0 1053024
1982 950 400 64 0 3890042
2038 900 400 64 0 2263480
2038 950 400 64 0 3899800
2094 900 400 64 0 4459874
2094 900 400 128 0 1873368
2150 900 400 64 0 2407810
2150 900 400 128 0 3604329
2206 900 400 64 0 2778773
2262 900 400 64 0 477012
2262 900 400 128 0 2479183
2262 950 400 128 0 2449388
2318 900 400 128 0 3819929
2374 900 400 128 0 745514
2400 950 400 128 0 8278538
286 750 750 0 2 22676483
1086 750 400 16 2 20642739
1086 800 450 8 2 32099283
1086 800 450 16 2 23289021
1353 950 600 4 2 48260665
1353 1050 600 1 2 41322137
2560 950 350 192 0 2008397
2640 1000 350 192 0 2246660
2720 1000 350 192 0 1722629
2800 1000 350 192 0 587013
2880 1000 350 192 0 52240
A 296 306 1319 1758 10 9 619468306 29575453 20692704
1466 850 400 32 0 13725544
1522 850 400 32 0 17941031
1690 900 400 32 0 3668593
1746 900 400 32 0 12317283
1746 900 400 64 0 10699308
1858 900 400 64 0 6892621
1914 950 400 32 0 3754877
1970 950 400 32 0 1420269
1970 950 400 64 0 2858740
2026 900 400 64 0 1791390
2026 950 400 64 0 4547045
2082 900 400 64 0 2540735
2082 900 400 128 0 554265
2082 950 400 64 0 2276080
2138 900 400 64 0 2103332
2138 900 400 128 0 4119409
2194 900 400 64 0 2323488
2194 900 400 128 0 2107416
2250 900 400 64 0 2349647
2250 900 400 128 0 2563308
2306 900 400 128 0 4535478
2362 900 400 128 0 1571305
2400 950 400 128 0 7050091
296 750 750 0 2 26474800
1074 750 400 16 2 24345788
1074 800 450 8 2 34918107
1074 800 450 16 2 21093847
1319 950 600 4 2 47452986
1319 1050 600 1 2 44482328
2560 950 350 192 0 2279493
2640 1000 350 192 0 2319311
2720 1000 350 192 0 1538501
2800 1000 350 192 0 414713
2880 1000 350 192 0 26751
A 306 316 1287 1716 10 9 601259142 29654736 20319109
1453 850 400 32 0 13824672
1509 850 400 32 0 19620987
1677 900 400 32 0 9627443
1789 900 400 32 0 4540845
1789 900 400 64 0 6152489
1845 900 400 32 0 143853
1845 900 400 64 0 11961872
1901 950 400 32 0 3295426
1957 950 400 32 0 4518680
2013 900 400 64 0 855763
2013 950 400 64 0 5305166
2069 900 400 64 0 2472775
2069 950 400 64 0 3155441
2125 900 400 64 0 1833081
2125 900 400 128 0 3813967
2181 900 400 64 0 2272002
2181 900 400 128 0 820515
2237 900 400 64 0 879720
2237 900 400 128 0 2663401
2237 950 400 128 0 1574162
2293 900 400 128 0 1655891
2293 950 400 64 0 1678197
2349 900 400 128 0 2391478
2400 950 400 128 0 9584026
306 750 750 0 2 30645617
1061 750 400 16 2 27203800
1061 800 450 8 2 30215368
1061 800 450 16 2 24956104
1287 950 600 4 2 50423167
1287 1050 600 1 2 46792989
2560 950 350 192 0 1876112
2640 1000 350 192 0 2447925
2720 1000 350 192 0 1430114
2800 1000 350 192 0 285939
2880 1000 350 192 0 16801
A 316 332 1239 1651 10 9 588009938 28202101 20464251
1434 850 400 32 0 16912881
1490 850 400 32 0 21052671
1658 900 400 32 0 323395
1714 900 400 32 0 7851665
1770 900 400 32 0 3955800
1770 900 400 64 0 9147233
1826 900 400 32 0 262903
1826 900 400 64 0 8153877
1882 900 400 64 0 1250811
1882 950 400 32 0 2609151
1938 950 400 32 0 4591371
1938 950 400 64 0 101634
1994 900 400 64 0 2379931
1994 950 400 64 0 4683596
2050 900 400 64 0 3355686
2050 950 400 64 0 2386525
2106 900 400 64 0 2097032
2106 900 400 128 0 2916051
2162 900 400 64 0 2197134
2162 900 400 128 0 1189004
2218 900 400 64 0 2082940
2218 900 400 128 0 1055947
2218 950 400 128 0 1827378
2274 900 400 128 0 1878621
2274 950 400 64 0 675685
2274 950 400 128 0 1323018
2330 900 400 128 0 1929740
2330 950 400 128 0 531681
2386 900 400 128 0 1145401
2400 950 400 128 0 8668484
316 750 750 0 2 30345894
316 800 800 0 2 7090903
1042 750 400 16 2 28433553
1042 800 450 8 2 32049428
1042 800 500 8 2 3066933
1042 800 500 16 2 21637629
1239 950 600 4 2 53738314
1239 1050 600 1 2 51196924
2560 950 350 192 0 2598188
2640 1000 350 192 0 2873358
2720 1000 350 192 0 1072107
2800 1000 350 192 0 489229
2880 1000 350 192 0 14049
A 332 348 1194 1593 10 9 558747022 26424165 20941430
1415 850 400 32 0 15414160
1471 850 400 32 0 22681394
1639 900 400 32 0 1444190
1695 900 400 32 0 6934687
1751 900 400 32 0 5637179
1751 900 400 64 0 7721972
1807 900 400 64 0 8808635
1863 900 400 64 0 2439442
1863 950 400 32 0 2286939
1919 950 400 32 0 4637257
1975 900 400 64 0 1042917
1975 950 400 32 0 678211
1975 950 400 64 0 3921257
2031 900 400 64 0 4089626
2031 950 400 64 0 3182854
2087 900 400 64 0 3125305
2087 900 400 128 0 690484
2143 900 400 64 0 712800
2143 900 400 128 0 3427229
2199 900 400 64 0 2651635
2199 900 400 128 0 2415154
2255 900 400 64 0 1553707
2255 900 400 128 0 2090665
2255 950 400 128 0 334070
2311 900 400 128 0 1997381
2311 950 400 64 0 843772
2367 900 400 128 0 1806729
2400 950 400 128 0 8470442
332 750 750 0 2 5895364
332 800 800 0 2 39242537
1023 750 400 16 2 25994488
1023 800 450 8 2 14480256
1023 800 500 8 2 22466397
1023 800 500 16 2 26097368
1194 950 600 4 2 56359425
1194 1050 600 1 2 55505834
2560 950 350 192 0 2777000
2640 1000 350 192 0 2966002
2720 1000 350 192 0 1328404
2800 1000 350 192 0 507428
2880 1000 350 192 0 104707
A 348 364 1153 1539 10 9 530303433 25744021 21082847
1396 850 400 32 0 17497539
1452 850 400 32 0 23705717
1620 900 400 32 0 2922566
1676 900 400 32 0 4382582
1732 900 400 32 0 4847977
1732 900 400 64 0 9273859
1788 900 400 32 0 8243964
1844 900 400 64 0 3033943
1900 900 400 64 0 4594304
1900 950 400 32 0 1745543
1956 950 400 64 0 6077808
2012 900 400 64 0 3482960
2012 950 400 64 0 3823284
2068 900 400 64 0 3181711
2068 950 400 64 0 484025
2124 900 400 64 0 891022
2124 900 400 128 0 3945576
2180 900 400 64 0 2681177
2180 900 400 128 0 2590034
2236 900 400 64 0 1678392
2236 900 400 128 0 2277615
2292 900 400 128 0 1750629
2292 950 400 64 0 930498
2348 900 400 128 0 2856465
2348 950 400 128 0 299029
2400 950 400 128 0 7916399
348 800 800 0 2 52670002
1004 750 450 16 2 30049394
1004 800 450 8 2 20628900
1004 800 500 8 2 19661690
1004 800 500 16 2 20502539
1153 950 600 4 2 57943318
1153 1050 600 1 2 59879586
2560 950 350 192 0 3013135
2640 1000 350 192 0 3059874
2720 1000 350 192 0 1166371
2800 1000 350 192 0 514971
2880 1000 350 192 0 14979
A 364 380 1114 1489 10 9 505187822 24913443 21612822
1322 850 400 16 0 5398250
1378 850 400 32 0 19964374
1434 850 400 32 0 13788031
1434 900 450 32 0 4103264
1602 900 400 32 0 5558651
1658 900 400 32 0 1791464
1714 900 400 32 0 12893499
1714 900 400 64 0 682957
1770 900 400 32 0 1
1770 900 400 64 0 15311656
1826 900 400 64 0 1484511
1882 900 400 64 0 1245941
1882 950 400 32 0 3706790
1938 950 400 32 0 1887203
1938 950 400 64 0 3082240
1994 900 400 64 0 4111222
1994 950 400 64 0 2978220
2050 900 400 64 0 3253946
2050 950 400 64 0 955170
2106 900 400 64 0 2239408
2162 900 400 64 0 1880032
2162 900 400 128 0 3943302
2218 900 400 64 0 3700336
2218 900 400 128 0 1918217
2274 900 400 128 0 2022852
2274 950 400 128 0 1364836
2330 900 400 128 0 3138641
2330 950 400 128 0 256218
2386 900 400 128 0 685763
2400 950 400 128 0 7346017
364 800 800 0 2 60964361
986 750 450 16 2 27326357
986 800 500 8 2 42943601
986 800 500 16 2 21358916
1114 850 600 4 2 14327150
1114 950 600 1 2 65896648
1114 950 600 4 2 41613524
2560 950 350 192 0 3056097
2640 1000 350 192 0 3182210
2720 1000 350 192 0 1122398
2800 1000 350 192 0 552341
2880 1000 350 192 0 7666
A 380 396 1078 1442 10 9 485951152 23719460 22170100
1360 900 450 32 0 21321344
1416 850 400 32 0 13919683
1416 900 450 32 0 3873344
1584 900 400 32 0 7321107
1640 900 400 32 0 1348289
1696 900 400 32 0 7466227
1696 900 400 64 0 6920523
1752 900 400 32 0 11621334
1808 900 400 64 0 3225726
1864 900 400 64 0 6731570
1920 950 400 64 0 5310630
1976 900 400 64 0 3933375
1976 950 400 64 0 3205066
2032 900 400 64 0 4601205
2032 950 400 64 0 23377
2088 900 400 64 0 1022039
2144 900 400 64 0 3018240
2144 900 400 128 0 2378840
2200 900 400 64 0 2980200
2200 900 400 128 0 1236767
2200 950 400 128 0 1995806
2256 900 400 128 0 2412901
2256 950 400 128 0 1371972
2312 900 400 128 0 2287704
2312 950 400 64 0 618567
2368 900 400 128 0 2910670
2400 950 400 128 0 6785612
380 800 800 0 2 69330620
968 750 450 16 2 32232404
968 800 500 8 2 44143565
968 800 500 16 2 21671076
1078 850 600 4 2 22328045
1078 950 600 1 2 70124111
1078 950 600 4 2 34241892
2560 950 350 192 0 3525676
2640 1000 350 192 0 2517565
2720 1000 350 192 0 1168529
2800 1000 350 192 0 558379
A 396 412 1044 1399 10 9 463837789 24810458 21851968
1287 900 500 16 0 14175495
1343 850 400 16 0 9841548
1343 900 450 32 0 15869552
1399 850 400 32 0 10175353
1399 900 450 32 0 8928641
1567 900 400 32 0 6825776
1623 900 400 32 0 4056238
1679 900 400 32 0 3142599
1679 900 400 64 0 10309271
1735 900 400 32 0 11766213
1791 900 400 32 0 3520660
1847 900 400 64 0 5058800
1903 950 400 64 0 6326006
1959 900 400 64 0 3810214
1959 950 400 64 0 2700814
2015 900 400 64 0 3956983
2015 950 400 64 0 480743
2071 900 400 64 0 1298745
2127 900 400 64 0 2216823
2127 900 400 128 0 1093979
2127 950 400 64 0 888625
2183 900 400 64 0 2733661
2183 900 400 128 0 5088896
2239 900 400 64 0 2022509
2239 900 400 128 0 1947856
2295 900 400 128 0 3313910
2351 900 400 128 0 3745662
2400 950 400 128 0 5914290
396 800 800 0 2 35968777
396 850 850 0 2 42706707
951 800 500 8 2 44364993
951 800 500 16 2 33955364
1044 850 600 4 2 25546058
1044 950 600 1 2 76743863
1044 950 600 4 2 33385515
2560 950 350 192 0 3201279
2640 1000 350 192 0 2397619
2720 1000 350 192 0 1199533
2800 1000 350 192 0 526425
A 412 428 1011 1358 10 9 443188694 24578585 21478330
1270 900 500 16 0 23083128
1326 850 450 16 0 19051079
1326 850 450 32 0 28682956
1326 900 450 16 0 10255999
1550 900 400 32 0 9257487
1606 900 400 32 0 5620137
1662 900 400 32 0 6031094
1718 900 400 32 0 8315980
1718 900 400 64 0 10932653
1774 900 400 32 0 2432825
1774 900 400 64 0 4240375
1830 900 400 64 0 3066970
1886 950 400 64 0 4447251
1942 950 400 64 0 4132100
1998 900 400 64 0 4684701
1998 950 400 64 0 3199408
2054 900 400 64 0 1377320
2110 900 400 64 0 1931813
2110 900 400 128 0 453206
2110 950 400 64 0 1309278
2166 900 400 64 0 2625082
2166 900 400 128 0 5204281
2222 900 400 64 0 764777
2222 900 400 128 0 2279170
2278 900 400 128 0 678338
2278 950 400 64 0 1327245
2334 900 400 128 0 1208420
2334 950 400 128 0 1271853
2390 900 400 128 0 581860
2400 950 400 128 0 9126041
412 800 800 0 2 24744283
412 850 850 0 2 63320755
934 800 500 8 2 52759368
1011 850 600 4 2 42983411
1011 950 600 1 2 81227624
1011 950 600 4 2 26414254
2560 950 350 192 0 2999524
2640 1000 350 192 0 2422718
2720 1000 350 192 0 1404073
2800 1000 350 192 0 437103
A 428 444 981 1320 10 9 427148852 22520267 22135523
1253 900 500 16 0 20984288
1309 850 450 16 0 19087996
1309 850 450 32 0 21663912
1309 900 500 16 0 13577895
1477 850 400 32 0 5558248
1533 900 400 32 0 8092296
1589 900 400 32 0 9311774
1645 900 400 32 0 2146267
1701 900 400 32 0 16438718
1757 900 400 64 0 11937595
1813 900 400 64 0 2477659
1869 900 400 64 0 4143749
1925 950 400 64 0 2650015
1981 950 400 64 0 7502492
2037 950 400 64 0 2779618
2093 900 400 64 0 376208
2093 950 400 64 0 3456915
2149 900 400 64 0 3123151
2149 900 400 128 0 4941540
2205 900 400 64 0 3597094
2261 950 400 128 0 2639918
2317 900 400 128 0 2945088
2317 950 400 128 0 508728
2373 950 400 128 0 902348
2400 950 400 128 0 8329430
428 850 850 0 2 95962254
917 800 500 8 2 55902132
981 850 600 4 2 65933382
981 950 600 1 2 87950917
2560 950 350 192 0 3465439
2640 1000 350 192 0 2398103
2720 1000 350 192 0 1576825
2800 1000 350 192 0 479963
A 444 460 953 1283 10 9 414573204 21673084 23001952
1237 900 500 16 0 50317019
1349 900 450 16 0 5700955
1349 900 450 32 0 27396385
1405 850 400 32 0 3539129
1517 900 400 32 0 6765377
1573 900 400 32 0 9996682
1629 900 400 32 0 3314448
1685 900 400 32 0 11302320
1741 900 400 32 0 1507624
1741 900 400 64 0 13904593
1797 900 400 32 0 1680694
1853 900 400 64 0 3303530
1853 950 400 32 0 237012
1909 950 400 64 0 7194244
1965 950 400 64 0 6197240
2021 900 400 64 0 3401845
2077 900 400 64 0 16245
2077 950 400 64 0 727789
2133 900 400 64 0 1734134
2133 900 400 128 0 2661968
2133 950 400 64 0 2591975
2189 900 400 64 0 2230831
2189 900 400 128 0 2119546
2189 950 400 128 0 801473
2245 900 400 128 0 1962238
2245 950 400 128 0 862091
2301 900 400 128 0 808554
2301 950 400 64 0 1756191
2357 900 400 128 0 1751195
2357 950 400 128 0 782801
2400 950 400 128 0 8569396
444 850 850 0 2 62227096
444 900 900 0 2 43894031
901 800 500 8 2 52288861
953 850 600 4 2 65646572
953 950 600 1 2 92947265
2560 950 350 192 0 3616203
2640 1000 350 192 0 2201576
2720 1000 350 192 0 1160722
2800 1000 350 192 0 421895
2880 1000 350 192 0 47803
2960 1000 350 192 0 10077
A 460 476 925 1249 10 9 396563523 20485888 22677510
1277 900 500 16 0 24860054
1333 850 450 16 0 2144172
1333 900 450 16 0 1112889
1333 900 500 16 0 14766058
1333 900 500 32 0 16085765
1389 900 450 16 0 13911112
1501 850 400 32 0 11253276
1557 900 400 32 0 9745830
1613 900 400 32 0 7820327
1669 900 400 32 0 8053211
1725 900 400 32 0 8925835
1781 900 400 64 0 4018539
1837 900 400 64 0 3670971
1893 950 400 64 0 4125738
1949 950 400 64 0 8296868
2005 950 400 64 0 5154216
2061 950 400 64 0 3331187
2117 900 400 64 0 1926641
2117 900 400 128 0 2507936
2117 950 400 64 0 2198805
2173 900 400 64 0 3399678
2173 900 400 128 0 3837259
2229 900 400 64 0 222584
2229 900 400 128 0 2084774
2285 900 400 128 0 1015439
2285 950 400 64 0 1252876
2341 900 400 128 0 2583048
2341 950 400 128 0 829304
2400 950 400 128 0 7913779
460 800 650 1 2 46890429
460 850 850 0 2 50868555
460 900 900 0 2 62361235
885 800 500 8 2 44578618
885 800 550 8 2 13266079
925 850 600 4 2 71928184
925 950 600 1 2 53049830
1235 850 500 8 0 8862112
2560 950 350 192 0 3284224
2640 1000 350 192 0 2255395
2720 1000 350 192 0 1938170
2800 1000 350 192 0 387648
A 476 492 900 1216 10 9 379176945 17137514 24077739
1262 900 550 16 0 26814365
1318 850 450 16 0 11038209
1318 900 450 16 0 18306333
1318 900 500 16 0 2797055
1374 900 500 32 0 29613280
1542 900 400 32 0 9387490
1598 900 400 32 0 11043368
1654 900 400 32 0 6591830
1710 900 400 32 0 8840844
1766 900 400 64 0 3450781
1822 900 400 64 0 1947443
1878 950 400 64 0 5636310
1934 950 400 32 0 5340324
1990 950 400 64 0 5873950
2046 950 400 64 0 4962779
2102 900 400 64 0 2247957
2102 950 400 64 0 3982456
2158 900 400 64 0 2826495
2158 900 400 128 0 5594349
2214 900 400 64 0 1926116
2270 950 400 64 0 339164
2270 950 400 128 0 2633185
2326 900 400 128 0 3425176
2326 950 400 128 0 372012
2382 900 400 128 0 638309
2400 950 400 128 0 6785243
476 850 850 0 2 81152495
476 850 650 1 2 59207404
476 900 900 0 2 43691898
870 800 550 8 2 58225452
900 850 600 4 2 64320234
900 950 600 1 2 48949653
1210 850 500 8 0 8947681
2560 950 350 192 0 4296948
2640 1000 350 192 0 3103169
2720 1000 350 192 0 1816886
2800 1000 350 192 0 563549
A 492 508 873 1184 10 9 364101446 19142330 24221547
1247 900 550 16 0 24653881
1303 850 450 32 0 12853828
1303 900 500 16 0 25038374
1359 850 450 16 0 19625160
1359 850 450 32 0 7632392
1527 900 450 32 0 8362518
1583 900 450 32 0 11754823
1639 900 400 32 0 7826932
1695 900 400 32 0 6592344
1751 900 400 32 0 3265822
1807 900 400 64 0 1785150
1863 950 400 64 0 8592388
1919 950 400 32 0 6327759
1975 950 400 64 0 5169966
2031 950 400 64 0 2952332
2087 950 400 64 0 5203340
2143 900 400 64 0 1948018
2143 900 400 128 0 5125178
2143 950 400 64 0 2020775
2199 900 400 64 0 2733536
2255 950 400 64 0 692030
2255 950 400 128 0 1872909
2311 950 400 128 0 3563265
2367 950 400 128 0 2022642
2400 950 400 128 0 6599638
492 850 850 0 2 42817974
492 850 650 1 2 66114601
492 900 900 0 2 94417974
855 800 550 8 2 56148044
873 850 600 4 2 63513950
873 950 600 1 2 44166418
1183 850 500 8 0 10687891
2560 950 350 192 0 3282845
2640 1000 350 192 0 3026269
2720 1000 350 192 0 1865610
2800 1000 350 192 0 471294
2880 1000 350 192 0 24079
A 508 524 848 1154 10 9 337959868 16419924 25413218
1232 900 550 16 0 29257672
1288 850 450 16 0 6448084
1288 850 500 32 0 1541049
1288 900 500 16 0 27521309
1344 850 450 16 0 14331109
1344 900 500 32 0 17634700
1400 850 450 32 0 5221352
1512 900 450 32 0 10160690
1568 900 450 32 0 12333621
1624 900 400 32 0 7671344
1680 900 400 32 0 1592768
1736 900 400 32 0 408247
1792 900 400 64 0 7363969
1848 900 400 64 0 810103
1848 950 400 32 0 5821794
1904 950 400 32 0 1533215
1904 950 400 64 0 6922101
1960 950 400 32 0 1301801
1960 950 400 64 0 3915523
2016 950 400 64 0 2044252
2072 950 400 64 0 4551795
2128 900 400 64 0 2059624
2128 900 400 128 0 2847515
2128 950 400 64 0 2657007
2184 900 400 64 0 1744347
2184 950 400 128 0 1422794
2240 950 400 64 0 790530
2240 950 400 128 0 1721916
2296 950 400 64 0 1219572
2296 950 400 128 0 2047054
2352 900 400 128 0 1840833
2352 950 400 128 0 1725752
2400 950 400 128 0 7721041
508 800 600 1 2 11349758
508 850 650 1 2 82948507
508 900 900 0 2 151618051
848 850 600 4 2 72295980
848 950 600 1 2 30105100
1048 850 500 8 0 56965166
2480 950 350 192 0 483971
2560 950 350 192 0 3348645
2640 1000 350 192 0 2817960
2720 1000 350 192 0 1526863
2800 1000 350 192 0 324356
2880 1000 350 192 0 53409
A 524 540 823 1126 10 9 323008017 18152745 24472968
1218 900 550 16 0 33915354
1274 900 550 16 0 28268561
1330 850 450 16 0 14742514
1330 900 500 16 0 9985997
1330 900 500 32 0 13943025
1386 850 450 32 0 7089972
1498 900 450 32 0 12454863
1554 900 450 32 0 10603136
1610 900 400 32 0 8752495
1666 900 400 32 0 3311338
1722 900 400 32 0 2738730
1778 900 400 64 0 3090655
1834 900 400 64 0 2582184
1834 950 400 64 0 5062642
1890 950 400 32 0 1672543
1890 950 400 64 0 6633002
1946 950 400 32 0 5219557
2002 950 400 64 0 3152318
2058 950 400 64 0 4695533
2114 950 400 64 0 3133591
2170 900 400 64 0 2815511
2170 900 400 128 0 530327
2226 900 400 64 0 335801
2226 950 400 128 0 3009912
2282 950 400 64 0 1677259
2282 950 400 128 0 2055600
2338 900 400 128 0 905620
2338 950 400 64 0 1408880
2338 950 400 128 0 1907353
2400 950 400 128 0 9043233
524 700 550 8 2 49867415
524 800 600 1 2 10377179
524 800 600 2 2 9651061
524 850 650 1 2 82290410
524 900 900 0 2 151071017
823 850 600 4 2 61751040
823 950 600 1 2 27252646
1023 850 500 8 0 17672809
2560 950 350 192 0 2985370
2640 1000 350 192 0 2714459
2720 1000 350 192 0 1682913
2800 1000 350 192 0 238646
2880 1000 350 192 0 79373
A 540 556 797 1098 10 9 313124008 17256253 24831001
1148 900 550 8 0 13788983
1204 900 550 16 0 25682665
1260 900 550 16 0 28095528
1316 850 450 16 0 18626996
1316 900 500 16 0 15442808
1372 850 450 32 0 15582641
1484 900 450 32 0 11930762
1540 900 450 32 0 10740143
1596 850 400 32 0 7679094
1596 900 450 32 0 5164527
1652 900 400 32 0 2121870
1708 900 400 32 0 2589773
1764 900 400 64 0 949064
1820 950 400 64 0 7479817
1876 900 400 64 0 4366983
1876 950 400 64 0 5781526
1932 950 400 32 0 6319209
1988 950 400 64 0 2582357
2044 900 400 64 0 257370
2044 950 400 64 0 3637425
2100 950 400 64 0 2777602
2156 900 400 64 0 1681937
2156 950 400 64 0 1772311
2212 900 400 64 0 745305
2212 950 400 128 0 3023900
2268 950 400 64 0 974203
2268 950 400 128 0 2222087
2324 950 400 64 0 2100738
2324 950 400 128 0 1723818
2380 950 400 128 0 1650925
2400 950 400 128 0 8564173
540 700 550 8 2 54322475
540 800 600 2 2 8109133
540 850 650 1 2 94679127
540 900 900 0 2 153139982
797 850 600 4 2 65364598
797 950 600 1 2 25400700
2560 950 350 192 0 2794231
2640 1000 350 192 0 3085474
2720 1000 350 192 0 1550524
2800 1000 350 192 0 351819
2880 1000 350 192 0 92294
A 556 572 772 1072 10 9 299549691 12469198 25575960
1190 900 550 8 0 22520540
1246 900 550 16 0 29504645
1302 850 450 16 0 4448088
1302 850 500 32 0 9045833
1302 900 500 16 0 12298839
1302 900 550 16 0 12865398
1358 850 450 16 0 16550660
1358 850 500 32 0 13166213
1526 900 450 32 0 10049972
1582 900 450 32 0 12284145
1638 900 450 32 0 6295372
1694 900 400 32 0 3936885
1750 900 400 32 0 2065048
1806 900 400 64 0 5311705
1862 950 400 64 0 9140300
1918 950 400 32 0 2908831
1918 950 400 64 0 4603939
1974 950 400 64 0 2965269
2030 950 400 64 0 4285178
2086 950 400 64 0 3755595
2142 900 400 64 0 3257712
2142 900 400 128 0 1651560
2198 900 400 64 0 1666148
2198 950 400 128 0 2399877
2254 950 400 64 0 579393
2254 950 400 128 0 1860822
2310 950 400 64 0 1275706
2310 950 400 128 0 1786334
2366 950 400 128 0 1834968
2400 950 400 128 0 6642645
556 700 550 8 2 53738066
556 800 600 2 2 25088430
556 850 650 1 2 56834291
556 850 700 1 2 28374527
556 900 900 0 2 166243069
772 850 600 1 2 24104904
772 850 600 4 2 54096688
972 850 500 8 0 10249176
2480 950 350 192 0 4153455
2560 950 350 192 0 2828079
2640 1000 350 192 0 2891451
2720 1000 350 192 0 1555061
2800 1000 350 192 0 324613
2880 1000 350 192 0 81869
2960 1000 350 192 0 12372
A 572 588 754 1047 10 9 287511977 11847677 25803324
1188 900 550 8 0 13739166
1244 900 550 16 0 38312549
1300 850 450 16 0 69645
1300 850 500 16 0 6194716
1300 850 500 32 0 24020847
1300 900 500 16 0 12127695
1300 900 550 16 0 3478208
1356 850 450 16 0 12956989
1524 900 450 32 0 10864930
1580 900 450 32 0 11086938
1636 900 450 32 0 6699069
1692 900 450 32 0 4057925
1748 900 400 32 0 1924411
1804 900 400 64 0 5865014
1860 950 400 64 0 9124105
1916 950 400 32 0 3318950
1916 950 400 64 0 2893764
1972 950 400 64 0 3650266
2028 950 400 64 0 3366258
2084 900 400 64 0 1365549
2084 950 400 64 0 3955231
2140 900 400 64 0 1933868
2140 900 400 128 0 2287573
2140 950 400 64 0 598497
2196 900 400 64 0 1521125
2196 950 400 128 0 1973804
2252 950 400 64 0 937748
2252 950 400 128 0 1838517
2308 950 400 64 0 947657
2308 950 400 128 0 1629400
2364 900 400 128 0 572911
2364 950 400 128 0 2031062
2400 950 400 128 0 6174190
572 700 550 8 2 54969018
572 750 600 4 2 1
572 800 600 2 2 22275909
572 850 650 1 2 64916835
572 850 700 1 2 25826237
572 900 900 0 2 37902618
572 950 950 0 2 137880561
754 850 600 1 2 16698901
754 850 600 4 2 54336144
954 850 500 8 0 14731683
1174 850 500 8 0 6755771
2480 950 350 192 0 3843683
2560 950 350 192 0 3174192
2640 1000 350 192 0 2666198
2720 1000 350 192 0 1690685
2800 1000 350 192 0 333616
2880 1000 350 192 0 13964
A 588 604 731 1022 10 9 278562168 13317666 25542525
1204 900 550 8 0 16606444
1260 900 550 16 0 39889593
1316 850 450 16 0 17386789
1316 850 500 32 0 13965931
1316 900 500 16 0 11636489
1372 850 450 32 0 4499098
1484 900 450 32 0 8357477
1540 900 450 32 0 9929638
1596 900 450 32 0 9055440
1652 900 450 32 0 5601070
1708 900 400 32 0 3787819
1764 900 400 64 0 2965561
1820 950 450 32 0 5724722
1876 950 400 64 0 9130614
1932 950 400 32 0 3843749
1988 950 400 64 0 3913928
2044 950 400 64 0 5227833
2100 900 400 64 0 156229
2100 950 400 64 0 4109007
2156 900 400 64 0 3257017
2156 900 400 128 0 2265561
2212 900 400 64 0 322493
2212 950 400 128 0 3408521
2268 950 400 64 0 2229918
2324 950 400 64 0 17766
2324 950 400 128 0 3127935
2380 950 400 128 0 1279013
2400 950 400 128 0 7459179
588 700 550 8 2 31671942
588 750 550 8 2 28344097
588 800 600 2 2 29080221
588 850 650 1 2 24264846
588 900 900 0 2 41209151
588 900 700 1 2 59926837
588 950 950 0 2 147192281
731 850 600 1 2 15731157
731 850 600 4 2 53930505
1151 850 500 8 0 16983751
2480 950 350 192 0 88949
2560 950 350 192 0 3600483
2640 1000 350 192 0 3123858
2720 1000 350 192 0 2000364
2800 1000 350 192 0 650378
2880 1000 350 192 0 12282
A 604 610 719 1012 10 9 265783096 10771973 26506483
1164 900 550 8 0 13365133
1220 900 550 16 0 23082616
1276 850 500 16 0 6645775
1276 850 500 32 0 2363938
1276 900 550 16 0 32181504
1332 850 500 16 0 13224614
1332 850 500 32 0 7790695
1332 900 500 32 0 17215502
1388 850 450 32 0 2058175
1500 900 450 32 0 4116130
1556 900 450 32 0 9666529
1612 900 450 32 0 6096536
1668 900 400 32 0 5193197
1724 900 400 32 0 2807910
1780 900 400 64 0 7351513
1836 950 400 64 0 3884213
1836 950 450 32 0 3053951
1892 950 400 32 0 2828701
1892 950 400 64 0 3309704
1948 950 400 64 0 4441091
2004 950 400 64 0 3802987
2060 900 400 64 0 1344980
2060 950 400 64 0 3172467
2116 900 400 64 0 3295364
2172 900 400 64 0 1513656
2172 950 400 128 0 2727743
2228 950 400 64 0 376795
2228 950 400 128 0 3017269
2284 950 400 64 0 2200212
2284 950 400 128 0 544209
2340 900 400 128 0 1906173
2340 950 400 128 0 2401483
2400 950 400 128 0 5856879
604 700 550 8 2 24951856
604 750 550 8 2 37087689
604 800 600 2 2 26625204
604 850 650 1 2 14205315
604 900 900 0 2 32281961
604 900 700 1 2 67025296
604 950 950 0 2 163949976
719 850 600 1 2 15030517
719 850 600 4 2 50280966
1139 850 500 8 0 10257649
2480 950 350 192 0 3753776
2560 950 350 192 0 3367731
2640 1000 350 192 0 2288164
2720 1000 350 192 0 1352787
2800 1000 350 192 0 584832
2880 1000 350 192 0 108108
H 610 610 610 610 6 7 0 7751506 26354807
610 750 550 4 0 29744265
610 750 600 8 0 62760277
610 800 600 2 0 33117930
610 800 600 4 0 45140074
610 850 650 1 0 28293295
610 850 650 2 0 23748589
610 900 900 0 0 62689734
610 900 700 1 0 101505604
610 950 950 0 0 11443850
610 1000 1000 0 0 306960340
1090 900 550 8 0 12967988
1090 900 600 8 0 12889918
1150 900 600 16 0 36785710
1210 850 500 16 0 24351012
1210 850 500 32 0 22469947
1210 850 550 16 0 292619
1210 900 550 16 0 1607345
1270 850 500 16 0 5746497
1270 850 500 32 0 4774147
1390 900 500 32 0 446815
1450 900 500 32 0 6558484
1510 900 500 32 0 11484738
1570 850 450 32 0 3101544
1570 900 450 32 0 6588875
1630 900 450 32 0 1758237
1690 900 400 32 0 3302886
1690 900 450 32 0 2663511
1750 900 400 32 0 3435263
1810 900 400 64 0 10873482
1870 950 400 32 0 1959153
1870 950 400 64 0 3179614
1930 950 400 32 0 1014005
1930 950 400 64 0 3751095
1990 950 400 64 0 5081205
2050 950 400 64 0 2126603
2110 900 400 64 0 1311277
2110 950 400 64 0 4686046
2170 900 400 64 0 1511325
2170 950 400 64 0 662251
2170 950 400 128 0 3179630
2230 950 400 64 0 524639
2230 950 400 128 0 2660131
2290 950 400 64 0 1735296
2290 950 400 128 0 1083338
2350 900 400 128 0 1695317
2350 950 400 128 0 2198318
2400 950 400 128 0 5009346
1030 850 500 8 0 28261599
1140 850 500 8 0 3027569
2480 950 350 192 0 3733599
2560 950 350 192 0 4344081
2640 1000 350 192 0 2277457
2720 1000 350 192 0 1724300
2800 1000 350 192 0 587188
2880 1000 350 192 0 16359
R 15 20 3715 3999 10 9 971716274 0 27233727
R 20 25 3515 3999 10 9 953693545 0 45256456
R 25 30 3350 3999 10 9 932464805 0 39955003
2400 850 400 64 1 4602857
2400 850 400 128 1 16246168
R 30 45 2971 3999 10 9 908167611 0 25371086
2400 900 400 64 1 6632166
2400 950 400 32 1 2779776
2400 950 400 64 1 4034728
2400 1000 400 32 1 6031586
2960 1000 350 192 0 23068317
R 45 60 2701 3605 10 9 843094547 0 38881609
2400 850 400 64 1 3183450
2400 900 400 64 1 3191440
2400 950 400 32 1 3413450
2400 950 400 64 1 5798476
2400 1000 400 32 1 1441641
2400 1050 400 32 1 16278681
2640 1000 350 192 0 16572735
2880 1000 350 192 0 732145
2960 1000 350 192 0 321544
R 60 75 2484 3275 10 9 782606735 0 33416517
2400 850 400 64 1 2083856
2400 850 400 128 1 9192933
2400 900 400 64 1 1335319
2400 900 400 128 1 2984188
2400 950 400 32 1 3568001
2400 950 400 64 1 8141390
2400 1000 400 32 1 1457889
2400 1050 400 32 1 35209481
2720 1000 350 192 0 711482
2800 1000 350 192 0 1306266
2880 1000 350 192 0 2533846
2960 1000 350 192 0 3746111
R 75 90 2311 3001 10 9 727976617 6142356 21168928
2311 850 400 64 1 3073343
2311 850 400 128 1 6125981
2311 900 400 64 1 5513848
2311 950 400 32 1 4891116
2311 950 400 64 1 6188128
2311 1000 400 32 1 1797099
2311 1050 400 32 1 57891337
2640 1000 350 192 0 2341842
2720 1000 350 192 0 3020156
2800 1000 350 192 0 2954827
2880 1000 350 192 0 4561375
2960 1000 350 192 0 6377502
R 90 105 2161 2771 10 9 729894702 0 27761125
2161 850 400 64 1 4312118
2161 900 400 32 1 4962161
2161 900 400 64 1 6755856
2161 950 400 32 1 3002516
2161 1000 400 32 1 2706917
2161 1050 400 32 1 90434396
2400 900 400 64 1 6676536
2640 1000 350 192 0 4033300
2720 1000 350 192 0 4773387
2800 1000 350 192 0 4960627
2880 1000 350 192 0 5235592
2960 1000 350 192 0 3265907
R 105 130 1955 2450 10 9 678578616 17675164 21322928
1955 850 400 32 1 5165250
1955 900 400 32 1 11713293
1955 900 400 64 1 6976006
1955 950 400 16 1 11301770
1955 1000 400 16 1 4563398
1955 1050 450 16 1 90440631
2235 950 400 64 1 2211803
2291 950 400 64 1 2413950
2347 950 400 32 1 385220
2347 950 400 64 1 1624379
2400 850 400 128 1 1308846
2400 900 400 64 1 2900620
2400 900 400 128 1 5941053
2400 950 400 32 1 1948433
2400 950 400 64 1 1643445
2640 1000 350 192 0 11763826
2720 1000 350 192 0 3324665
2800 1000 350 192 0 126915
2880 1000 350 192 0 481857
2960 1000 350 192 0 298936
R 130 155 1784 2184 10 9 599492222 15926971 24186296
2400 900 400 128 0 3508693
2400 950 400 64 0 4070267
2400 950 400 128 0 6164524
2400 1000 400 64 0 1786831
1784 850 400 32 1 7021327
1784 900 400 16 1 8122188
1784 900 400 32 1 9765586
1784 950 400 16 1 8569108
1784 1000 450 16 1 9512459
1784 1050 500 16 1 144117637
2176 950 400 32 1 7505710
2176 950 400 64 1 6582054
2480 950 350 192 0 4445868
2560 950 350 192 0 15225797
2640 1000 350 192 0 2277386
2720 1000 350 192 0 35076
2800 1000 350 192 0 323121
2880 1000 350 192 0 302688
R 155 180 1640 1958 10 9 553001923 14886187 24695483
2256 1000 400 64 0 7001316
2312 1050 400 32 0 4388350
2368 1050 400 32 0 2749906
2400 900 400 128 0 3439920
2400 950 400 64 0 4249048
2400 950 400 128 0 5981023
2400 1000 400 64 0 2056396
2400 1050 400 32 0 2594112
2400 1050 400 64 0 2282516
1640 800 400 32 1 4212469
1640 850 400 16 1 7777744
1640 850 400 32 1 5089731
1640 900 400 16 1 9710467
1640 900 400 32 1 10977121
1640 950 450 16 1 5701427
1640 1000 500 16 1 230643147
2480 950 350 192 0 5129059
2560 950 350 192 0 16352419
2640 1000 350 192 0 78974
2720 1000 350 192 0 554153
2800 1000 350 192 0 442620
2880 1000 350 192 0 11378
R 180 205 1515 1763 10 9 521921634 24675176 19165109
1963 950 400 64 0 8004598
2019 950 400 64 0 11282356
2075 900 400 64 0 7487184
2075 900 400 128 0 7027229
2075 950 400 64 0 4026406
2131 900 400 128 0 1728593
2187 900 400 128 0 1570436
2243 900 400 64 0 1460650
2243 900 400 128 0 1330276
2243 950 400 128 0 1184120
2299 900 400 128 0 2506128
2299 950 400 128 0 1349506
2355 900 400 128 0 4119493
2400 900 400 128 0 5118115
1515 800 400 32 1 4981584
1515 850 400 16 1 11307816
1515 850 400 32 1 17812152
1515 900 450 16 1 23988022
1515 950 450 8 1 31683023
1515 950 500 8 1 3437828
1515 1000 500 4 1 18041058
1515 1050 550 4 1 131914822
1739 850 400 32 1 8934938
1739 900 400 32 1 4335913
2480 950 350 192 0 6076269
2560 950 350 192 0 4933719
2640 1000 350 192 0 1288774
2720 1000 350 192 0 1613707
2800 1000 350 192 0 554978
2880 1000 350 192 0 140299
R 205 230 1404 1658 10 9 536870948 27171303 23021281
1908 950 400 32 0 6329390
1964 950 400 64 0 10166668
2020 900 400 64 0 2067396
2020 950 400 32 0 3643697
2020 950 400 64 0 9224250
2076 900 400 64 0 2848561
2076 900 400 128 0 7097541
2076 950 400 64 0 176426
2132 900 400 64 0 3822491
2188 900 400 64 0 1250206
2188 900 400 128 0 3671249
2244 900 400 128 0 5748884
2244 950 400 128 0 344547
2300 900 400 128 0 4748972
2356 900 400 128 0 1148969
2400 900 400 128 0 5232302
1404 800 400 32 1 28935093
1404 850 400 16 1 20102621
1404 850 400 32 1 25592912
1404 900 450 8 1 15062308
1404 900 450 16 1 19912015
1404 950 500 8 1 24245453
1404 1000 500 4 1 77285697
1404 1050 600 1 1 91484311
2560 950 350 192 0 4085139
2640 1000 350 192 0 3025475
2720 1000 350 192 0 1506266
R 230 255 1307 1609 10 9 476128122 29635758 22700235
1811 950 400 32 0 4957929
1867 1000 400 32 0 6398169
1923 950 400 64 0 9334448
1979 950 400 32 0 9092071
2035 900 400 64 0 4790865
2035 950 400 64 0 7872885
2091 900 400 128 0 5337003
2147 900 400 128 0 6079479
2203 900 400 64 0 4571104
2259 900 400 128 0 5700897
2315 900 400 128 0 1757800
2371 900 400 128 0 1678134
2400 900 400 128 0 6902189
1307 800 400 16 1 19368372
1307 800 400 32 1 52898242
1307 850 450 16 1 12975765
1307 900 450 8 1 4522818
1307 900 450 16 1 21643644
1307 900 500 8 1 36093477
1307 950 500 4 1 72783805
1307 1050 600 1 1 124510934
2560 950 350 192 0 2897659
2640 1000 350 192 0 3680908
2720 1000 350 192 0 263195
2800 1000 350 192 0 106741
R 255 280 1219 1562 10 9 426540777 26690304 22847542
1779 950 400 32 0 2697142
1835 900 400 32 0 7313807
1891 950 400 64 0 8580994
1947 950 400 64 0 10152630
2003 900 400 64 0 3844485
2003 950 400 64 0 3681814
2059 900 400 64 0 1489950
2115 900 400 64 0 5463054
2171 900 400 64 0 1155888
2171 900 400 128 0 6378782
2227 900 400 64 0 2947694
2227 900 400 128 0 3328549
2283 900 400 128 0 2870621
2339 900 400 128 0 3007996
2395 900 400 128 0 601664
2400 950 400 128 0 6984446
1219 800 400 16 1 33914261
1219 850 450 8 1 17172079
1219 850 450 16 1 28165259
1219 900 500 8 1 32955836
1219 950 550 4 1 80796712
1499 850 400 32 1 8849400
1555 900 400 32 1 32532912
1219 1050 600 1 1 161249853
2560 950 350 192 0 2148116
2640 1000 350 192 0 2349425
2720 1000 350 192 0 2793690
2800 1000 350 192 0 164612
2880 1000 350 192 0 1873
R 280 305 1139 1517 10 9 379649813 26526737 23638353
1643 950 400 32 0 8674643
1699 950 400 32 0 5845302
1755 950 400 32 0 2247903
1811 900 400 32 0 5639794
1867 950 400 64 0 9569386
1923 950 400 64 0 7787456
1979 900 400 64 0 1079865
1979 950 400 64 0 6946288
2035 900 400 64 0 3505479
2091 900 400 64 0 3846362
2147 900 400 64 0 2938884
2147 900 400 128 0 5960764
2203 900 400 64 0 3172973
2203 900 400 128 0 2100081
2259 900 400 128 0 3565052
2315 900 400 128 0 3611157
2315 950 400 64 0 1
2371 900 400 128 0 1810129
2400 950 400 128 0 6766715
1139 800 400 16 1 17967523
1139 800 450 16 1 9439157
1139 850 450 8 1 24462065
1139 850 500 16 1 25198253
1139 900 500 4 1 21254805
1139 900 500 8 1 28352046
1139 950 550 4 1 57140946
1419 850 400 16 1 8726582
1475 850 400 32 1 16870359
1475 900 400 16 1 13100031
1475 900 400 32 1 4899237
1139 1050 600 1 1 211921989
2560 950 350 192 0 2738956
2640 1000 350 192 0 1833759
2720 1000 350 192 0 1901702
2800 1000 350 192 0 88558
R 305 330 1068 1472 10 9 344486727 29080869 21717298
1628 950 400 32 0 8656968
1684 950 400 32 0 5979462
1740 950 400 32 0 3388088
1796 900 400 32 0 8821672
1852 950 400 64 0 9399461
1908 900 400 64 0 370687
1908 950 400 32 0 3033245
1908 950 400 64 0 7337659
1964 900 400 64 0 5875500
1964 950 400 64 0 3274453
2020 900 400 64 0 1648185
2076 900 400 64 0 2465314
2132 900 400 64 0 2052103
2132 900 400 128 0 2994351
2188 900 400 64 0 3214723
2188 900 400 128 0 3512330
2244 900 400 64 0 853584
2244 900 400 128 0 2634635
2300 900 400 128 0 1981963
2300 950 400 64 0 887836
2356 900 400 128 0 4019043
2400 950 400 128 0 8042964
305 800 800 0 1 104989333
1068 750 400 16 1 15994369
1068 800 450 16 1 49427498
1068 850 500 8 1 55571433
1068 900 500 4 1 1997353
1068 900 550 4 1 99747489
1292 850 400 16 1 2664773
1404 850 400 32 1 4223104
1460 850 400 16 1 11748553
1460 850 400 32 1 5205933
1460 900 400 16 1 8801336
1460 900 400 32 1 2431317
1068 1050 600 1 1 124209900
2560 950 350 192 0 2287711
2640 1000 350 192 0 1759332
2720 1000 350 192 0 1177117
2800 1000 350 192 0 132273
R 330 355 1001 1430 10 9 316600520 28919286 21487256
1561 900 400 32 0 14717660
1617 900 400 32 0 8399396
1673 950 400 32 0 3093912
1729 950 400 32 0 3624671
1785 900 400 32 0 7125662
1841 950 400 64 0 11255021
1897 900 400 64 0 2781304
1897 950 400 32 0 3042635
1897 950 400 64 0 4844344
1953 900 400 64 0 4551963
1953 950 400 32 0 1365737
2009 900 400 64 0 2850004
2065 900 400 64 0 3086751
2121 900 400 64 0 2184416
2121 900 400 128 0 4557407
2177 900 400 64 0 3064930
2177 900 400 128 0 2785765
2233 900 400 64 0 1067915
2233 900 400 128 0 2149472
2289 900 400 128 0 4019510
2289 950 400 64 0 354645
2345 900 400 128 0 4022270
2400 950 400 128 0 6292845
330 800 800 0 1 58596415
330 850 850 0 1 69551904
1001 750 400 16 1 12101321
1001 800 450 8 1 20332043
1001 800 450 16 1 15486967
1001 800 500 16 1 28210631
1001 850 500 8 1 38356254
1001 900 550 4 1 104951593
1169 800 450 16 1 4512105
1225 850 450 16 1 5339545
1281 850 400 16 1 8112232
1393 850 400 16 1 17170888
1393 850 400 32 1 4835433
1001 950 600 1 1 126927383
2560 950 350 192 0 1684785
2640 1000 350 192 0 1985879
2720 1000 350 192 0 1634715
2800 1000 350 192 0 337090
2880 1000 350 192 0 12825
R 355 380 940 1388 10 9 290605759 26665893 22513355
1556 900 400 32 0 14668433
1612 850 400 32 0 2156686
1612 900 400 32 0 5698815
1668 900 400 32 0 2847747
1668 900 400 64 0 5001289
1724 900 400 32 0 4258658
1724 900 400 64 0 1515602
1780 900 400 64 0 10807854
1836 900 400 32 0 2513882
1836 900 400 64 0 3043952
1892 900 400 64 0 2035643
1892 950 400 32 0 3621130
1948 900 400 64 0 3883855
1948 950 400 64 0 2254569
2004 900 400 64 0 2711006
2060 900 400 64 0 2532083
2060 950 400 64 0 1303381
2116 900 400 64 0 2152241
2116 900 400 128 0 4311513
2172 900 400 64 0 1912985
2172 900 400 128 0 1332240
2228 900 400 64 0 2721141
2228 900 400 128 0 506963
2228 950 400 128 0 115613
2284 900 400 128 0 1815159
2284 950 400 128 0 2156707
2340 900 400 128 0 3937371
2340 950 400 128 0 338957
2400 950 400 128 0 8077103
355 800 800 0 1 49129510
355 850 850 0 1 101994309
940 750 450 16 1 12813729
940 800 450 8 1 14585035
940 800 500 8 1 15483924
940 800 500 16 1 38054996
940 850 500 4 1 27380115
940 850 550 8 1 32724055
940 900 550 2 1 46457842
940 900 550 4 1 32996307
940 950 600 1 1 21012806
940 950 600 2 1 7897565
940 1000 650 1 1 91093754
1164 850 450 16 1 6371106
1220 800 400 16 1 6252601
1220 850 450 16 1 13580193
1276 850 400 16 1 2420399
1276 850 450 32 1 11192981
1388 850 400 16 1 14471079
1388 850 450 32 1 891926
2560 950 350 192 0 2319671
2640 1000 350 192 0 1914933
2720 1000 350 192 0 1375458
2800 1000 350 192 0 262935
2880 1000 350 192 0 62696
R 380 405 884 1348 6 7 265310321 22993112 23670216
1500 900 450 32 0 8117577
1556 900 400 32 0 9821601
1556 950 450 32 0 4308258
1612 850 400 32 0 5539792
1612 900 400 32 0 2643491
1668 900 400 64 0 2348864
1724 900 400 32 0 4673817
1724 900 400 64 0 884057
1780 900 400 64 0 8895594
1836 900 400 64 0 7489255
1892 950 400 32 0 6293656
1948 950 400 32 0 553556
1948 950 400 64 0 3457577
2004 950 400 64 0 3363507
2060 950 400 64 0 4138933
2116 900 400 64 0 4647476
2116 900 400 128 0 1489995
2172 900 400 64 0 1792628
2172 900 400 128 0 1440209
2228 900 400 64 0 602049
2228 900 400 128 0 1433293
2228 950 400 128 0 2377957
2284 950 400 64 0 2311113
2284 950 400 128 0 781403
2340 900 400 128 0 2336510
2340 950 400 128 0 1870219
2400 950 400 128 0 9027461
380 800 800 0 1 9371709
380 850 850 0 1 168063455
884 750 500 16 1 42707831
884 800 500 8 1 37382431
884 850 550 4 1 56919200
884 850 550 8 1 30319339
884 900 550 2 1 45584112
884 1000 650 1 1 11123501
884 1000 700 1 1 78384855
1108 850 500 16 1 14173283
1164 850 500 16 1 10798979
1220 800 400 16 1 11348953
1220 850 450 16 1 9833474
1276 850 400 16 1 1907790
1276 850 450 32 1 15958369
1332 850 400 16 1 4624246
884 950 600 1 1 28861223
2560 950 350 192 0 2539259
2640 1000 350 192 0 2375334
2720 1000 350 192 0 1346735
2800 1000 350 192 0 536162
2880 1000 350 192 0 176292
R 405 430 831 1309 6 7 242057083 23296199 23058109
1447 900 450 32 0 7671792
1503 900 450 32 0 13487159
1559 900 400 32 0 10627997
1559 950 450 32 0 3130846
1615 850 400 32 0 7614747
1615 900 400 32 0 4664839
1671 900 400 64 0 4812214
1727 900 400 32 0 4872075
1783 900 400 32 0 1969806
1839 900 400 64 0 8944486
1895 900 400 64 0 3901291
1895 950 400 64 0 4885233
1951 950 400 32 0 2538952
2007 900 400 64 0 2179154
2007 950 400 64 0 2114246
2063 900 400 64 0 2090908
2063 950 400 64 0 1857480
2119 900 400 64 0 2545665
2119 900 400 128 0 4758674
2175 900 400 64 0 1820636
2175 900 400 128 0 564468
2231 900 400 64 0 2115849
2287 950 400 64 0 352055
2287 950 400 128 0 2846789
2343 900 400 128 0 2680197
2343 950 400 128 0 1700500
2400 950 400 128 0 8656188
405 850 850 0 1 73154644
405 900 900 0 1 116372466
831 750 450 8 1 37595089
831 800 500 8 1 11765649
831 800 550 8 1 38654019
831 850 550 4 1 61011570
831 900 550 2 1 24642169
831 900 600 2 1 22966645
831 950 600 1 1 32520251
831 950 650 1 1 94576291
1111 850 500 16 1 3160728
1167 850 500 16 1 26312232
1223 850 450 16 1 32296970
1279 850 450 16 1 13495386
2560 950 350 192 0 2297392
2640 1000 350 192 0 2419506
2720 1000 350 192 0 1669402
2800 1000 350 192 0 223976
R 430 455 782 1272 6 7 223417516 22686469 23402813
1398 900 450 32 0 3511603
1454 900 450 32 0 8435049
1510 900 450 32 0 12531835
1566 850 400 32 0 2096211
1566 900 400 32 0 1731140
1566 900 450 32 0 9453348
1622 850 400 32 0 8287191
1622 900 400 32 0 2979846
1678 900 400 64 0 3217331
1734 900 400 64 0 5753885
1790 900 400 64 0 2770488
1846 950 400 32 0 4146330
1846 950 400 64 0 3603900
1902 950 400 32 0 478869
1902 950 400 64 0 6535639
1958 950 400 32 0 2946682
2014 950 400 64 0 4176692
2070 900 400 64 0 1947530
2070 950 400 64 0 3448640
2126 900 400 64 0 2328212
2126 900 400 128 0 1341107
2182 900 400 64 0 1511703
2182 900 400 128 0 1264412
2238 950 400 128 0 3323410
2294 950 400 64 0 2854733
2350 900 400 128 0 893828
2350 950 400 128 0 2853664
2400 950 400 128 0 9704578
430 850 850 0 1 63564597
430 900 900 0 1 137446318
782 750 500 8 1 41798734
782 800 550 8 1 47508744
782 850 550 4 1 64724545
782 900 600 1 1 20090110
782 900 600 2 1 43953003
782 950 650 1 1 106799600
1118 850 500 16 1 13375277
1174 850 500 16 1 24895512
1230 850 450 16 1 26755056
1230 850 450 32 1 4379353
1230 900 500 16 1 13222686
2560 950 350 192 0 2572160
2640 1000 350 192 0 2233423
2720 1000 350 192 0 1674450
2800 1000 350 192 0 262248
2880 1000 350 192 0 59551
R 455 480 737 1235 6 7 201570746 18921814 24250147
1297 850 450 32 0 4595298
1353 900 450 32 0 1684105
1409 900 450 32 0 4382391
1465 900 450 32 0 7670606
1521 900 450 32 0 12806861
1577 850 400 32 0 7251031
1577 900 400 32 0 7130327
1633 900 400 32 0 2028746
1689 900 400 32 0 1734980
1745 900 400 64 0 5306856
1801 900 400 64 0 9190840
1857 900 400 64 0 1763626
1857 950 400 32 0 5151163
1913 950 400 32 0 3539710
1913 950 400 64 0 1080251
1969 950 400 64 0 3674476
2025 950 400 64 0 3999960
2081 900 400 64 0 1961567
2081 950 400 64 0 3555617
2137 900 400 64 0 2141073
2137 900 400 128 0 2134945
2193 900 400 64 0 1597735
2193 900 400 128 0 1393416
2193 950 400 128 0 1692072
2249 900 400 128 0 2153531
2249 950 400 64 0 409472
2249 950 400 128 0 884233
2305 900 400 128 0 447717
2305 950 400 64 0 1883672
2361 900 400 128 0 1729638
2361 950 400 128 0 1015592
2400 950 400 128 0 8006953
455 850 850 0 1 47219110
455 900 900 0 1 178951966
737 750 500 8 1 32692396
737 800 550 4 1 62248623
737 800 550 8 1 36389962
737 850 550 2 1 23461284
737 850 600 2 1 24257146
737 900 600 1 1 19902805
737 900 650 1 1 11134976
737 950 700 1 1 94120113
1073 850 500 8 1 13892502
1129 850 500 16 1 22157461
1185 800 450 16 1 19724160
1185 800 450 32 1 6252492
1185 850 500 16 1 25764231
1185 900 500 8 1 13934923
2560 950 350 192 0 3482350
2640 1000 350 192 0 2737618
2720 1000 350 192 0 1493968
2800 1000 350 192 0 319626
2880 1000 350 192 0 71150
R 480 505 695 1200 6 7 176210437 15769953 24935085
1311 850 450 32 0 3058061
1423 900 450 32 0 4454394
1479 900 450 32 0 8129036
1535 850 400 32 0 5082356
1535 900 450 32 0 8338210
1591 900 400 32 0 3395340
1647 900 400 32 0 527904
1703 900 400 32 0 3502628
1759 900 400 32 0 6444933
1815 900 400 64 0 9491190
1871 950 400 32 0 5238677
1871 950 400 64 0 2490198
1927 950 400 32 0 990921
1927 950 400 64 0 2259274
1983 950 400 64 0 3845766
2039 900 400 64 0 86062
2039 950 400 64 0 4546818
2095 900 400 64 0 2010500
2095 950 400 64 0 2647903
2151 900 400 64 0 1760933
2151 900 400 128 0 4363650
2207 900 400 64 0 2956951
2207 950 400 128 0 413175
2263 950 400 64 0 729033
2263 950 400 128 0 1951315
2319 900 400 128 0 1421220
2319 950 400 64 0 18236
2319 950 400 128 0 1874651
2375 950 400 128 0 2330602
2400 950 400 128 0 5325719
480 850 850 0 1 44772651
480 850 650 1 1 23518601
480 850 700 1 1 78925955
480 900 900 0 1 89121689
480 950 950 0 1 114995913
695 750 550 8 1 55146199
695 800 550 4 1 64203051
695 850 600 2 1 44270441
695 900 600 1 1 18786927
695 900 650 1 1 9585390
1031 900 550 8 1 17959084
1087 850 500 8 1 18090832
1143 850 550 16 1 16872705
1143 900 500 8 1 6442445
1199 800 450 16 1 14439871
1199 800 450 32 1 17941840
1199 850 500 16 1 20248090
1199 900 550 16 1 16251285
2480 950 350 192 0 2684398
2560 950 350 192 0 3740905
2640 1000 350 192 0 2675842
2720 1000 350 192 0 1190484
2800 1000 350 192 0 453235
2880 1000 350 192 0 31066
R 505 530 655 1166 6 7 161540086 14102142 25293108
1271 850 450 32 0 22718264
1271 850 500 32 0 3625915
1439 900 450 32 0 6545518
1495 900 450 32 0 9048688
1551 850 400 32 0 6087469
1551 900 450 32 0 5668247
1607 900 400 32 0 2156355
1719 900 400 32 0 5554434
1775 900 400 64 0 9017356
1831 900 400 64 0 2566119
1831 950 400 32 0 3301213
1831 950 400 64 0 3441424
1887 950 400 32 0 3715762
1943 950 400 32 0 1086141
1943 950 400 64 0 2290549
1999 950 400 64 0 4452107
2055 950 400 64 0 4126393
2111 900 400 64 0 2026796
2111 900 400 128 0 301375
2111 950 400 64 0 2422430
2167 900 400 64 0 1749965
2167 900 400 128 0 4626762
2223 900 400 64 0 1990598
2223 900 400 128 0 865145
2279 950 400 64 0 1286147
2279 950 400 128 0 1113097
2335 900 400 128 0 1923978
2335 950 400 128 0 1884330
2391 900 400 128 0 474692
2400 950 400 128 0 5942818
505 800 600 1 1 7280692
505 850 850 0 1 22176690
505 850 650 1 1 25605161
505 850 700 1 1 78833756
505 900 900 0 1 95114305
505 950 950 0 1 141709664
655 750 550 8 1 56236124
655 800 550 4 1 35558322
655 800 600 4 1 28562495
655 850 600 2 1 44387653
1047 900 600 8 1 17555685
1103 850 550 16 1 18139279
1103 900 550 8 1 5951748
1159 800 450 16 1 16735485
1159 850 500 16 1 22919623
1159 850 550 16 1 5894457
1159 900 550 8 1 21507541
655 850 600 1 1 19879034
1405 950 500 8 0 881457
2480 950 350 192 0 2785643
2560 950 350 192 0 3880073
2640 1000 350 192 0 2706184
2720 1000 350 192 0 1229509
2800 1000 350 192 0 391144
2880 1000 350 192 0 82885
R 530 546 630 1144 6 7 134174240 10741123 25876792
1230 850 450 16 0 882748
1230 850 500 16 0 12048729
1230 850 500 32 0 1572026
1290 850 450 16 0 16124301
1290 850 500 32 0 12730273
1410 900 450 32 0 5624933
1470 900 450 32 0 10070005
1530 850 400 32 0 3330437
1530 900 450 32 0 11781798
1590 850 400 32 0 6531722
1590 900 400 32 0 1107350
1710 900 400 32 0 5674042
1770 900 400 64 0 8373701
1830 900 400 32 0 1927936
1830 900 400 64 0 6482120
1830 950 400 32 0 901914
1890 950 400 32 0 1577462
1950 950 400 32 0 2296438
2010 950 400 64 0 3404423
2070 950 400 64 0 3817283
2130 900 400 64 0 1953394
2130 900 400 128 0 1758730
2130 950 400 64 0 5545487
2190 900 400 64 0 3482812
2190 900 400 128 0 466626
2190 950 400 128 0 2898983
2250 900 400 128 0 1220160
2250 950 400 64 0 13673
2250 950 400 128 0 1810443
2310 900 400 128 0 2835242
2310 950 400 128 0 946926
2370 900 400 128 0 2157479
2400 950 400 128 0 3645696
530 750 550 4 1 61705196
530 750 600 4 1 27563353
530 800 600 2 1 44639046
530 850 600 1 1 10716938
530 850 650 1 1 22776115
530 850 700 1 1 108936748
530 900 900 0 1 134873381
530 950 950 0 1 137161750
1050 900 600 8 1 21520262
1110 850 500 16 1 5480356
1110 850 550 16 1 32965238
1110 900 550 8 1 62292665
2480 950 350 192 0 2957864
2560 950 350 192 0 3783277
2640 1000 350 192 0 3572906
2720 1000 350 192 0 1654406
2800 1000 350 192 0 501697
2880 1000 350 192 0 61381
R 546 562 607 1123 5 7 127705284 10436584 25999724
1267 850 450 16 0 31774528
1267 850 500 32 0 23262349
1327 850 450 32 0 4017041
1447 900 500 32 0 7504903
1507 900 450 32 0 8347560
1567 850 400 32 0 7247598
1567 900 450 32 0 4648792
1627 900 400 32 0 1080909
1687 900 400 32 0 4318213
1747 900 400 32 0 3147452
1807 900 400 64 0 10059118
1867 900 400 64 0 3263720
1867 950 400 32 0 2665277
1927 950 400 32 0 2254137
1987 950 400 32 0 1080389
1987 950 400 64 0 2177046
2047 950 400 64 0 3091595
2047 1000 400 32 0 591841
2107 900 400 64 0 982029
2107 950 400 64 0 5230927
2107 1000 400 64 0 965454
2167 900 400 64 0 2174536
2167 900 400 128 0 2626193
2167 950 400 64 0 925032
2167 950 400 128 0 3381570
2227 900 400 64 0 725333
2227 900 400 128 0 2325044
2287 900 400 128 0 1941137
2287 950 400 64 0 1266110
2347 900 400 128 0 4008863
2400 950 400 128 0 3366892
546 750 550 4 1 81620352
546 800 600 2 1 46744307
546 850 600 1 1 17928627
546 850 650 1 1 20567113
546 850 700 1 1 88768632
546 900 900 0 1 130909895
546 950 950 0 1 168249436
1027 900 600 8 1 23931435
1087 850 550 16 1 35699729
1087 900 550 8 1 57527425
2480 950 350 192 0 3252117
2560 950 350 192 0 4227719
2640 1000 350 192 0 2973911
2720 1000 350 192 0 1517548
2800 1000 350 192 0 414886
2880 1000 350 192 0 23713
R 562 570 596 1113 6 7 119521381 10021650 26197591
1256 850 450 16 0 10759710
1256 850 500 16 0 9729803
1256 850 500 32 0 21696940
1256 900 500 16 0 21192205
1316 850 450 32 0 9571516
1436 900 500 32 0 4754665
1496 900 450 32 0 6946312
1556 850 400 32 0 4413694
1556 900 450 32 0 7604417
1616 900 450 32 0 3400446
1676 900 400 32 0 1336809
1736 900 400 32 0 4132076
1736 900 400 64 0 475510
1796 900 400 32 0 1360612
1796 900 400 64 0 9145974
1856 900 400 64 0 4491294
1856 950 400 32 0 2474966
1916 950 400 32 0 1962897
1976 950 400 32 0 2400450
2036 950 400 64 0 3753685
2096 950 400 64 0 6827419
2156 900 400 64 0 2374912
2156 900 400 128 0 5242223
2156 950 400 64 0 1723967
2216 900 400 64 0 1066508
2216 900 400 128 0 2629396
2276 900 400 128 0 1069588
2276 950 400 64 0 1536612
2336 900 400 128 0 4184948
2396 900 400 128 0 385416
2400 950 400 128 0 3459638
562 750 550 4 1 51920124
562 800 600 2 1 42136004
562 800 600 4 1 30960986
562 850 600 1 1 18621284
562 850 650 1 1 12988041
562 850 700 1 1 18868934
562 900 900 0 1 112172829
562 900 700 1 1 65842352
562 950 950 0 1 206347006
1076 850 550 8 1 19452283
1076 850 550 16 1 23554150
1076 900 550 8 1 8289114
1076 900 600 8 1 30572490
1016 850 500 8 0 26696236
2480 950 350 192 0 3373638
2560 950 350 192 0 4470769
2640 1000 350 192 0 2916084
2720 1000 350 192 0 1489512
2800 1000 350 192 0 387343
2880 1000 350 192 0 45619
R 570 578 585 1103 6 7 116718102 7025537 26756789
1245 850 450 16 0 12973197
1245 850 500 16 0 10128190
1245 900 550 16 0 34989332
1305 850 500 32 0 27468578
1425 900 500 32 0 3283259
1485 900 500 32 0 6674038
1545 900 450 32 0 11748662
1605 850 400 32 0 4228438
1605 900 450 32 0 2523749
1725 900 400 32 0 5069070
1785 900 400 32 0 527972
1785 900 400 64 0 9696025
1845 900 400 64 0 4519896
1845 950 400 32 0 3770157
1905 950 400 32 0 1711506
1965 950 400 32 0 2240285
2025 950 400 64 0 3569216
2085 950 400 64 0 5629231
2145 900 400 64 0 1861773
2145 900 400 128 0 4815800
2145 950 400 64 0 3235276
2205 900 400 64 0 1839714
2205 900 400 128 0 2341669
2265 900 400 128 0 970333
2265 950 400 64 0 1471148
2325 900 400 128 0 2623911
2325 950 400 128 0 1006024
2385 900 400 128 0 1409667
2400 900 400 128 0 4882808
570 750 550 4 1 53062399
570 800 600 2 1 40082369
570 800 600 4 1 30259312
570 850 600 1 1 20144152
570 850 650 1 1 14114871
570 900 900 0 1 98328909
570 900 700 1 1 84833925
570 950 950 0 1 227557694
1065 850 550 8 1 21147044
1065 850 550 16 1 8280451
1065 900 550 8 1 8076336
1065 900 600 8 1 41482419
1005 850 500 8 0 11261696
2480 950 350 192 0 2937543
2560 950 350 192 0 4153837
2640 1000 350 192 0 3229305
2720 1000 350 192 0 1646541
2800 1000 350 192 0 569257
2880 1000 350 192 0 72612
R 578 586 578 1092 6 7 114252682 7158726 26743751
1238 850 500 16 0 10096172
1238 850 500 32 0 6111685
1238 900 550 16 0 42179133
1298 850 450 16 0 16603731
1298 850 500 32 0 14978427
1418 900 500 32 0 2987078
1478 900 500 32 0 6964246
1538 900 450 32 0 11205678
1598 850 400 32 0 4215220
1598 900 450 32 0 4615668
1718 900 400 32 0 3685531
1718 900 400 64 0 2637838
1778 900 400 32 0 2488391
1778 900 400 64 0 6119797
1838 900 400 64 0 6800591
1838 950 400 32 0 2505418
1898 950 400 32 0 2232615
1958 950 400 32 0 2215024
2018 950 400 64 0 3398253
2078 950 400 64 0 3933934
2138 900 400 64 0 1934287
2138 900 400 128 0 3375039
2138 950 400 64 0 4249453
2198 900 400 64 0 2940956
2198 950 400 128 0 1379158
2258 900 400 128 0 403027
2258 950 400 64 0 391266
2258 950 400 128 0 2005570
2318 900 400 128 0 2087344
2318 950 400 128 0 1676389
2378 900 400 128 0 1745351
2400 900 400 128 0 5562486
578 750 550 4 1 48961746
578 800 600 2 1 40942601
578 800 600 4 1 33786813
578 850 600 1 1 19781587
578 850 650 1 1 14716727
578 900 900 0 1 52691163
578 900 700 1 1 84892917
578 950 950 0 1 278585613
1058 850 550 8 1 21849187
1058 900 550 8 1 3451103
1058 900 600 8 1 53925951
998 850 500 8 0 1269211
2480 950 350 192 0 3547871
2560 950 350 192 0 3242334
2640 1000 350 192 0 2913589
2720 1000 350 192 0 1839377
2800 1000 350 192 0 546264
2880 1000 350 192 0 126060
R 586 594 586 1082 6 7 111960720 5970760 27389303
1246 850 500 16 0 22435734
1246 900 550 16 0 35860786
1306 850 500 32 0 29800570
1426 900 500 32 0 2788930
1486 900 500 32 0 6965528
1546 900 450 32 0 11539685
1606 850 400 32 0 4770866
1606 900 450 32 0 2860023
1726 900 400 32 0 5260806
1786 900 400 64 0 8504800
1846 900 400 64 0 4215613
1846 950 400 32 0 2880484
1846 950 400 64 0 1417298
1906 950 400 32 0 2072625
1966 950 400 32 0 2146308
2026 950 400 64 0 3477536
2086 950 400 64 0 6439846
2146 900 400 64 0 2170545
2146 900 400 128 0 4993800
2146 950 400 64 0 2871930
2206 900 400 64 0 2139060
2206 900 400 128 0 1808516
2266 900 400 128 0 1253429
2266 950 400 64 0 932362
2266 950 400 128 0 517494
2326 900 400 128 0 2607448
2326 950 400 128 0 789757
2386 900 400 128 0 1338913
2400 900 400 128 0 4725546
586 750 550 4 1 48367879
586 800 600 2 1 40195339
586 800 600 4 1 34838635
586 850 600 1 1 1
586 850 650 1 1 10776791
586 900 900 0 1 70846381
586 900 700 1 1 92197633
586 950 950 0 1 259153265
1066 850 550 8 1 22296882
1066 850 550 16 1 5155706
1066 900 550 8 1 7110548
1066 900 600 8 1 45433553
586 850 600 1 1 17612706
1006 850 500 8 0 6989855
2480 950 350 192 0 2724027
2560 950 350 192 0 4821299
2640 1000 350 192 0 3324429
2720 1000 350 192 0 1536490
2800 1000 350 192 0 590159
2880 1000 350 192 0 71426
R 594 602 594 1073 6 7 107923517 9615417 26697924
1210 900 550 16 0 34926943
1266 850 500 16 0 22682259
1266 850 500 32 0 22908078
1266 900 500 16 0 10208627
1322 850 500 32 0 5710449
1434 900 500 32 0 2829093
1490 900 500 32 0 5483440
1546 900 450 32 0 7372216
1546 900 500 32 0 2370438
1602 850 400 32 0 3259503
1602 900 450 32 0 5089853
1714 900 400 32 0 3268099
1714 900 400 64 0 3495771
1770 900 400 64 0 6881434
1826 900 400 64 0 3983617
1826 950 400 32 0 3715462
1882 950 400 32 0 4359098
1938 950 400 32 0 374823
1938 950 400 64 0 4220261
1994 950 400 64 0 4431037
2050 950 400 64 0 2491699
2106 950 400 64 0 4540732
2162 900 400 64 0 2948778
2162 900 400 128 0 2324431
2162 950 400 128 0 969700
2218 900 400 64 0 351234
2218 950 400 128 0 2470238
2274 950 400 64 0 2212276
2330 900 400 128 0 114204
2330 950 400 64 0 147160
2330 950 400 128 0 2881544
2386 900 400 128 0 991721
2400 950 400 128 0 6397585
594 750 550 4 1 30639309
594 750 600 8 1 55724041
594 800 600 2 1 40458091
594 800 600 4 1 33524578
594 850 600 1 1 21420014
594 850 650 1 1 9534778
594 900 900 0 1 88078332
594 900 700 1 1 85472536
594 950 950 0 1 132914555
594 1000 1000 0 1 98559011
1042 850 550 8 1 27677444
1042 900 600 8 1 22676902
2480 950 350 192 0 3604518
2560 950 350 192 0 3604025
2640 1000 350 192 0 2710575
2720 1000 350 192 0 1530603
2800 1000 350 192 0 539819
2880 1000 350 192 0 131858
2960 1000 350 192 0 17194
R 602 610 602 1063 6 7 104784920 7978385 26869988
1218 900 550 16 0 35735607
1274 850 500 16 0 27938366
1274 850 500 32 0 26731819
1330 850 500 32 0 1722871
1442 900 500 32 0 4965350
1498 900 500 32 0 7412136
1554 900 450 32 0 4605568
1554 900 500 32 0 5044330
1610 850 400 32 0 3524219
1610 900 450 32 0 3977154
1722 900 400 32 0 5606433
1778 900 400 64 0 4952804
1834 900 400 64 0 3798614
1834 950 400 32 0 919162
1834 950 400 64 0 4147337
1890 950 400 32 0 2644658
1890 950 400 64 0 2153761
1946 950 400 32 0 3390783
2002 950 400 64 0 4618486
2058 950 400 64 0 4222351
2114 900 400 64 0 1862427
2114 950 400 64 0 3347590
2170 900 400 64 0 2318129
2170 900 400 128 0 577542
2170 950 400 128 0 2864357
2226 950 400 128 0 2753035
2282 950 400 64 0 1527893
2282 950 400 128 0 699203
2338 900 400 128 0 832209
2338 950 400 128 0 2412785
2394 900 400 128 0 447723
2400 950 400 128 0 5417167
602 750 550 4 1 29537910
602 750 600 8 1 56951739
602 800 600 2 1 42987891
602 800 600 4 1 35210670
602 850 650 1 1 10334715
602 900 900 0 1 57944777
602 900 700 1 1 85577212
602 950 950 0 1 160142259
602 1000 1000 0 1 94880435
1050 850 550 8 1 28200977
1050 900 600 8 1 21393959
602 850 600 1 1 18379521
2480 950 350 192 0 4226254
2560 950 350 192 0 3959343
2640 1000 350 192 0 2974345
2720 1000 350 192 0 1665935
2800 1000 350 192 0 505370
2880 1000 350 192 0 135523
T 448 452 1158 2369 5 7 451760724 20585604 24196341
1105 900 550 8 0 66283901
1345 850 450 32 0 4373144
1405 850 400 32 0 10519380
1585 850 400 32 0 6484031
1645 900 400 32 0 4973707
1705 900 400 32 0 6665124
1765 900 400 32 0 2566846
1765 900 400 64 0 5923231
1825 900 400 64 0 8082136
1885 900 400 64 0 2671499
1885 950 400 32 0 3809051
1945 950 400 32 0 3907590
2005 950 400 64 0 2403579
2065 950 400 64 0 5222640
2125 900 400 64 0 2030068
2125 900 400 128 0 3371965
2125 950 400 64 0 2098082
2185 900 400 64 0 2543919
2245 900 400 64 0 2097727
2245 950 400 128 0 2108432
2305 900 400 128 0 3021387
2305 950 400 128 0 2714829
2365 900 400 128 0 3719550
2400 950 400 128 0 5618146
448 750 550 2 3 39389202
448 800 600 1 3 15103284
448 800 650 1 3 36658709
448 850 850 0 3 15250007
448 900 900 0 3 32515014
1158 950 600 4 0 63341826
2560 950 350 192 0 3656223
2640 1000 350 192 0 2224476
2720 1000 350 192 0 1043622
2800 1000 350 192 0 474832
2880 1000 350 192 0 17539
1158 800 450 16 0 36546667
1158 800 450 32 0 32744467
1158 900 450 16 0 45170618
1302 800 450 32 0 1903023
1374 900 450 32 0 4600110
1446 900 450 32 0 2323064
T 452 456 1150 2353 6 7 437112759 22434093 20375159
1101 900 550 8 0 114928022
1281 900 550 16 0 12200742
1341 900 500 16 0 20353647
1401 900 450 16 0 30493020
1461 850 400 32 0 19300872
1581 900 400 32 0 13991831
1641 900 400 32 0 8516531
1701 900 400 32 0 8217642
1761 900 400 64 0 7442806
1821 900 400 64 0 6551535
1881 900 400 64 0 1998149
1881 950 400 32 0 1970007
1881 950 400 64 0 1798731
1941 950 400 32 0 2389075
2001 950 400 64 0 3834438
2061 950 400 64 0 5746491
2121 900 400 64 0 3747079
2121 900 400 128 0 5890957
2121 950 400 64 0 2171778
2181 900 400 64 0 1534060
2241 900 400 128 0 631319
2241 950 400 128 0 2122266
2301 900 400 128 0 1338848
2301 950 400 128 0 1643312
2361 900 400 128 0 1563527
2361 950 400 128 0 778519
2400 950 400 128 0 7615054
452 750 550 2 3 43126407
452 800 600 1 3 24340829
452 800 650 1 3 26098397
452 850 850 0 3 16270307
452 900 900 0 3 31512411
1150 950 600 4 0 80804366
2560 950 350 192 0 2835092
2640 1000 350 192 0 2696500
2720 1000 350 192 0 2207431
2800 1000 350 192 0 366012
T 456 460 1141 2337 6 7 431870840 22926359 20426033
1097 900 550 8 0 116860085
1277 900 550 16 0 10641561
1337 900 500 16 0 20843152
1397 900 450 16 0 32562242
1457 850 400 32 0 18040031
1577 900 400 32 0 14888226
1637 900 400 32 0 8833726
1697 900 400 32 0 6697617
1757 900 400 32 0 981474
1757 900 400 64 0 7714025
1817 900 400 64 0 6664583
1877 900 400 64 0 810568
1877 950 400 32 0 130666
1877 950 400 64 0 4221964
1937 950 400 32 0 3034624
1997 950 400 64 0 4499477
2057 950 400 64 0 5504162
2117 900 400 64 0 2850097
2117 900 400 128 0 5606559
2117 950 400 64 0 2598194
2177 900 400 64 0 1122432
2177 900 400 128 0 497927
2237 900 400 64 0 1945299
2297 950 400 128 0 2881644
2357 900 400 128 0 335193
2357 950 400 128 0 1785951
2400 950 400 128 0 9230795
456 750 550 2 3 39082758
456 800 600 1 3 15114965
456 800 650 1 3 38642115
456 850 850 0 3 14542973
456 900 900 0 3 35191409
1141 950 600 4 0 81588508
2560 950 350 192 0 2458506
2640 1000 350 192 0 2899271
2720 1000 350 192 0 2077719
2800 1000 350 192 0 327448
2880 1000 350 192 0 18846
T 460 466 1129 2313 6 7 426188124 22878926 20694936
1091 900 550 8 0 109427309
1271 900 550 16 0 11054510
1331 900 500 16 0 22275122
1391 900 450 16 0 31216613
1451 850 400 32 0 18693733
1571 900 400 32 0 14537509
1631 900 400 32 0 8656311
1691 900 400 32 0 8123416
1751 900 400 64 0 8592584
1811 900 400 64 0 6142108
1871 900 400 64 0 2989857
1871 950 400 32 0 2629326
1931 950 400 32 0 2765655
1991 950 400 64 0 4009061
2051 950 400 64 0 5388227
2111 900 400 64 0 3401903
2111 900 400 128 0 5498245
2111 950 400 64 0 2158186
2171 900 400 64 0 1148748
2171 900 400 128 0 1699606
2231 900 400 64 0 1395446
2231 900 400 128 0 932503
2291 900 400 128 0 1323163
2291 950 400 128 0 1680245
2351 900 400 128 0 2009180
2351 950 400 128 0 662558
2400 950 400 128 0 7796870
460 750 550 2 3 38878193
460 800 600 1 3 18324889
460 800 650 1 3 36305952
460 850 850 0 3 54550584
1129 950 600 4 0 87075081
2560 950 350 192 0 2528271
2640 1000 350 192 0 2960255
2720 1000 350 192 0 2059663
2800 1000 350 192 0 297151
T 466 472 1117 2290 6 7 417632303 22094715 21125605
1085 900 550 8 0 108193275
1145 900 550 8 0 1167660
1265 900 550 16 0 11524424
1325 900 500 16 0 22669311
1385 900 450 16 0 29853467
1445 850 400 32 0 18182956
1565 900 400 32 0 15679336
1625 900 400 32 0 9271142
1685 900 400 32 0 7738612
1745 900 400 64 0 10461452
1805 900 400 32 0 156455
1805 900 400 64 0 4958846
1865 900 400 64 0 5943819
1865 950 400 32 0 531057
1925 950 400 32 0 3365854
1985 950 400 32 0 1957114
2045 950 400 64 0 4940004
2105 900 400 64 0 2057105
2105 900 400 128 0 4495928
2105 950 400 64 0 4377201
2165 900 400 64 0 2110247
2165 900 400 128 0 1538464
2225 900 400 64 0 1917636
2285 950 400 64 0 363086
2285 950 400 128 0 2406668
2345 900 400 128 0 842624
2345 950 400 128 0 1945349
2400 950 400 128 0 8927961
466 750 550 2 3 38138195
466 800 600 1 3 19600116
466 800 650 1 3 37684576
466 850 850 0 3 20745670
466 900 900 0 3 35864999
1117 950 600 4 0 87871920
2560 950 350 192 0 2265539
2640 1000 350 192 0 3092716
2720 1000 350 192 0 2339059
2800 1000 350 192 0 453253
2880 1000 350 192 0 77493
T 472 478 1106 2268 5 7 406869597 18177879 24719576
1164 950 550 8 0 1169791
1332 850 450 16 0 3697979
1388 850 450 32 0 11466138
1444 850 400 32 0 725254
1556 850 400 32 0 6313856
1612 900 400 32 0 4179105
1668 900 400 32 0 2299793
1724 900 400 32 0 7940216
1780 900 400 64 0 8565161
1836 900 400 64 0 6350841
1836 950 400 32 0 1086376
1892 950 400 32 0 5049993
1948 950 400 64 0 2359705
2004 950 400 64 0 604388
2060 950 400 64 0 2762827
2116 950 400 64 0 3989335
2172 900 400 64 0 4300194
2228 900 400 64 0 4798402
2284 950 400 128 0 7221060
2340 900 400 128 0 8136514
2400 950 400 128 0 2296903
472 750 550 2 3 38353907
472 800 600 1 3 16557114
472 850 850 0 3 18146459
472 850 650 1 3 40487629
472 900 900 0 3 42915375
1106 950 600 4 0 84131018
1196 950 500 8 0 176803
2480 950 350 192 0 1815137
2560 950 350 192 0 3420562
2640 1000 350 192 0 1916011
2720 1000 350 192 0 1323430
2800 1000 350 192 0 792135
2880 1000 350 192 0 147419
1106 800 450 16 0 37227987
1106 800 450 32 0 28810351
1106 900 450 16 0 94194534
1250 800 450 32 0 6781051
1322 900 450 32 0 7375907
1394 900 450 32 0 5357241
T 478 484 1094 2247 5 7 396421143 16484118 25111418
1102 900 550 8 0 1101658
1158 950 550 8 0 939513
1270 900 550 16 0 3726405
1326 850 450 16 0 3745838
1326 850 450 32 0 12622476
1382 850 450 32 0 15702695
1382 900 450 16 0 2277894
1438 850 400 32 0 925050
1550 850 400 32 0 877627
1550 900 400 32 0 5445366
1606 900 400 32 0 5105005
1662 900 400 32 0 749543
1718 900 400 32 0 7873861
1774 900 400 32 0 493020
1774 900 400 64 0 9033586
1830 900 400 64 0 4320706
1830 950 400 32 0 1849978
1886 950 400 32 0 5090888
1942 950 400 64 0 2923931
1998 950 400 64 0 633953
2054 950 400 64 0 3037873
2110 950 400 64 0 4254566
2166 900 400 64 0 4688494
2222 900 400 64 0 4767851
2278 950 400 64 0 101914
2278 950 400 128 0 6557413
2334 900 400 128 0 8256396
2390 900 400 128 0 557057
2400 950 400 128 0 2450959
478 750 550 2 3 37664303
478 800 600 1 3 16027183
478 850 850 0 3 17919836
478 850 650 1 3 45173112
478 900 900 0 3 46111708
1094 950 600 4 0 83007679
1184 950 500 8 0 1046345
2480 950 350 192 0 1694473
2560 950 350 192 0 2961325
2640 1000 350 192 0 2830980
2720 1000 350 192 0 1446035
2800 1000 350 192 0 696267
2880 1000 350 192 0 170519
1094 800 450 16 0 31733385
1094 800 450 32 0 28282159
1094 900 450 16 0 92079885
1310 900 450 16 0 1968255
T 484 494 1075 2211 5 7 387298677 16219398 25147039
1092 900 550 8 0 1273315
1148 950 550 8 0 929734
1260 900 550 16 0 3117912
1316 850 450 16 0 11205850
1372 850 450 32 0 10414347
1372 900 450 32 0 9438165
1428 850 400 32 0 1574900
1540 850 400 32 0 6284666
1596 900 400 32 0 6281503
1708 900 400 32 0 7815856
1764 900 400 32 0 4804512
1764 900 400 64 0 3709166
1820 900 400 64 0 8569664
1876 900 400 64 0 3999896
1876 950 400 32 0 2087806
1932 950 400 32 0 1701797
1988 950 400 32 0 460741
2044 950 400 64 0 2620680
2100 950 400 64 0 4483114
2156 900 400 64 0 4075098
2212 900 400 64 0 4799470
2268 950 400 64 0 855536
2268 950 400 128 0 6470500
2324 900 400 128 0 7947464
2380 900 400 128 0 1203586
2400 950 400 128 0 2459212
484 750 550 2 3 32436885
484 750 550 4 3 30195881
484 800 600 1 3 14725149
484 850 850 0 3 17963551
484 850 650 1 3 48516023
484 900 900 0 3 51433852
1075 950 600 4 0 57850446
1165 950 500 8 0 1913754
2480 950 350 192 0 1805456
2560 950 350 192 0 2926942
2640 1000 350 192 0 2530049
2720 1000 350 192 0 1612254
2800 1000 350 192 0 849616
2880 1000 350 192 0 143472
2960 1000 350 192 0 378
1075 800 450 16 0 32793389
1075 800 450 32 0 23747257
1075 900 450 16 0 91054918
1291 900 450 32 0 5171153
1363 900 450 32 0 3741542
1435 900 450 32 0 528376
T 494 504 1057 2177 5 7 371191661 17966649 24810995
1139 950 600 8 0 3613727
1195 950 550 8 0 503237
1251 900 550 16 0 1445389
1307 850 450 16 0 10913750
1363 850 450 32 0 12939600
1363 900 500 32 0 6842043
1419 850 400 32 0 4395809
1587 900 400 32 0 7375764
1643 900 400 32 0 1159298
1699 900 400 32 0 8537876
1755 900 400 32 0 6697643
1811 900 400 64 0 7677171
1867 900 400 64 0 8410833
1923 950 400 32 0 1875379
1979 950 400 32 0 456598
2035 950 400 64 0 1595607
2091 950 400 64 0 4004120
2147 950 400 64 0 4822735
2203 900 400 64 0 4940017
2259 900 400 128 0 479054
2259 950 400 64 0 515040
2259 950 400 128 0 5609717
2315 900 400 128 0 6776687
2315 950 400 128 0 1673594
2371 900 400 128 0 2081706
2400 950 400 128 0 2242328
494 750 550 4 3 31452747
494 800 600 1 3 15884634
494 800 600 2 3 28718543
494 850 850 0 3 19220347
494 850 650 1 3 50438325
494 900 900 0 3 55697380
1057 950 600 4 0 54957999
2480 950 350 192 0 1651377
2560 950 350 192 0 2574686
2640 1000 350 192 0 2751711
2720 1000 350 192 0 1233511
2800 1000 350 192 0 506023
2880 1000 350 192 0 12863
1057 800 450 16 0 40477319
1057 800 450 32 0 20646243
1057 900 450 16 0 86688758
1129 800 450 32 0 686596
1273 900 450 16 0 3808045
1273 900 450 32 0 1131839
1345 900 450 32 0 7639145
1417 800 450 32 0 1699901
1417 900 450 32 0 523564
T 504 514 1040 2144 10 9 355920063 24219285 20721042
1130 900 550 8 0 15597279
1186 950 550 8 0 14592615
1242 900 550 16 0 24783804
1298 900 550 16 0 26812960
1354 900 450 16 0 3140469
1354 900 500 16 0 29051273
1410 850 400 32 0 33745956
1578 900 450 32 0 11599272
1634 900 400 32 0 3647726
1690 900 400 32 0 6561845
1746 900 400 32 0 4105476
1802 900 400 64 0 4424453
1858 900 400 64 0 8231921
1858 950 400 64 0 5192182
1914 950 400 32 0 4847803
1970 950 400 32 0 955454
2026 950 400 64 0 1447184
2082 950 400 64 0 3760760
2138 900 400 64 0 3338373
2138 950 400 64 0 2088557
2194 900 400 64 0 2917404
2250 950 400 128 0 4361127
2306 900 400 128 0 1248325
2306 950 400 128 0 3162435
2362 950 400 128 0 2494582
2400 950 400 128 0 7553255
504 750 550 4 3 63278674
504 800 600 1 3 10430971
504 800 600 2 3 42942249
504 850 850 0 3 3448229
504 850 650 1 3 46387101
504 900 900 0 3 79434186
1040 850 600 4 0 27296555
1040 950 600 4 0 76638277
1240 950 500 8 0 4518178
1350 950 500 8 0 4869153
2560 950 350 192 0 2652862
2640 1000 350 192 0 2576555
2720 1000 350 192 0 1464414
2800 1000 350 192 0 428783
2880 1000 350 192 0 11125
T 514 524 1021 2112 10 9 341578367 20724290 21722026
1120 900 550 8 0 16635669
1176 950 600 8 0 5748419
1232 900 550 16 0 26135936
1288 900 550 16 0 21355076
1344 850 450 16 0 1091439
1344 900 500 16 0 25276805
1400 850 450 32 0 32145000
1568 900 400 32 0 11970521
1624 900 400 32 0 3963667
1680 900 400 32 0 6757877
1736 900 400 32 0 5363140
1792 900 400 64 0 3196660
1848 900 400 64 0 14085384
1904 950 400 32 0 3573065
1904 950 400 64 0 2463130
1960 950 400 64 0 1162049
2016 950 400 64 0 1674798
2072 950 400 64 0 2945674
2128 900 400 64 0 1722622
2128 950 400 64 0 3692302
2184 900 400 64 0 1066769
2184 950 400 128 0 3667695
2240 950 400 64 0 1602441
2240 950 400 128 0 2083476
2296 950 400 64 0 1153159
2296 950 400 128 0 2170500
2352 900 400 128 0 1401419
2352 950 400 128 0 1574239
2400 950 400 128 0 8355643
514 750 550 4 3 91835530
514 800 600 1 3 12095974
514 800 600 2 3 49430482
514 850 650 1 3 46887560
514 900 900 0 3 86885328
1021 850 600 4 0 42174218
1021 950 600 4 0 19987631
1111 850 500 8 0 2605765
1221 950 500 8 0 9185715
1331 950 500 8 0 9335822
1441 950 500 8 0 6458432
2560 950 350 192 0 2745477
2640 1000 350 192 0 2595774
2720 1000 350 192 0 1911544
2800 1000 350 192 0 506688
2880 1000 350 192 0 3450
T 524 534 1005 2081 10 9 327789263 19960392 22867252
1167 950 600 8 0 7239328
1223 900 550 16 0 19558698
1279 900 550 16 0 19603842
1335 900 500 16 0 14267962
1335 900 500 32 0 3877953
1335 950 550 16 0 7867134
1391 900 450 16 0 14837764
1391 900 500 32 0 19441277
1559 900 400 32 0 12435285
1615 900 400 32 0 9894619
1671 900 400 32 0 8178591
1727 900 400 32 0 4966306
1783 900 400 64 0 3948426
1839 950 400 64 0 4464211
1895 950 400 64 0 8552432
1951 950 400 64 0 5305809
2007 950 400 64 0 4466981
2063 950 400 64 0 3418811
2119 900 400 64 0 3357028
2175 900 400 64 0 1944851
2175 950 400 128 0 2147318
2231 900 400 64 0 294746
2231 950 400 128 0 3482704
2287 950 400 64 0 2141165
2343 900 400 128 0 1154306
2343 950 400 128 0 3175288
2400 950 400 128 0 8930399
524 700 550 8 3 84655887
524 750 550 4 3 64842987
524 800 600 1 3 7421216
524 800 600 2 3 46318572
524 850 650 1 3 67227921
524 900 900 0 3 87981043
1095 850 500 8 0 16387702
2560 950 350 192 0 2934665
2640 1000 350 192 0 2470563
2720 1000 350 192 0 1413731
2800 1000 350 192 0 318772
T 534 544 985 2051 10 9 315114617 21302810 22225992
1159 950 600 8 0 4735466
1215 900 550 16 0 22212664
1271 900 550 16 0 29947244
1327 900 500 16 0 25412911
1327 950 550 16 0 3028235
1383 850 450 32 0 5802663
1383 900 500 32 0 27640869
1551 900 450 32 0 11582596
1607 850 400 32 0 2127509
1607 900 400 32 0 5851573
1663 900 400 32 0 3445640
1719 900 400 32 0 3704443
1775 900 400 64 0 3800577
1831 900 400 64 0 6334553
1831 950 400 64 0 5563703
1887 950 400 32 0 7080663
1943 950 400 64 0 1767819
1999 950 400 64 0 1326214
2055 950 400 64 0 2935938
2111 950 400 64 0 4283515
2167 900 400 64 0 2722007
2167 900 400 128 0 2598021
2223 900 400 64 0 3679626
2279 950 400 64 0 176854
2279 950 400 128 0 3624750
2335 900 400 128 0 3108446
2335 950 400 128 0 1761004
2391 900 400 128 0 928169
2400 950 400 128 0 6621362
534 750 550 4 3 88427493
534 800 600 2 3 48218803
534 850 650 1 3 71725550
534 900 900 0 3 94459495
985 850 600 4 0 45451249
1075 850 500 8 0 20968244
1185 950 500 8 0 6381122
1295 950 500 8 0 1928087
1405 950 500 8 0 10284601
2560 950 350 192 0 2992484
2640 1000 350 192 0 2266492
2720 1000 350 192 0 1387760
2800 1000 350 192 0 354391
2880 1000 350 192 0 42834
T 544 554 970 2022 10 9 303004018 17161215 23102123
1150 950 600 8 0 5019265
1206 950 550 8 0 19970241
1262 900 550 16 0 23566443
1318 900 550 16 0 10831646
1318 950 550 16 0 24271339
1374 850 450 32 0 1212732
1374 900 450 16 0 19988945
1374 900 500 32 0 25314578
1542 900 450 32 0 10309175
1598 900 450 32 0 10636979
1654 900 400 32 0 3181052
1710 900 400 32 0 4162042
1766 900 400 32 0 707212
1766 900 400 64 0 3573469
1822 900 400 64 0 4935993
1822 950 400 64 0 4368036
1878 950 400 32 0 6616297
1878 950 400 64 0 2994485
1934 950 400 64 0 1600312
1990 950 400 64 0 2097111
2046 950 400 64 0 2770689
2102 950 400 64 0 4178545
2158 900 400 64 0 3402030
2158 900 400 128 0 4197235
2214 900 400 64 0 2374332
2270 950 400 64 0 1146947
2270 950 400 128 0 2339444
2326 900 400 128 0 2641462
2326 950 400 128 0 1764717
2382 950 400 128 0 697018
2400 950 400 128 0 5218404
544 750 550 4 3 108405242
544 800 600 2 3 54274096
544 850 650 1 3 75641287
544 900 900 0 3 100820522
970 850 600 4 0 4951715
1060 850 500 8 0 22399450
1170 950 500 8 0 8812984
1390 950 500 8 0 197493
2480 950 350 192 0 3901558
2560 950 350 192 0 2660990
2640 1000 350 192 0 2233075
2720 1000 350 192 0 1546214
2800 1000 350 192 0 511764
2880 1000 350 192 0 135904
T 554 564 950 1994 10 9 290985531 14418563 24639489
1197 900 550 8 0 13533644
1253 900 550 16 0 24338345
1309 900 500 16 0 32967292
1365 900 500 32 0 31477383
1533 900 450 32 0 8108188
1589 900 450 32 0 15229385
1645 900 400 32 0 6565359
1701 900 400 32 0 3877225
1757 900 400 32 0 4073758
1813 900 400 64 0 2012452
1813 950 400 32 0 1
1869 950 400 64 0 9182791
1925 950 400 64 0 5222507
1981 950 400 64 0 4094116
2037 900 400 64 0 251922
2037 950 400 64 0 6230234
2093 900 400 64 0 1990658
2093 950 400 64 0 2210551
2149 900 400 64 0 2358543
2149 900 400 128 0 4221350
2205 900 400 64 0 2843008
2261 950 400 64 0 313083
2261 950 400 128 0 2035942
2317 900 400 128 0 512969
2317 950 400 64 0 258098
2317 950 400 128 0 2091772
2373 950 400 128 0 1142718
2400 950 400 128 0 7836711
554 750 550 4 3 47542509
554 750 600 8 3 65168378
554 800 600 2 3 59882400
554 850 650 1 3 49208405
554 850 700 1 3 28889013
554 900 900 0 3 35635769
554 950 950 0 3 71943121
1040 850 500 8 0 16978059
1150 850 500 8 0 15792222
2560 950 350 192 0 4323786
2640 1000 350 192 0 3205436
2720 1000 350 192 0 1647095
2800 1000 350 192 0 441598
T 564 574 936 1967 10 9 279931043 13156466 24919629
1189 950 600 8 0 11201360
1245 900 550 16 0 26211681
1301 850 450 16 0 3990255
1301 900 500 16 0 8263591
1301 900 550 16 0 14432994
1357 850 450 16 0 18083128
1357 900 500 32 0 3872410
1413 850 450 32 0 15284513
1525 900 450 32 0 9806561
1581 900 450 32 0 11946176
1637 900 450 32 0 5871090
1693 900 400 32 0 4770822
1749 900 400 32 0 3609980
1805 900 400 64 0 5385403
1861 900 400 64 0 723035
1861 950 400 64 0 9354363
1917 950 400 64 0 5054674
1973 950 400 32 0 3142273
2029 950 400 64 0 4031211
2085 900 400 64 0 701070
2085 950 400 64 0 4086647
2141 900 400 64 0 1699234
2141 900 400 128 0 2840800
2141 950 400 64 0 1495420
2197 900 400 64 0 1703706
2197 950 400 128 0 1026158
2253 950 400 64 0 401798
2253 950 400 128 0 2485320
2309 950 400 64 0 1621898
2309 950 400 128 0 263576
2365 950 400 128 0 2444086
2400 950 400 128 0 7094017
564 750 550 4 3 59797558
564 750 600 8 3 58407813
564 800 600 2 3 39823892
564 850 650 1 3 64398028
564 850 700 1 3 23816539
564 900 900 0 3 26835102
564 950 950 0 3 87280557
1026 850 500 8 0 13227159
1136 850 500 8 0 19784073
2480 950 350 192 0 3678476
2560 950 350 192 0 2441924
2640 1000 350 192 0 2799198
2720 1000 350 192 0 2120066
2800 1000 350 192 0 393962
2880 1000 350 192 0 13091
T 574 584 917 1940 10 9 269468147 12391986 25598769
1190 950 600 8 0 4958927
1246 900 550 16 0 28137688
1302 850 450 16 0 8897893
1302 900 500 16 0 4991887
1302 900 550 16 0 14833160
1358 850 450 16 0 10558564
1358 900 500 32 0 14097640
1414 850 450 32 0 9177845
1526 900 450 32 0 9376980
1582 900 450 32 0 12033743
1638 900 450 32 0 5172333
1694 900 400 32 0 4818423
1750 900 400 32 0 2738170
1806 950 400 64 0 6937132
1862 900 400 64 0 917656
1862 950 400 64 0 8452599
1918 950 400 64 0 4328375
1974 950 400 32 0 3120043
2030 950 400 64 0 4363022
2086 900 400 64 0 646643
2086 950 400 64 0 4297056
2142 900 400 64 0 1688388
2142 900 400 128 0 3088967
2142 950 400 64 0 1321275
2198 900 400 64 0 1817683
2198 950 400 128 0 1031823
2254 950 400 64 0 505290
2254 950 400 128 0 2212141
2310 950 400 64 0 1278331
2310 950 400 128 0 700273
2366 950 400 128 0 2338848
2400 950 400 128 0 6849277
574 750 550 4 3 29308208
574 750 600 8 3 55904434
574 800 600 2 3 38576558
574 800 600 4 3 24812120
574 850 600 1 3 12908333
574 850 650 1 3 22497018
574 900 900 0 3 24729566
574 900 700 1 3 52622955
574 950 950 0 3 99524882
1007 850 500 8 0 16437896
1117 850 500 8 0 18669657
1227 950 500 8 0 7420635
2480 950 350 192 0 3482872
2560 950 350 192 0 2782359
2640 1000 350 192 0 2918943
2720 1000 350 192 0 1914604
2800 1000 350 192 0 360077
2880 1000 350 192 0 28407
T 584 594 901 1914 10 9 259588085 7501298 26651055
1200 900 550 8 0 4702830
1256 900 550 16 0 29697205
1312 900 500 16 0 25105666
1368 900 500 32 0 32502731
1536 900 450 32 0 9302392
1592 900 450 32 0 11396212
1648 900 400 32 0 5967633
1704 900 400 32 0 3306015
1760 900 400 32 0 5113653
1816 950 400 64 0 4510614
1872 950 400 64 0 7716232
1928 950 400 64 0 4902689
1984 950 400 64 0 3608209
2040 900 400 64 0 1096615
2040 950 400 64 0 6084987
2096 900 400 64 0 2267556
2096 950 400 64 0 2505110
2152 900 400 64 0 1747940
2152 900 400 128 0 3771261
2208 900 400 64 0 2804462
2208 950 400 128 0 646740
2264 950 400 64 0 139202
2264 950 400 128 0 1891814
2320 900 400 128 0 211074
2320 950 400 64 0 611627
2320 950 400 128 0 1820019
2376 950 400 128 0 1036091
2400 950 400 128 0 5528172
584 750 550 4 3 26659153
584 750 600 8 3 53950674
584 800 600 2 3 37456269
584 800 600 4 3 23448370
584 850 600 1 3 13956920
584 850 650 1 3 15409212
584 900 900 0 3 24297129
584 900 700 1 3 59068402
584 950 950 0 3 108863489
991 850 500 8 0 17731600
1101 850 500 8 0 20968201
1211 850 500 8 0 12892750
2480 950 350 192 0 4482610
2560 950 350 192 0 4399821
2640 1000 350 192 0 3286433
2720 1000 350 192 0 1626600
2800 1000 350 192 0 558926
2880 1000 350 192 0 7837
T 594 604 885 1889 10 9 249987872 9863223 26431223
1210 900 550 16 0 27899533
1266 900 550 16 0 25768735
1322 850 450 16 0 15838533
1322 850 500 32 0 14838347
1322 900 500 16 0 5669931
1378 850 500 32 0 16725116
1546 900 450 32 0 7414626
1602 900 450 32 0 11058421
1658 900 400 32 0 5554614
1714 900 400 32 0 2747218
1770 900 400 32 0 4150984
1826 950 400 64 0 6688821
1882 950 400 64 0 8193427
1938 950 400 32 0 2410982
1994 950 400 64 0 4372339
2050 900 400 64 0 1081933
2050 950 400 64 0 5255913
2106 900 400 64 0 1293910
2106 950 400 64 0 2005655
2162 900 400 64 0 2205432
2162 900 400 128 0 711935
2162 950 400 128 0 2568466
2218 900 400 64 0 505143
2218 950 400 128 0 2408999
2274 950 400 64 0 1856853
2274 950 400 128 0 1002439
2330 900 400 128 0 1889031
2330 950 400 128 0 2359217
2386 950 400 128 0 661809
2400 950 400 128 0 4812150
594 750 550 4 3 22738967
594 750 600 8 3 61917107
594 800 600 2 3 31477828
594 800 600 4 3 26404759
594 850 650 1 3 31171629
594 900 900 0 3 27884902
594 900 700 1 3 60039421
594 950 950 0 3 112000469
975 850 500 8 0 6842120
1085 850 500 8 0 24055695
1195 950 500 8 0 2414358
2480 950 350 192 0 3732483
2560 950 350 192 0 3638436
2640 1000 350 192 0 3221026
2720 1000 350 192 0 1469571
2800 1000 350 192 0 529658
T 604 610 871 1875 10 9 240012493 10726627 26350548
1220 900 550 16 0 30140891
1276 900 550 16 0 31322425
1332 900 500 16 0 11957696
1332 900 500 32 0 20851533
1388 850 450 32 0 14140924
1556 900 450 32 0 9034540
1612 900 450 32 0 5739092
1668 900 400 32 0 7280890
1724 900 400 32 0 2535875
1780 900 400 64 0 8929932
1836 950 400 64 0 5671360
1836 950 450 32 0 1810516
1892 950 400 32 0 1396231
1892 950 400 64 0 4168617
1948 950 400 64 0 4013710
2004 950 400 64 0 3293733
2060 900 400 64 0 579851
2060 950 400 64 0 3181491
2116 900 400 64 0 458651
2116 950 400 64 0 2933205
2172 900 400 64 0 2482933
2172 950 400 128 0 1149608
2228 950 400 128 0 3460018
2284 950 400 64 0 1705158
2284 950 400 128 0 673139
2340 950 400 64 0 1227169
2340 950 400 128 0 2422211
2400 950 400 128 0 7496430
604 750 600 8 3 64067578
604 800 600 2 3 31284665
604 800 600 4 3 47004797
604 850 650 1 3 24973773
604 900 900 0 3 26156756
604 900 700 1 3 64690206
604 950 950 0 3 120033270
1071 850 500 8 0 24892484
1181 950 500 8 0 4903175
2480 950 350 192 0 3287921
2560 950 350 192 0 3314967
2640 1000 350 192 0 2629704
2720 1000 350 192 0 1479564
2800 1000 350 192 0 580506
2880 1000 350 192 0 12410
"""

if __name__=="__main__":
    main()
