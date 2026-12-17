"""Run with python3 -B. Read only the spatial profile. All tests use rationals."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product
from math import comb
import json

if not __debug__:
    raise RuntimeError('assertions required')


def tests():
    # 1D finite-support algebra, not a percolation approximation. Normalize eta=1.
    e_set = [-1, 1]
    ks = range(-3, 4)
    def t(x):
        return F(1, (1 + abs(x))**2) if x in ks else F(0)
    def j(k):
        return F(1, 1+abs(k)**3) if k in ks else F(0)
    def b(x):
        return sum(t(x-e) for e in e_set)/2
    def d(q, x):
        return (q(x-1)-q(x+1))/2
    def u(x):
        return x*t(x)
    def v(x):
        return x*b(x)-d(t, x)
    def psi(x):
        return sum(t(i)*t(x-i) for i in ks)
    def fb(x):
        return sum(i*i*t(i)*t(x-i) for i in ks)+(1-x*x)*psi(x)/4
    tj = sum(t(k)*j(k) for k in ks)
    cj = sum(b(k)*j(k) for k in ks)
    pairs = 0
    for x in range(-10, 11):
        terminal = F(0)
        for k in ks:
            mass = raw = square = vec = F(0)
            for e, m in product(e_set, ks):
                xi = e+m
                weight = t(m)*t(x-k-xi)/2
                L = xi+F(k-x, 2)
                raw += weight*L**2
                if xi+k in (0, e):
                    continue
                mass += weight
                square += weight*L**2
                vec += weight*(L-F(e, 2))
                terminal += weight*j(k)*L
            assert mass == sum(psi(x-k-e) for e in e_set)/2-t(x)*b(k)-b(x)*t(k)
            assert raw == sum(fb(x-k-e) for e in e_set)/2
            if x == k == 0:
                assert raw-square == t(1)
            if abs(x-k)==1 and x*k==0:
                assert raw-square >= F(1,8)
            assert 2*vec == u(x)*b(k)+t(x)*v(k)+v(x)*t(k)+b(x)*u(k)
            pairs += 1
        assert 2*terminal == d(lambda y: sum(psi(y-k)*j(k) for k in ks), x)+u(x)*cj+(x*b(x)-2*d(t,x))*tj
    # Preserve multiplicity, ignore empty pairs only. Check even excluded tuples.
    def box(k,s,u):
        return [(0,k),(0,u),(k,u+s),(u,u+s)]
    def norm(edges):
        return sorted(tuple(sorted((a,b))) for a,b in edges if a!=b)
    count = 0
    for k,s,u0 in product(range(-4,5), repeat=3):
        r = k-s
        g = box(k,s,u0)
        assert norm([(k-a,k-b) for a,b in g]) == norm(box(k,s,r-u0))
        assert norm([(a-u0,b-u0) for a,b in g]) == norm(box(s,k,-u0))
        assert (u0==r)==(-u0==s-k)
        if u0!=r:
            assert (r-u0==r)==(u0==0)
            assert 2*(r-u0)-r == -(2*u0-r)
            if u0==0:
                assert norm(g)==norm([(0,k),(k,s),(s,0)])
            if sum(a==0 for a in (k,s,u0))==2:
                assert len(norm(g))==2 and norm(g)[0]==norm(g)[1]
        count += 1
    print('PASS toy (x,k)',pairs,'terminal',21,'four-arm tuples',count)


tests()
root = Path(__file__).resolve().parents[1]
source = (root/'outputs/nine-space-audit-2026-12-16.json').read_bytes()
assert sha256(source).hexdigest()=='e135bf97c5b7900a922aaa15faed77c3b714b8e9d89265e30ece32a7e960f7c8'
pr = json.loads(source)['profile']


def rt(a,k=2):
    assert a>=0
    scale = 10**19
    target = a.numerator * scale**k
    lo,hi = -1,scale
    while hi**k*a.denominator<target:
        hi*=2
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**k*a.denominator>=target:
            hi=mid
        else:
            lo=mid
    assert (hi==0 or lo**k*a.denominator<target) and target<=hi**k*a.denominator
    return F(hi,scale)


def show(label,*xs):
    print(label,*(format(float(x),'.13g') for x in xs))  # display only


n,p,P = 18,F(1,17),F(3,50)
z=n*P
Vg,W1,v2,v,r=map(F,'.139 .138 .06251 .0732 .071'.split())
d1,d2,d3=map(F,pr['origin'])
e1,e2,e3=map(F,pr['nearest'])
r1,r2,r3=map(F,pr['rest'])
f1,Qa,A0,A4,Rlong=(F(pr[k]) for k in ('far1','qa','A0','A4','remote'))
b1,b2,b3=max(e1,r1),max(e2,r2),max(e3,r3)
eps=d1-P
Ai,m=P+(1-P)*eps,z*eps+Rlong/2
M0,B=1+m,2*m+A0
A=M0+B
Cs=max(2*Ai+d2,F(1,n)+2*b1+b2)
Ca=max(Ai+2*d2+d3,b1+2*b2+b3)
Co=max(e1+2*e2+e3,r1+2*r2+r3)
ra,rb=z*r1,z*(r1+r2)
assert ra<=Ai and rb<=d2 and Co<=Ca and max(Ai*(eps+d2),ra*(ra+rb))<=m
assert 3*Ai<=1 and v*v<=2*Ai*Ai and max(W1,v,v2,r)<=Vg and max(r,v2)<=v
l=1-(1-p)*(1-p**3)**16
l2=1-(1-p*p)**2
dl=2*l*(16*l2+p*p)
Phi,jstar,jc=max(2*eps+d2,2*ra+rb),max(Ai*(2*eps+d2),ra*(2*ra+rb)),max(m,eps+d2,ra+rb)
g0=z*max(d2,e1+e2-l*l,r1+r2)
gp=g0+z*max(d3-n*l**3,e2+e3-l*dl-l*l,r2+r3)
alpha=g0+gp
be=max(B,eps+2*d2+d3,ra+2*rb+z*(r2+r3))
qD=z*(Co*(B-m)+Ca*m)
q,H=alpha*(1+be)+qD,g0*M0+gp*Phi
rho=q+H
assert 0<rho<1
QD,QN=comb(n,2)*P**2*v,W1-l
Qp=max(QN,v)
Vt=max(QN-dl/4,r,v-2*l2-p*p,v2-5*p*p)
X2=max(v-(l2+l*l)/2,v2-3*(2*p*p+l*l)/4)
Hn=(Vg+(1+Qa)/4+(n-1)*X2)/n
hb=max([Hn-F(1,4*n),r]+[(i*h+(n-i)*r)/n for h,N in [(W1,2),(X2,3)] for i in range(1,N+1)])
b0,bd,bn=[max(F(0),a-hb) for a in [QN,W1,Hn]]
bp=bd+n*bn
assert b0==0 and Vg>=Vt>=0
H2=z*((hb+b0)*M0+hb*B+bp*jstar)+g0*QD+z*Cs*QD/2+gp*Vt
Kr=(rt(z*Vg*A)+rt(z*(2*Cs*QD+Ca*Qp)))**2/4
I3,J3,L3=F(1,n)+3*b1+3*b2+b3,1+3*Qa+A0,A0+2*(1-(1-P)**n)*Qa
oD=z*z*(2*Cs*Ca*QD+Qp*I3*rt(J3*L3**2,3))/4
Erows=[Vt*Ca*Ca+(Vg-Vt)*Cs*Cs*Qa,Cs*Ca*Vt,Cs*Ca*Vt,Cs*Ca*Qp/4,Cs*Cs*QD,Cs*Cs*QD/4,Cs*Cs*QD/4]
oE,oE0=z*z*sum(Erows),z*z*sum(Erows[i] for i in (3,5,6))

def mark(c,d):
    return z*(hb*A*(c*alpha+d*z*(Cs+Ca)*B)+H*(bp*Ai*(c+d*B)+b0*(c+d*Ai*B)))

K=mark(1+be,1)+A*(oD+oE)+Kr*H+2*(rt(mark(0,1)*A*oD)+rt(mark(jc,0)*A*oE0))
Tm,Cb,bmax=rt(1+Qa),rt(F(1,n)+2*e1+e2),max(F(1,n)+e1,r1,Ai)
K0,R1=Tm*(1+be)+B*rt(Qa),(1+be+B)*rt(Vg*Qa)
jg=(q+z*max((1+Ai)*R1,Ai*(Tm+Cb)*K0+(Ai+bmax)*R1))/2
Lb=max(e1,2*r1,7*f1,7*v/36)
jh=z*(M0*(max(Qa/n,d2/6)+Lb)+max((1+Qa)/n,(2*Ai+d2)/6)*B+Ai*bmax*A+(F(3,n)+Lb)*Ai*B)/2
show('X2 Hn hb b0 bd bn bp',X2,Hn,hb,b0,bd,bn,bp)
show('H2 Kr oD oE oE0 K jg jh',H2,Kr,oD,oE,oE0,K,jg,jh)
qI,kI,u=qD+alpha*jc,A*(oD+oE0),jg+rt(H*Kr)
SX,SY=u*jh+rt(qI*kI*H2),u*(u*H+rt(qI*kI*H))+rt(qI*kI*K*rho)
ct0,ct1=Cs+Ca,max(F(1,n)+3*e1+3*e2+e3,3*r1+3*r2+r3)
assert ct0>=ct1
fm,fp=2*rt(m*QD)+rt(Vg*A4),max(rt(m*QD),Ai**2+Ai*rt(Qp*d2))
jT=u+z*(ct1*fm+(ct0-ct1)*fp)/2
FX,FY=jT*jh,jT*jT*H
show('q H rho qI kI u jT',q,H,rho,qI,kI,u,jT)
show('FX FY SX SY',FX,FY,SX,SY)

# Sum j=2i+b using i and i^2. Check the supersolution by positive products.
def row(s):
    return tuple(map(F,s.split()))


def times(a,b):
    x,y,z0=a
    p0,q0,r0=b
    return (x*p0,x*q0+y*p0,x*r0+2*y*q0+z0*p0)


def triple(x,y):
    return (x,rt(x*y),y)


four=[row('.030005466 .081466488 .224363381'),row('.051383691 .110886824 .243939499')]
third=[row('.030005466 .082626865 .230517065'),row('.051383691 .111634390 .247215749')]
ell=1/(1-P*P)
cc=M0*(eps+d2)
aa=((eps+d2)*QD+M0*(eps+QN))/4
assert 17*P*(eps*(M0+A*H/(1-rho))+(cc+F(1,n))*H/(1-rho))/(1-P)<1


def check(X,Y,rows,negative=False):
    a,b=[],[]
    t=rho*rho
    m0,m1,m2=1/(1-t),t/(1-t)**2,t*(1+t)/(1-t)**3
    for bit in (1,0):
        s0=rho**bit*m0
        s1=rho**bit*(2*m1+bit*m0)
        s2=rho**bit*(4*m2+4*bit*m1+bit*m0)
        def sq(c,d):
            return c*c*s0+2*c*d*s1+d*d*s2
        mass=bit*m+A*H*s0
        sec=bit*QD+s0*(A*H2+3*QD*H/2+Vt*alpha*A)+A*((K+2*X)*s1/rho+Y*(s2-s1)/t)
        a.append(triple(mass,sec))
        dm=eps*(mass+bit)+(cc+F(1,n))*H*s0
        ds=eps*sec+sq(rt(aa*H)+rt(cc*H2),rt(cc*K/rho))+sq(rt(H)+rt(H2),rt(K/rho))/n
        b.append(triple(dm,ds))
    ins=[tuple(ell*(P*u0+v0) for u0,v0 in zip(times((1,1,1),b[i]),b[1-i])) for i in (0,1)]
    residual=[rows[i][k]-a[i][k]-z*ins[i][k]-17*P*sum(times(rows[j],ins[i^j])[k] for j in (0,1)) for i in (0,1) for k in range(3)]
    show('residual',*residual)
    if negative:
        assert [i for i,x in enumerate(residual) if x<0]==[1,2,4,5]
        return
    assert min(residual)>F('1.61e-9')
    mass,first,N2=map(sum,zip(*rows))
    F2=ell*(z+17*P*(mass+2*first+(1+P)*N2))
    mu=p*(1-eps)
    y,h=F('1.299'),F('.54')
    coef=y*P*ell
    penalty=max(g/2+coef*i*(1-g-mu)+coef**2*F(n,8)*min(i,n-i) for g in (0,h) for i in (0,9,17))
    low=y/(1-mu)-1-(1+coef*F(n,8)/(1-h-P))*rows[0][0]-penalty*rows[1][2]
    high=min(y*(1-max(z*ell*(1-g-mu),n*mu*(1-g-mu))-17*P*mass/(1-P))-g*(1+mass) for g in (h,1-mu,2))
    show('N2 F2 low high',N2,F2,low,high)
    assert 17*P*mass<n*mu and 1-mass>F('.90') and high>F('.035027')
    assert N2 < F('.477733') and F2 < F('2.083335') and low>F('.023603')
    if rows==four:
        assert N2<F('.468303') and F2<F('2.069196') and low>F('.027749')


check(FX,FY,four)
check(SX,SY,four,negative=True)
check(SX,SY,third)
print('PASS conditional budgets and mismatched-row negative control')
