"""Self-contained d=10 positive estimates, checked with rational arithmetic. No critical claim."""
from pathlib import Path
from math import comb,isqrt,lcm,factorial
from fractions import Fraction as F
from functools import lru_cache
import sys, json, argparse, hashlib
if not __debug__:raise RuntimeError('enable assertions')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parents[1];sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();pins={}
P=F(53978375397,10**12);d=10;n=20;L=F(13,10);z=n*P;h=16;R=7
unit=10**21
def up(a):return F(-(-a.numerator*unit//a.denominator),unit)
def rt(a):
 r=F(isqrt(a.numerator*unit**2//a.denominator),unit)
 if r*r<a:r+=F(1,unit)
 assert r*r>=a and (not r or (r-F(1,unit))**2<a);return r
# Exact polynomial operations, argument delta = D-hat
zero=[F(0)];one=[F(1)];x=[F(0),F(1)];G=[F(1),F(-1)];Y=[F(1,10),F(0),-F(1,10)]
def add(*a):return [sum(t[j]for t in a if j<len(t))for j in range(max(map(len,a)))]
def scale(b,a):return [b*t for t in a]
def mul(*ps):
 p=one
 for q in ps:
  r=[F(0)]*(len(p)+len(q)-1)
  for j,u in enumerate(p):
   if u:
    for l,v in enumerate(q):
     if v:r[j+l]+=u*v
  p=r
 return p
def der(a):return [j*v for j,v in enumerate(a)][1:]
def prim(a):return [F(0)]+[v/(j+1)for j,v in enumerate(a)]
@lru_cache(None)
def nb(j):
 if j==0:return one
 if j==1:return scale(n,x)
 return add(mul(scale(n,x),nb(j-1)),scale(-n if j==2 else 1-n,nb(j-2)))
H=add(*[scale(P**i,nb(i))for i in range(h)]);Q=scale(P**h,nb(h));assert sum(Q)==P**h*n*19**(h-1)
# Integer walk counts for any shape, by inserting the last coordinate.
@lru_cache(None)
def count(shape,N):
 if not shape:return (1,)+(0,)*N
 u=count(shape[:-1],N);a=shape[-1]
 return tuple(sum(comb(m,j)*comb(j,(j+a)//2)*u[m-j]for j in range(a,m+1,2))for m in range(N+1))
M=166;orig=count((0,)*d,M);mom=[F(v,n**j) for j,v in enumerate(orig)]
# Scaled Bessel-product recurrence with simultaneous floor bounds. Exact tail for J_1..J_4.
K=32768;T=10**60;v=[T]+[0]*d;S=[0]+[T]*4
for s in range(1,2*K+1):
 v=[s*((d-i)*(v[i+1]if i<d else 0)+i*v[i-1])//(d*(s+i)) for i in range(d+1)]
 if s<=M:assert v[0]<=T*mom[s]<=v[0]+s
 if s%2==0:
  for j in range(1,5):S[j]+=comb(s+j-1,j-1)*v[0]
assert F(954,1000)**2>F(10,11) and F(954,1000)+16/sum(F(11*256,120)**i/factorial(i)for i in range(61))<1
J=[[F(1),F(1)]]
for j in range(1,5):
 b=F(2,(5-j)*K**(5-j))
 for i in range(1,j):b*=(2+F(i,K))/i
 J.append([F(S[j],T),F(S[j]+(2*K+4)**(j+1),T)+b])
def integ(p,j):
 # Divide by g=1-x, retaining the value at x=1 before interval evaluation.
 res=F(0);a=p[:]
 for r in range(j,0,-1):
  w=sum(a);res+=w*J[r][int(w>=0)];b=[F(0)]*len(a)
  for i in range(len(a)-2,-1,-1):b[i]=b[i+1]-a[i+1]
  a=b[:-1]
 assert len(a)<=len(mom)
 return res+sum(u*w for u,w in zip(a,mom))
# Integer Bernstein coefficients on 16 subintervals of [0,1] in delta^2.
B=16;bc=0
def deficit(poly):
 global bc
 if not poly:return F(0)
 m=len(poly)-1;den=lcm(*(u.denominator for u in poly));fld=factorial(m);A=[int(den*u)*B**(m-j) for j,u in enumerate(poly)];floor=0
 for i in range(B):
  c=[sum(A[j]*comb(j,l)*i**(j-l)for j in range(l,m+1))*(fld//comb(m,l))for l in range(m+1)]
  vals=[sum(c[l]*comb(r,l)for l in range(r+1)) for r in range(m+1)];bc+=len(vals);floor=min(floor,min(vals))
 return F(-floor,den*B**m*fld)
records={}
def absolute(label,p,j,C=one):
 # E(delta^2)+delta*O(delta^2), use |delta| <= (1+delta^2)/2.
 E,O=p[::2],p[1::2];de=deficit(E);do=deficit(O);q=[F(0)]*(len(p)+1)
 for i,v in enumerate(p):
  if i%2:q[i-1]+=v/2;q[i+1]+=v/2
  else:q[i]+=v
 q[0]+=2*(de+do);val=up(integ(mul(q,C),j));assert val>=0
 records[label]=dict(degree=len(p)-1,denom_power=j,even_deficit=up(de),odd_deficit=up(do),upper=val)
 return val

# Initial bound and spatial estimates. Use only the return intervals above.
pI=F(1,19);c=F(18,19);chi0=F(55);v=F(46,1000)
def green(shape,j):
 u=count(shape+(0,)*(10-len(shape)),M);tail=J[j][1]-sum(comb(i+j-1,j-1)*mom[i]for i in range(0,M+1,2));assert tail>0
 if sum(shape)%2:tail=(F(M+j,M+1)*(tail+comb(M+j-1,j-1)*mom[M])+tail)/2
 return sum(F(t*comb(i+j-1,j-1),n**i)for i,t in enumerate(u))+tail
def shapes(s,largest=100,slots=10):
 if not s:yield ();return
 if slots>0:
  for i in range(min(s,largest),0,-1):
   for y in shapes(s-i,i,slots-1):yield (i,)+y
seed={}
for shape in [(2,),(3,),(2,1)]+[(1,)*j for j in range(2,11)]:
 seed[str(shape)]=up(c*c*(green(shape,3)+(sum(i*i for i in shape)-1)*green(shape,2))/3)
assert max(seed.values())<F(35,1000)<v
r0=c*(J[1][1]-1);cut=1-20*pI+20*pI*r0-190*pI*pI*r0*r0+pI*pI*c*c*(380*J[2][1]-800*J[1][0]+400)/2
assert r0<1 and 0<cut and chi0*cut<1+20*pI**3
# Absolute Fourier estimate only on terms containing the long prefix Q.
W=add(H,[-1]);Wr=add(W,scale(-z,x))
def tails(r,k,head=W,label='a'):
 return sum(comb(r,i)*absolute('%s-%d-%d-%d'%(label,r,k,i),mul(*([x]*k+[head]*(r-i)+[Q]*i)),i,[L**i]) for i in range(1,r+1))
def origin(r,head=W,label='a'):
 return up(integ(mul(*[head]*r),0)+tails(r,0,head,label))
origpow=[0,0,origin(2),origin(3),origin(4)];remote=origin(2,Wr,'remote');q4=up(L**4*integ(mul(x,x),4))
polys=[mul(x,*([W]*r)) for r in (1,2,3)];errs=[tails(r,1)for r in (1,2,3)]
Dorigin=[up(integ(t,0)+e)for t,e in zip(polys,errs)];small={};large={}
for size in range(1,R):
 for shape in shapes(size):
  steps=count(shape+(0,)*(d-len(shape)),48)
  small[str(shape)]=[up(e+sum(q*F(j,n**i)for i,(q,j)in enumerate(zip(t,steps)))) for t,e in zip(polys,errs)]
# D W^r <= [c(19P)^15]^r D G^r <= [c(19P)^15]^r G^r. G^r decreases coordinatewise.
for size in range(R,R+2):
 for shape in shapes(size):
  large[str(shape)]=[up(e+(c*(19*P)**15)**i*green(shape,i))for i,e in enumerate(errs,1)]
Dmax=[max(vv[i]for vv in list(small.values())+list(large.values()))for i in range(3)]
print('origin',*[float(x)for x in Dorigin], 'nonorigin',*[float(x)for x in Dmax], 'far',*[float(max(vv[i]for vv in large.values()))for i in range(3)],flush=True)
print('unweighted',*[float(x)for x in origpow[2:]+[remote,q4]],flush=True)
# Fixed rational caps, including the spatial-only entry at p_I.
eps=F(421,100000);qa=F(81,1000);Daa=F(21,1000);A0=F(645,10000);m=F(113,10000);Ai=F(582,10000)
gcap=F(24,1000);res=F(48,1000);A4=F(422,1000);C2=F(1145,1000);Cs=F(138,1000);Ca=F(148,1000)
assert Dorigin[0]-P<=eps and P+(1-P)*eps<=Ai and Dorigin[0]<=Ai and Ai>=v/2
assert Dorigin[1]<=Daa and z*eps+remote/2<=m and origpow[2]<=qa and origpow[3]<=A0 and origpow[4]<=A4 and q4<=C2
assert max(Dmax[0]+Dmax[1],Daa)<=gcap and max(Dorigin[2],Dmax[1]+Dmax[2])<=res
assert max(2*Ai+Daa,F(1,20)+2*Dmax[0]+Dmax[1])<=Cs
assert max(Ai+2*Daa+Dorigin[2],Dmax[0]+2*Dmax[1]+Dmax[2])<=Ca
Ucut=3*Ai+3*Daa+Dorigin[2];param=pI+1/(n*chi0*(1-Ucut));assert Ucut<1 and param<P
# Closure with a single positive row bound and Minkowski's inequality.
M0=1+m;Bcut=2*m+A0;A=M0+Bcut;be=max(Bcut,rt(m/n)+2*qa+A0)
g0=z*gcap;gp=z*(gcap+res);alpha=g0+gp;la=z*(Cs+Ca);q=alpha*(1+be)+z*Ca*Bcut
QP=19*P*v/(1-n*P*P);W1=Ai+QP;Vg=z*W1;QD=190*P*P*v;assert QP>=v and Vg>=W1>=v
H=g0*M0+gp*max(2*eps+Daa,2*v);rho=q+H;assert 0<rho<1
Hn=(Vg+(1+qa)/4+19*v)/n;hh=max(QP,v+max(W1-v,0)/10,Hn-F(1,80));bd=max(W1-hh,0);bn=max(Hn-hh,0)
jmax=max(v*v,2*Ai*eps+Ai*Daa);H2=z*(A*hh+(bd+20*bn)*jmax)+QD*g0+z*(Cs*QD/2+Ca*QP)
K2=(rt(z*Vg*A)+rt(z*(2*Cs*QD+Ca*QP)))**2/4
od=z*z*(max(Ai,v)*C2*rt(qa*A4)+2*Cs*Ca*QD)/4
oe=z*z*(v*Ca*Ca+(Vg-v)*Cs**2*qa+(QP-v)*Cs**2*20*Daa)+F(9,4)*z*z*Cs*Ca*QP+F(3,2)*z*z*Cs**2*QD
bm=z*((1+be)*alpha+Bcut*la)*hh;bt=z*(bd+20*bn)*(1+be+Bcut)*Ai;im=od+oe
K=(rt(bm*A+bt*H)+rt(im*A))**2+K2*H
c=M0*(eps+Daa);a2=((eps+Daa)*QD+M0*(eps+W1-pI))/4
# For every j=N-1>=0, the majorant is rho**j*(u0+u1*j+u2*j*j).
def square(a,b):return [a*a,2*a*b,b*b]
def series(w,t):
 r=rho*t;return w[0]/(1-r)+w[1]*r/(1-r)**2+w[2]*r*(1+r)/(1-r)**3
om=[A*H,0,0];os=add(square(rt(A*H2),rt(A*K/rho)),[F(3,2)*QD*H+QP*alpha*A]);assert all(r>0 for r in os)
fm=[c*H,0,0];fs=square(rt(a2*H)+rt(c*H2),rt(c*K/rho));sm=[H/n,0,0];ss=scale(F(1,n),square(rt(H2)+rt(H),rt(K/rho)))
O=(series(om,1)+series(om,-1))/2;E=m+(series(om,1)-series(om,-1))/2;SO=(series(os,1)+series(os,-1))/2;SE=QD+(series(os,1)-series(os,-1))/2
rm=eps*M0+series(add(scale(eps,om),fm,sm),1);r2=eps*QD+series(add(scale(eps,os),fs,ss),1)
r1=rt(eps*M0*eps*QD)+eps*rt(series(om,1)*series(os,1))+rt(series(fm,1)*series(fs,1))+rt(series(sm,1)*series(ss,1))
R=1/(1-eps);U=F(19,20)*R;mu=(1-eps)/19;psi0=U*(E+O);psi1=U*rt((E+O)*(SE+SO));psi2=U*(SE+SO);X=[rm,rm+r1,rm+2*r1+r2];pi=[19*P*r for r in [rm,r1,r2]]
assert mu<P and psi0<1 and 1-pi[0]+mu>0
def prod(c,b):return [c[0]*b[0],c[1]*b[0]+c[0]*b[1],c[2]*b[0]+2*c[1]*b[1]+c[0]*b[2]]
f0=1/(1-P);f1=1/(1-P**2);k0,k1,k2=prod([f0,P*f1,P*f1],pi);assert k0<1
G0=f0/(1-k0);G1=(f1+k1*G0)/(1-k0);G2=(f1+2*k1*G1+k2*G0)/(1-k0);c0=G0-f0;c1=G1-f1;c2=G2-f1
FF=[z*r for r in prod([1+psi0,psi1,psi2],[G0,G1,G2])];N2=SE+SO+prod(FF,X)[2];base=1+E+FF[0]*rm;massN=base+O
cost=psi2*c0+2*psi1*c1+(1+psi0)*c2;beta=(1+mu-pi[0])/(1-mu**2)
y=F(129,100);a=y*P*R*f1;u=19*a*(1-mu)+a*a*20/9;ev=F(20,9)/(F(1,2)-P)
assert beta<2 and 19*a>F(1,2) and F(1,2)-mu>F(20,9)*a
for t in range(20):
 for s in [0,F(1,2)]:assert s/2+t*a*(1-s-mu)+F(20,9)*a*a*min(t,20-t)<=u
low=y*(beta-z*cost)-base-u*SO-a*ev*E
high=[y*(1-max(z*f1*(1-s-mu),20*mu*(1-s-mu))-z*(psi0*f0+(1+psi0)*c0))-massN*s for s in [F(1,2),1-mu,F(2)]]
print('rho',float(rho),'F2 N2 Nlower',float(FF[2]),float(N2),float(2-massN),'margin',float(low),list(map(float,high)))
assert min(high+[low])>0 and 2-massN>=F(91,100) and N2<=F(13,20) and FF[2]<=F(21,10)
# The two independent 38-step weighted estimates use just the four scalar inputs checked here.
name='outputs/weighted-prefix-output-2026-12-16.json';aux=json.loads((root/name).read_text());pins[name]=sha(root/name)
assert aux['standalone_sufficient_conditions']==dict(d=10,p_max=str(P),lower_N='91/100',N_second='13/20',F_second='21/10',L='13/10')
assert F(aux['upper'])<v and not aux['critical_claim']
for path in ['proofs/check-weighted-prefix-output-2026-12-16.py','proofs/audit-weighted-prefix-output-2026-12-16.py','outputs/weighted-prefix-audit-2026-12-16.json']:
 pins[path]=sha(root/path)
assert aux['checker_sha256']==pins['proofs/check-weighted-prefix-output-2026-12-16.py']
audit=json.loads((root/path).read_text());assert audit['audit']==pins['proofs/audit-weighted-prefix-output-2026-12-16.py'] and audit['certificate']==pins[name] and max(F(audit[k])for k in ('near_upper','far_upper'))<v
vals=locals().copy();keys='g0 gp q alpha la M0 Bcut A be QP W1 Vg QD H rho Hn hh bd bn jmax H2 K2 od oe bm bt K c a2 O E SO SE rm r1 r2 psi0 psi1 psi2 G0 G1 G2 c0 c1 c2 N2 base massN cost u ev'.split()
resdoc=dict(critical_claim=False,scope='d=10 positive local estimates, actual coefficient inequalities require proof',dimension=d,step=h,P=P,v=v,L=L,output_y=y,
 srw=dict(J=J,cutoff=32768),bernstein_count=bc,tail_terms=records,near=small,far=large,maximum=Dmax,origin=Dorigin,seed=seed,seed_den_upper=up(cut),
 unweighted=dict(remote=remote,origpow=origpow,q4=q4,cut=Ucut,pmax=up(param)),local_upper={k:up(vals[k])for k in keys},ordinary_second=list(map(up,os)),
 inverse=dict(pi=list(map(up,pi)),F_moments=list(map(up,FF)),lower_N=-up(massN-2)),beta_lower=-up(-beta),cross_checks=dict(low=-up(-low),high=[-up(-t)for t in high]),
 weighted_output=aux['upper'],source_sha256=pins,checker_sha256=sha(Path(__file__)))
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,default=root/'outputs/short-positive-2026-12-16.json');args=parser.parse_args()
args.output.write_text(json.dumps(resdoc,default=str,indent=2,sort_keys=True)+'\n')
