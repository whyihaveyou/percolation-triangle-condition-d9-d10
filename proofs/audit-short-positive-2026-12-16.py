"""Independent sufficient-condition audit. Explicit walk polynomials, de Casteljau,
shifted lattice counts, finite return probabilities and an analytic return tail."""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from math import factorial,comb,isqrt,lcm
from itertools import combinations_with_replacement
import argparse,json,hashlib,sys
if not __debug__:raise RuntimeError('enable assertions')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
certfile=base/'outputs/short-positive-2026-12-16.json';doc=json.loads(certfile.read_text());assert not doc['critical_claim']
for f,u in doc['source_sha256'].items():assert sha(base/f)==u
assert sha(base/'proofs/check-short-positive-2026-12-16.py')==doc['checker_sha256']
# Exact integer Bessel interleavings at the origin, then the old 2/k^5 tail bound.
K=384;count=[1]+[0]*K
for i in range(10):count=[sum(count[u]*comb(k,u)**2 for u in range(k+1))for k in range(K+1)]
ret=[Q(y*comb(2*i,i),400**i) for i,y in enumerate(count)]
assert Q(954,1000)**2>Q(10,11) and Q(954,1000)+16/sum(Q(11*256,120)**i/factorial(i)for i in range(61))<1
JJ={}
for j in range(1,5):
 bottom=sum(y*comb(2*i+j-1,j-1) for i,y in enumerate(ret));tail=Q(2,(5-j)*K**(5-j)*factorial(j-1))
 for u in range(1,j):tail*=2+Q(u,K)
 JJ[j]=[bottom,bottom+tail];a,b=map(Q,doc['srw']['J'][j]);assert bottom<=a<=b<=bottom+tail

# Propagate an upper interval at a second cutoff and precision, independently of the floor recurrence.
KK=65536;scale=10**42;arr=[scale]+[0]*10;running=[0]+[scale]*4
for j in range(1,2*KK+1):
 ar=[]
 for i in range(11):
  t=0
  if i:t+=i*arr[i-1]
  if i<10:t+=(10-i)*arr[i+1]
  ar.append(-((-j*t)//(10*(j+i))))
 arr=ar
 if j%2:continue
 if j<=2*K:assert arr[0]-j<=scale*ret[j//2]<=arr[0]
 for i in range(1,5):running[i]+=comb(j+i-1,i-1)*arr[0]
for j in range(1,5):
 tail=Q(2,(5-j)*KK**(5-j)*factorial(j-1))*(2+Q(j,KK))**(j-1)
 a=Q(running[j]-(2*KK+4)**(j+1),scale);b=Q(running[j],scale)+tail
 assert JJ[j][0]<=a<=b<=JJ[j][1];JJ[j]=a,b
# Explicit expansion as (1-u^2)/(1-20*x*u+19*u^2)
p=Q(53978375397,10**12);L=Q(13,10);n=16
assert doc['step']==n
class Poly:
 def __init__(self,x):self.a=list(map(Q,x if isinstance(x,(list,tuple))else [x]))
 def __add__(s,b):
  b=b if isinstance(b,Poly)else Poly(b);a=s.a+[Q(0)]*max(0,len(b.a)-len(s.a))
  for i,v in enumerate(b.a):a[i]+=v
  return Poly(a)
 __radd__=__add__
 def __mul__(s,b):
  b=b if isinstance(b,Poly)else Poly(b);a=[Q(0)]*(len(s.a)+len(b.a)-1)
  for i,x in enumerate(s.a):
   if x:
    for j,y in enumerate(b.a):
     if y:a[i+j]+=x*y
  return Poly(a)
 __rmul__=__mul__
 def D(s):return Poly([i*t for i,t in enumerate(s.a)][1:])
def F(j):
 a=[0]*(j+1)
 for u in range(j//2+1):a[j-2*u]=comb(j-u,u)*(-19)**u*20**(j-2*u)
 return Poly(a or [0])
B=[(F(j)+(-1)*F(j-2))*p**j for j in range(n+1)];H=sum(B[:-1]);q=B[-1];x=Poly([0,1]);Y=Q(1,10)*(1+(-1)*x*x)
assert all(sum(a.a)==20*19**(i-1)*p**i for i,a in enumerate(B)if i)
# Different basis: convert any rational expression to powers of g=1-delta.
@lru_cache(None)
def gp(i):return sum(comb(i,2*j)*ret[j]for j in range(i//2+1))
def integral(P,j):
 a=P.a;den=lcm(*(u.denominator for u in a));t=[int(u*den)for u in a];r=Q(0)
 for i in range(len(a)):
  c=Q((-1)**i*sum(comb(k,i)*t[k] for k in range(i,len(a))),den)
  if c:r+=c*(gp(i-j)if i>=j else JJ[j-i][int(c>0)])
 return r
# Certify each parity polynomial plus 10^(-8) on [0,1] by dyadic subdivision.
checks=0;slack=Q(1,10**8)
def prove(v):
 global checks
 if not v:return
 v=v[:];v[0]+=slack;D=lcm(*(u.denominator for u in v));d=len(v)-1;u=[int(x*D)*(factorial(d)//comb(d,i))for i,x in enumerate(v)]
 first=[sum(comb(i,k)*u[k]for k in range(i+1)) for i in range(d+1)]
 def split(row,j):
  global checks
  if min(row)>=0:checks+=1;return
  assert j>0
  left=[];right=[]
  while row:
   left.append(row[0]<<(len(row)-1));right.append(row[-1]<<(len(row)-1));row=[a+b for a,b in zip(row,row[1:])]
  split(left,j-1);split(right[::-1],j-1)
 split(first,7)
def absint(P,C,j):
 v=P.a;prove(v[::2]);prove(v[1::2]);a=Poly([0 if i%2 else z for i,z in enumerate(v)]);b=Poly([0 if i%2 else z for i,z in enumerate(v[1:])]or [0]);return integral((a+(1+x*x)*b*Q(1,2)+4*slack)*C,j)
# Fourier coefficients by integer exponential generating series on each orbit.
@lru_cache(None)
def values(loc,N=128):
 s=sum(loc);v=[1]+[0]*N
 for c in loc:
  u=[0]*(N+1)
  for j in range(c,N+1,2):
   for i in range(N-j+1):u[i+j]+=v[i]*comb(i+j,j)*comb(j,(j+c)//2)
  v=u
 return [Q(t,20**i)for i,t in enumerate(v)]
@lru_cache(None)
def G(y,j):
 M=128;u=values(y);tail=JJ[j][1]-sum(comb(2*i+j-1,j-1)*ret[i]for i in range(M//2+1))
 if sum(y)%2:tail=(tail+Q(M+j,M+1)*(tail+comb(M+j-1,j-1)*ret[M//2]))/2
 return sum(t*comb(i+j-1,j-1)for i,t in enumerate(u))+tail
# Apply a uniform 10^-8 shift majorant (verified by de Casteljau) in all tail terms.
from math import prod
D=H+(-1);Dr=D+(-20*p)*x
def raised(h,i):return prod([h]*i, start=Poly(1))
def major(h,j,step):
 head=raised(x,step)*raised(h,j);tail=sum(comb(j,i)*absint(raised(x,step)*raised(h,j-i)*raised(q,i),L**i,i)for i in range(1,j+1))
 return head,tail
def at0(h,j):
 a,b=major(h,j,0);return integral(a,0)+b
costs=[major(D,j,1)for j in range(1,4)];orig=[integral(t,0)+b for t,b in costs]
shapes=[v for v in combinations_with_replacement(range(9),10) if sum(v)<=8 and sum(v)>0];assert len(shapes)==66
prof=[]
for y in shapes:
 if sum(y)<7:prof.append([sum(r*t for r,t in zip(values(y,50),a.a))+b for a,b in costs])
 else:prof.append([(Q(18,19)*(19*p)**15)**j*G(y,j)+b for j,(a,b) in enumerate(costs,1)])
peak=[max(t)for t in zip(*prof)]
pr=[at0(D,j)for j in (2,3,4)];near=at0(Dr,2);four=integral(x*x,4)*L**4
print('alternate primitives',list(map(float,orig+peak+pr+[near,four])))
assert orig[0]-p<Q('0.00421') and 20*p*(orig[0]-p)+near/2<Q('.0113') and orig[0]<Q('.0582') and orig[1]<Q('.021')
assert all(u<=Q(v)for u,v in zip(pr+[four],['.081','.0645','.422','1.145']))
assert peak[0]+peak[1]<Q('.024') and max(peak[1]+peak[2],orig[2])<Q('.048')
assert max(2*orig[0]+orig[1],Q(1,20)+2*peak[0]+peak[1])<Q('.138') and max(orig[0]+2*orig[1]+orig[2],peak[0]+2*peak[1]+peak[2])<Q('.148')
ss=[tuple(sorted(y+(0,)*(10-len(y))))for y in [(2,),(3,),(2,1)]+[(1,)*r for r in range(2,11)]]
seed=max(Q(18,19)**2*(G(y,3)+(sum(k*k for k in y)-1)*G(y,2))/3 for y in ss);assert seed<Q('.035')
pi=Q(1,19);c=1-pi;un=c*(JJ[1][1]-1);den=1-20*pi+20*pi*un-190*pi*pi*un*un+pi**2*c**2*(380*JJ[2][1]-800*JJ[1][0]+400)/2
assert 0<den<(1+20*pi**3)/55 and pi+Q(1,20*55)/(1-Q('.285'))<p and 3*Q('.0582')+3*Q('.021')+orig[2]<Q('.285')
# Reprice the local proof with a second rounding convention and parity moment recurrence.
def up(u):return Q(-(-u.numerator*10**16//u.denominator),10**16)
def sqrt(u):
 k=Q(isqrt((u.numerator*10**32+u.denominator-1)//u.denominator-1)+1,10**16)if u else Q(0)
 assert k*k>=u;return k
z=p*20;xi=Q('.00421');Q0=Q('.081');m=Q('.0113');Daa=Q('.021');A0=Q('.0645');A4=Q('.422');C=Q('.138');Ca=Q('.148');Ai=Q('.0582');C2=Q('1.145');v=Q('.046')
B=2*m+A0;M=1+m;A=B+M;g0=z*Q('.024');gp=z*Q('.072');alpha=g0+gp;be=max(B,sqrt(m/20)+2*Q0+A0)
H=up(g0*M+gp*max(2*v,Daa+2*xi));rho=up(H+alpha*(1+be)+B*z*Ca)
V=up(p*19*v/(1-p*z));assert V>v
W=V+Ai;Vg=z*W;D2=190*p*p*v;ne=(Vg+(1+Q0)/4+19*v)/20;mid=max(V,(W+9*v)/10,ne-Q(1,80));exc=max(Q(0),W-mid)+20*max(Q(0),ne-mid)
H2=up(z*(A*mid+exc*max(v*v,Ai*(2*xi+Daa)))+D2*g0+z*(C*D2/2+Ca*V))
Kc=(sqrt(z*Vg*A)+sqrt(z*(2*C*D2+Ca*V)))**2/4
triangle=(Ai*C2*sqrt(Q0*A4)+2*C*Ca*D2)/4
square=v*Ca**2+C**2*((Vg-v)*Q0+(V-v)*20*Daa+3*D2/2)+9*C*Ca*V/4
bridge=z*(A*mid*((1+be)*alpha+z*B*(C+Ca))+H*exc*(1+be+B)*Ai)
K=up((sqrt(bridge)+z*sqrt(A*(triangle+square)))**2+H*Kc)
# Z_i = sum_{j even/odd} rho^j j^i. Obtain from j -> j+1.
Z=[[1/(1-rho**2),rho/(1-rho**2)]]
for i in [1,2]:
 known=[rho*sum(comb(i,l)*Z[l][1-e]for l in range(i))for e in [0,1]]
 Z.append([(known[e]+rho*known[1-e])/(1-rho**2)for e in [0,1]])
def tot(e,a,b):return Z[0][e]*a*a+2*Z[1][e]*a*b+Z[2][e]*b*b
masses=[A*H*t for t in Z[0]];seconds=[Z[0][e]*(D2*H*3/2+V*alpha*A)+tot(e,sqrt(A*H2),sqrt(A*K/rho))for e in [0,1]]
O,E=masses;E+=m;SO,SE=seconds;SE+=D2;c=M*(xi+Daa);a2=((xi+Daa)*D2+(xi+W-pi)*M)/4
fs=sum(tot(i,sqrt(H*a2)+sqrt(H2*c),sqrt(c*K/rho)) for i in [0,1]);ss=sum(tot(i,sqrt(H)+sqrt(H2),sqrt(K/rho))for i in [0,1])/20
u0=[xi*M,xi*sum(masses),c*H/(1-rho),H/(20*(1-rho))];u2=[xi*D2,xi*sum(seconds),fs,ss];r=[sum(u0),sum(sqrt(a*b)for a,b in zip(u0,u2)),sum(u2)]
P0,P1,P2=[19*p*t for t in r];R=1/(1-xi);U=19*R/20;lo=(1-xi)/19;psi=[U*(O+E),U*sqrt((O+E)*(SO+SE)),U*(SO+SE)]
# Work in factorial-scaled coefficients modulo x^3. Divide Gf by 1-V Pi directly.
def cv(a,b):return [sum(a[k]*b[j-k]for k in range(j+1))for j in range(3)]
b=1/(1-p**2);fr=[1/(1-p),b,b/2];mult=cv([1/(1-p),p*b,p*b/2],[P0,P1,P2/2]);assert mult[0]<1
x0=1-mult[0];g=cv(fr,[1/x0,mult[1]/x0**2,mult[2]/x0**2+mult[1]**2/x0**3])
sp=[1+psi[0],psi[1],psi[2]/2];Fmom=[z*t for t in cv(sp,g)];Ncorr=cv(Fmom,[r[0],r[0]+r[1],r[0]/2+r[1]+r[2]/2]);cost=2*z*cv(sp,[k-l for k,l in zip(g,fr)])[2]
Nbase=1+E+Ncorr[0];Nup=Nbase+O;assert 2-Nup>Q('.91') and SE+SO+2*Ncorr[2]<Q('.65') and 2*Fmom[2]<Q('2.1')
y=Q('1.29');a=y*p*b*R;beta=(1+lo-P0)/(1-lo*lo)
# Direct orbit check for every possible number of single and double axes.
odd=even=Q(0);pairs=0
for j in range(11):
 for k in range(11-j):
  T=j+2*k
  if not 1<=T<=19:continue
  B=2*max(Q(j),Q(10*(j+4*k)-T*T,9));assert B<=Q(40,9)*min(T,20-T);pairs+=1
  for w in (Q(0),Q(1,2)):
   odd=max(odd,w/2+a*T*(1-w-lo)+a*a*Q(20,9)*min(T,20-T));even=max(even,Q(20,9)*min(T,20-T)/(T*(1-w-p)))
odd=max(odd,Q(1,4));low=y*(beta-cost)-Nbase-even*a*E-odd*SO
high=min(y*(1-rate*(1-w-lo)-z*(psi[0]*fr[0]+sp[0]*(g[0]-fr[0])))-Nup*w for rate in [z*b,20*lo] for w in [Q(1,2),Q(2)])
assert low>Q('.00917') and high>Q('.04130') and rho<Q('.177') and K<Q('.042207')
for file,u in doc['source_sha256'].items():assert sha(base/file)==u
weighted=json.loads((base/'outputs/weighted-prefix-audit-2026-12-16.json').read_text());assert max(Q(weighted[k])for k in ('near_upper','far_upper'))<v
flat=lambda t:str(up(t));floor=lambda t:str(-up(-t))
answer=dict(critical_claim=False,analytic_assumptions='local marked majorants and NoBLE identities',sha256=sha(Path(__file__)),source=sha(certfile),positive_approach=True,cutoff=KK,polynomial_cells=checks,spatial_orbits=len(shapes),walk_origin=list(map(flat,orig)),walk_other=list(map(flat,peak)),walk_moments=list(map(flat,pr+[near,four])),seed=flat(seed),rho=flat(rho),K=flat(K),F2=flat(2*Fmom[2]),N2=flat(SE+SO+2*Ncorr[2]),Nlower=floor(2-Nup),axis_choices=pairs,low=floor(low),high=floor(high))
print('positive audit',answer);opt=argparse.ArgumentParser();opt.add_argument('--output',type=Path,default=base/'outputs/short-positive-audit-2026-12-16.json');args=opt.parse_args();args.output.write_text(json.dumps(answer,indent=2,sort_keys=True)+'\n')
