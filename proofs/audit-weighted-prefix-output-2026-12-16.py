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
certfile=base/'outputs/weighted-prefix-output-2026-12-16.json';doc=json.loads(certfile.read_text());assert not doc['critical_claim']
for f,u in doc['source_sha256'].items():assert sha(base/f)==u
assert sha(base/'proofs/check-weighted-prefix-output-2026-12-16.py')==doc['checker_sha256']
# Exact integer Bessel interleavings at the origin, then the old 2/k^5 tail bound.
K=384;count=[1]+[0]*K
for i in range(10):count=[sum(count[u]*comb(k,u)**2 for u in range(k+1))for k in range(K+1)]
ret=[Q(y*comb(2*i,i),400**i) for i,y in enumerate(count)]
assert Q(954,1000)**2>Q(10,11) and Q(954,1000)+16/sum(Q(11*256,120)**i/factorial(i)for i in range(61))<1
JJ={}
for j in range(1,4):
 bottom=sum(y*comb(2*i+j-1,j-1) for i,y in enumerate(ret));tail=Q(2,(5-j)*K**(5-j)*factorial(j-1))
 for u in range(1,j):tail*=2+Q(u,K)
 JJ[j]=[bottom,bottom+tail];a,b=map(Q,doc['SRW']['J'][j]);assert bottom<=a<=b<=bottom+tail
# Explicit expansion as (1-u^2)/(1-20*x*u+19*u^2)
p=Q(53978375397,10**12);L=Q(13,10);n=38
assert doc['length']==n and doc['threshold_l1']==7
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
# Derivative bounds supplied by scalar inputs. Check their transfer independently by binomial products.
exp=json.loads((base/'outputs/expanded-vx-2026-12-16.json').read_text());N=Q(13,20);Fmax=Q(21,10);m=Q(91,100)
for key,case in exp['scenarios'].items():
 dirs=case['directional'];values={k:Q(t) for k,t in dirs['numbers'].items()};u=[values['pi'+str(j)]for j in range(3)];w=[values['psi'+str(j)]for j in range(3)];w[0]+=1
 raw=[sum(Q(t[j])for t in dirs['raw_rows'])for j in range(3)]
 xi=[sum(comb(j,i)*raw[i] for i in range(j+1))for j in range(3)]
 def at(a,b,j):return sum(comb(j,i)*a[i]*b[j-i]for i in range(j+1))
 V=[1/(1-p),p/(1-p*p),p/(1-p*p)];g=[V[0],V[1]/p,V[2]/p];k=[at(V,u,j)for j in range(3)];assert k[0]<1
 for j in range(3):g[j]=(g[j]+sum(comb(j,i)*k[i]*g[j-i]for i in range(1,j+1)))/(1-k[0])
 f=[20*p*at(w,g,j)for j in range(3)]
 assert f[2]<Fmax and at(f,xi,2)+Q(case['inputs']['QD'])+sum(Q(r[1]) for r in case['rows'])<N
 assert 1-(values['me']+Q(case['odd_mass'])+at(f,xi,0))>m
b=L/m*(N*(1+(-1)*x)+L*Fmax);a=b*(1+Q(1,5)*Fmax*L/m*(1+x))
# Different basis: convert any rational expression to powers of g=1-delta.
@lru_cache(None)
def gp(i):return sum(comb(i,2*j)*ret[j]for j in range(i//2+1))
def integral(P,j):
 a=P.a;den=lcm(*(u.denominator for u in a));t=[int(u*den)for u in a];r=Q(0)
 for i in range(len(a)):
  c=Q((-1)**i*sum(comb(k,i)*t[k] for k in range(i,len(a))),den)
  if c:r+=c*(gp(i-j)if i>=j else JJ[j-i][int(c>0)])
 return r
# Certify P+10^-12>=0 in variable x^2 by dyadic subdivision.
checks=0;slack=Q(1,10**12)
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
T=absint(H*q,L,1);WH=absint(q*H.D()*x,L,1)+absint(q*H.D().D(),Y*L,1)
def vr(h,power,mult):return absint(h*x*q.D(),mult*L,power)+absint(h*q.D().D(),mult*L*Y,power)+absint(h*q.D(),2*mult*b*Y,power+1)+absint(h*q,mult*a,power+1)
V0=vr(H,1,Q(1));V1=vr(q,2,L)
E1=integral(q.D()*q.D()*Y*L**2,2);E2=integral(q*q*b*b*Q(1,10)*(1+x),3);Mv=integral(q*q*L**2,2)
def root(a):
 den=10**19;return Q(1+isqrt(a.numerator*den**2//a.denominator),den)
EV=(root(E1)+root(E2))**2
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
P1=x*H*H.D();P2=H*H.D().D()*Q(1,20)
def shift(y,i,k):return tuple(sorted([abs(t+k*(j==i))for j,t in enumerate(y)]))
def coeff(P,y):return sum(v*r for v,r in zip(P.a,values(y,76)))
def exact(y):
 # |grad delta|^2=(1-Dhat(2k))/20.
 return coeff(P1,y)-coeff(P2,y)+sum(coeff(P2,shift(y,i,k))for k in [-2,2]for i in range(10))/20
@lru_cache(None)
def G(y,j):
 M=128;u=values(y);tail=JJ[j][1]-sum(comb(2*i+j-1,j-1)*ret[i]for i in range(M//2+1))
 if sum(y)%2:tail=(tail+Q(M+j,M+1)*(tail+comb(M+j-1,j-1)*ret[M//2]))/2
 return sum(t*comb(i+j-1,j-1)for i,t in enumerate(u))+tail
allshapes={tuple(sorted((0,)*(10-len(r['shape']))+tuple(r['shape']))):r for r in doc['near']+doc['far']};assert len(allshapes)==67
shapes={y for y in combinations_with_replacement(range(9),10) if 2<=sum(y)<=8 or (sum(y)>8 and y[-1]<=1)};assert set(allshapes)==shapes
near={};far={}
for y,r in allshapes.items():
 w=sum(t*t for t in y)
 if sum(y)<7:
  h=exact(y);assert 0<=Q(r['head'])-h<Q(1,10**21)
  near[y]=h+2*WH+w*T+2*root(w*WH*T)+EV+w*Mv/2
 else:
  h=(19*p)**74*Q(18,19)**2*(G(y,3)+(w-1)*G(y,2))/3;far[y]=h+WH+V0+V1
assert max(near.values())<Q(46,1000) and max(far.values())<Q(35,1000)
def ceil(a):return str(Q(1+(a.numerator*10**12//a.denominator),10**12))
summary=dict(critical_claim=False,scalar_input_assumed=True,independent_walk_cutoff=K,near_upper=ceil(max(near.values())),far_upper=ceil(max(far.values())),near_shapes=len(near),far_shapes=len(far),dyadic_cells=checks,certificate=sha(certfile),audit=sha(Path(__file__)))
ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=base/'outputs/weighted-prefix-audit-2026-12-16.json');args=ap.parse_args();args.output.write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n');print(summary)
