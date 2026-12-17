"""Independent walk and space checks for d=9. No input from the first computation.
Integer interleavings, binomial basis change, dyadic Bernstein tests, shifted Laplacian.
The main route uses return integrals only up to order three. J4 is for a comparison.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from math import factorial,comb,isqrt,lcm,prod
from itertools import combinations_with_replacement
import argparse,json,hashlib,sys
if not __debug__:raise RuntimeError('enable assertions')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
d=9;n=2*d;p=Q(3,50);pi=Q(1,17);c=1-pi;L=Q(13,10);z=n*p
ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=base/'outputs/nine-space-audit-2026-12-16.json');args=ap.parse_args()
S=10**16
def up(x):return Q(-(-x.numerator*S//x.denominator),S)
def sqrt(x):
 v=Q(isqrt((x.numerator*S*S+x.denominator-1)//x.denominator-1)+1,S) if x else Q(0)
 assert v*v>=x;return v
# Sum_{a1+...+ad=k} multinomial(k;a)^2. Save the 8-dimensional row for the axial count.
K=400
binrows=[]
for k in range(K+1):
 row=[1]
 for j in range(1,k+1):row.append(row[-1]*(k+1-j)//j)
 binrows.append([b*b for b in row])
v=[1]+[0]*K
for dim in range(1,d+1):
 v=[sum(r*s for r,s in zip(v,row))for row in binrows]
 if dim==d-1:ret8=[a*comb(2*i,i)for i,a in enumerate(v)]
ret=[Q(a*comb(2*i,i),n**(2*i))for i,a in enumerate(v)]
assert Q(954,1000)**2>Q(10,11) and Q(954,1000)+16/sum(Q(11*256,120)**i/factorial(i)for i in range(61))<1
# Use upward errors at a different cutoff and a different precision.
N=102400;assert isqrt(N)**2==N;scale=10**43;arr=[scale]+[0]*d;running=[0]+[scale]*4
for j in range(1,2*N+1):
 old=arr;arr=[]
 for i in range(d+1):
  a=(i*old[i-1] if i else 0)+((d-i)*old[i+1] if i<d else 0)
  arr.append(-((-j*a)//(d*(j+i))))
 if j%2:continue
 if j<=2*K:assert arr[0]-j<=scale*ret[j//2]<=arr[0]
 for i in range(1,5):running[i]+=comb(j+i-1,i-1)*arr[0]
JJ={}
for j in range(1,5):
 def tail(m):return Q(2,(Q(d,2)-j)*isqrt(m)**(d-2*j)*factorial(j-1))*(2+Q(j,m))**(j-1)
 lo=sum(y*comb(2*i+j-1,j-1) for i,y in enumerate(ret));hi=lo+tail(K)
 a=Q(running[j]-(2*N+4)**(j+1),scale);b=Q(running[j],scale)+tail(N)
 assert lo<=a<=b<=hi;JJ[j]=a,b
# Independent axial sum by choosing steps in the last coordinate. Only even lengths.
axis=JJ[3][1]
for i in range(K+1):
 off=sum(comb(2*i,2*j)*comb(2*j,j+8)*ret8[i-j]for j in range(8,i+1))
 axis-=comb(2*i+2,2)*(ret[i]-Q(off,n**(2*i)))
print('axis',float(axis),'J',[(j,float(u))for j,(l,u)in JJ.items()],flush=True)
# Rebuild the seed. Denominator of inverse susceptibility is bounded by a quadratic in the two return values.
J,Ju=JJ[1];U=JJ[2][1];assert c*J>1
nu1=c*(Ju-1)*(1+pi*pi)+pi-pi**3-2*pi*c*(c*J+pi)/(1-pi*pi);nu=pi+c*nu1
pair=c**2/(1-pi*pi)**2*(n*(n-1)*c*c*U-2*n*(n-(n-1)*pi)*J+n*n-n*(n-1)*(c*J-1)**2)
den=1-n*pi/(1+nu)+pi*pi*pair/2
assert 0<den<1/Q('70.90959')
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
 for u in range(j//2+1):a[j-2*u]=comb(j-u,u)*(1-n)**u*n**(j-2*u)
 return Poly(a or [0])
x=Poly([0,1]);g=1+(-1)*x;Y=Q(1,d)*(1+(-1)*x*x)
nb=[(F(j)+(-1)*F(j-2))*p**j for j in range(39)]
assert all(sum(b.a)==n*(n-1)**(i-1)*p**i for i,b in enumerate(nb)if i)
# Different basis: convert any rational expression to powers of g=1-delta.
@lru_cache(None)
def gp(i):return sum(comb(i,2*j)*ret[j]for j in range(i//2+1))
def integral(P,j):
 a=P.a;den=lcm(*(u.denominator for u in a));t=[int(u*den)for u in a];r=Q(0)
 for i in range(len(a)):
  c=Q((-1)**i*sum(comb(k,i)*t[k] for k in range(i,len(a))),den)
  if c:r+=c*(gp(i-j)if i>=j else JJ[j-i][int(c>0)])
 return r
# Certify P+10^-8>=0 in variable x^2 by dyadic subdivision.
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
 split(first,12)
def absint(P,C,j,collect=False):
 v=P.a;prove(v[::2]);prove(v[1::2]);a=Poly([0 if i%2 else z for i,z in enumerate(v)]);b=Poly([0 if i%2 else z for i,z in enumerate(v[1:])]or [0]);poly=(a+(1+x*x)*b*Q(1,2)+4*slack)*C
 if collect:terms.append(poly*prod([g]*(3-j),start=Poly(1)))
 return integral(poly,j)
# Fourier coefficients by integer exponential generating series on each orbit.
@lru_cache(None)
def values(loc,N=180):
 s=sum(loc);v=[1]+[0]*N
 for c in loc:
  u=[0]*(N+1)
  for j in range(c,N+1,2):
   for i in range(N-j+1):u[i+j]+=v[i]*comb(i+j,j)*comb(j,(j+c)//2)
  v=u
 return [Q(t,n**i)for i,t in enumerate(v)]
@lru_cache(None)
def G(y,j):
 M=180;u=values(y);tail=JJ[j][1]-sum(comb(2*i+j-1,j-1)*ret[i]for i in range(M//2+1))
 if sum(y)%2:tail=(tail+Q(M+j,M+1)*(tail+comb(M+j-1,j-1)*ret[M//2]))/2
 return sum(t*comb(i+j-1,j-1)for i,t in enumerate(u))+tail
# Apply a uniform 10^-8 shift majorant (verified by de Casteljau) in all tail terms.
from math import prod
H=sum(nb[:16]);q=nb[16];D=H+(-1);Dr=D+(-z)*x
def raised(h,i):return prod([h]*i, start=Poly(1))
def major(h,j,step):
 head=raised(x,step)*raised(h,j);tail=sum(comb(j,i)*absint(raised(x,step)*raised(h,j-i)*raised(q,i),L**i,i)for i in range(1,j+1))
 return head,tail
def at0(h,j):
 a,b=major(h,j,0);return integral(a,0)+b
costs=[major(D,j,1)for j in range(1,4)];orig=[integral(t,0)+b for t,b in costs]
shapes=[v for v in combinations_with_replacement(range(11),d) if sum(v)<=10]
pr={}
for y in shapes:
 if not 1<=sum(y)<=8:continue
 if sum(y)<7:pr[y]=[sum(r*t for r,t in zip(values(y,50),a.a))+b for a,b in costs]
 else:pr[y]=[(c*((n-1)*p)**15)**j*G(y,j)+b for j,(a,b)in enumerate(costs,1)]
peak=lambda i,k:max(v[i] for sh,v in pr.items() if sum(sh)>=k)
ex=pr[(0,)*(d-1)+(1,)];rx=[peak(i,2)for i in range(3)];f1=peak(0,3)
qa,A0,A4=[at0(D,j)for j in (2,3,4)];rem=at0(Dr,2);ep=orig[0]-p;m=z*ep+rem/2
ai=p+(1-p)*ep;cut=3*ai+3*orig[1]+orig[2];pmax=pi+(1-pi)*den/(n*(1-cut))
assert cut<Q('0.36520') and pmax<p
slist=[tuple(sorted(y+(0,)*(d-len(y))))for y in [(2,),(3,),(2,1)]+[(1,)*r for r in range(2,d+1)]]
def wg(y):return c*c*(G(y,3)+(sum(k*k for k in y)-1)*G(y,2))/3
seed=max(wg(y)for y in slist);assert seed<Q('.051') and c*c*(JJ[3][1]-JJ[2][0])/3<Q('.138')
print('profile',*[float(t)for t in orig+ex+rx+[f1,qa,A0,A4,rem,ep,m,ai,cut,pmax]],flush=True)
profile=dict(origin=list(map(up,orig)),nearest=list(map(up,ex)),rest=list(map(up,rx)),far1=up(f1),qa=up(qa),A0=up(A0),A4=up(A4),remote=up(rem),eps=up(ep),m=up(m),Ai=up(ai),cut=up(cut),pmax=up(pmax),seed=up(seed),seed_chi=-up(-1/den))
# Weighted spatial output. A different absolute-value slack applies to every term.
slack=Q(1,10**14);terms=[];H=sum(nb[:38]);q=nb[38];M=Q(9,10);v=Q(12,5);u=Q(7,10)
b=L/M*(u*g+L*v);a=b*(1+2*v*L/(M*d)*(1+x))
T=absint(H*q,L,1);WH=absint(q*H.D()*x,L,1,True)+absint(q*H.D().D(),Y*L,1,True)
for h,power,mult in [(H,1,Q(1)),(q,2,L)]:
 for pol,coef,j in [(h*x*q.D(),mult*L,power),(h*q.D().D(),mult*L*Y,power),(h*q.D(),2*mult*b*Y,power+1),(h*q,mult*a,power+1)]:absint(pol,coef,j,True)
MV=integral(q*q*L**2,2);u1=integral(q.D()*q.D()*Y*L**2,2);u2=integral(q*q*(L**3*v+L**2*u*g+2*L*u*Y*b)*Q(1,M),3)
u3=absint(q*x*q.D(),L**2,2)+absint(q*q.D().D(),Y*L**2,2);ev=(u1+u2+2*u3)/3
assert len(terms)==10;total=sum(terms);raw=integral(total,3)
# Dyadic positive polynomial check, P_+ a little larger than in the first calculation.
cap=Poly([Q(1,10**7)]+[0]*80)
for i,w in [(36,22),(38,26),(78,25),(80,5)]:cap.a[i]=Q(w)
slack=Q(0);prove(((cap+(-1)*total)*(1+x)*(1+x)*(1+x)).a[::2]);mass=integral(cap,3)
assert min(cap.a)>=0 and raw>0
# Shift k -> 2k in Dhat to implement the square gradient exactly.
P1=x*H*H.D();P2=H*H.D().D()*Q(1,2*d)
def shift(y,i,k):return tuple(sorted([abs(t+k*(j==i))for j,t in enumerate(y)]))
@lru_cache(None)
def coeff(pol,y):return sum(v*r for v,r in zip(pol.a,values(y,76)))
def exact(y):return coeff(P1,y)-coeff(P2,y)+sum(coeff(P2,shift(y,i,k))for k in [-2,2]for i in range(d))/n
def extra(w):return 2*WH+w*T+2*sqrt(w*T*WH)+ev+w*MV/2
near={};far={}
for y in shapes:
 if sum(y)<9:near[tuple(reversed([j for j in y if j]))]=exact(y)+extra(sum(j*j for j in y))
 else:far[y]=((n-1)*p)**74*wg(y)
assert len(far)==71 and len(near)==67
mid=max(far.values())+extra(143);outer=max(far.values())+sqrt(raw*(mass+7*sum(cap.a)*axis)/8)
spatial=[near[sh]for sh in [(),(1,),(2,),(1,1)]]+[max(max(t for s,t in near.items() if sum(s)>=3),mid,outer)]
print('space',list(map(float,spatial)),float(mid),float(outer),'dyadic cells',checks,flush=True)
assert all(a<Q(b)for a,b in zip(spatial,['.139','.138','.06251','.0732','.071']))
report=dict(critical_claim=False,scope='independent checks of conditional space estimates, including seed',source=sha(Path(__file__)),profile=profile,returns={i:[-up(-l),up(u)] for i,(l,u)in JJ.items()},axis=up(axis),exact_pairs=K,upward_pairs=N,axis_steps=2*K,cells=checks,space=list(map(up,spatial)),near=len(near),far=len(far),middle=up(mid),outer=up(outer),energy=up(ev),tail_mass=up(mass),raw=up(raw))
args.output.write_text(json.dumps(report,default=str,sort_keys=True,indent=2)+'\n')
