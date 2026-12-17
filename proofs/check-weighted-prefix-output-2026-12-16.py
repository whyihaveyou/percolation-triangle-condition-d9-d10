"""Conditional d=10 weighted output, checked with rational arithmetic. No critical claim."""
from pathlib import Path
from math import comb,isqrt,lcm,factorial
from fractions import Fraction as F
from functools import lru_cache
import sys, json, argparse, hashlib
if not __debug__:raise RuntimeError('enable assertions')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parents[1];sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();pins={}
def read(name):
 f=root/name;pins[name]=sha(f);a=json.loads(f.read_text());assert a['critical_claim'] is False;return a
report=read('outputs/expanded-vx-2026-12-16.json');audit=read('outputs/expanded-vx-audit-2026-12-16.json')
assert audit['certificate']==pins['outputs/expanded-vx-2026-12-16.json']
for file,h in report['source_sha256'].items():assert sha(root/file)==h
for file,h in [('proofs/check-expanded-vx-2026-12-16.py',report['checker_sha256']),('proofs/audit-expanded-vx-2026-12-16.py',audit['audit'])]:
 assert sha(root/file)==h;pins[file]=h
P=F(53978375397,10**12);d=10;n=20;L=F(13,10);z=n*P;N2=F(13,20);F2=F(21,10);nm=F(91,100);h=38;R=7
assert P==F(report['unweighted']['p'])
unit=10**21
def up(a):return F(-(-a.numerator*unit//a.denominator),unit)
def rt(a):
 r=F(isqrt(a.numerator*unit**2//a.denominator),unit)
 if r*r<a:r+=F(1,unit)
 assert r*r>=a and (not r or (r-F(1,unit))**2<a);return r
# M0,M1,M2 product majorant for a convolution of kernels

def prod(a,b):return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+2*a[1]*b[1]+a[2]*b[0]]
scalars={}
for key,obj in report['scenarios'].items():
 v=obj['directional'];a={k:F(w)for k,w in v['numbers'].items()};raw=[sum(F(w[j])for w in v['raw_rows'])for j in range(3)]
 raw[1]=min(raw[1],F(isqrt((raw[0]*raw[2]).numerator*10**54//(raw[0]*raw[2]).denominator)+1,10**27))
 X=[raw[0],raw[1]+raw[0],raw[2]+2*raw[1]+raw[0]];pi=[a['pi'+str(i)]for i in range(3)];psi=[a['psi'+str(i)]for i in range(3)];psi[0]+=1
 g00=1/(1-P);g01=1/(1-P*P);K0,K1,K2=prod([g00,P*g01,P*g01],pi);assert 0<K0<1
 g0=g00/(1-K0);g1=(g01+K1*g0)/(1-K0);g2=(g01+K2*g0+2*K1*g1)/(1-K0)
 FF=[z*r for r in prod(psi,[g0,g1,g2])];NC=prod(FF,X);Nactual=F(obj['inputs']['QD'])+sum(F(w[1])for w in obj['rows'])+NC[2];Nmin=2-a['base']-F(obj['odd_mass'])
 assert Nactual<N2 and FF[2]<F2 and Nmin>nm
 scalars[key]=dict(F_moments=list(map(up,FF)),Nsecond=up(Nactual),Nlower=-up(-Nmin),Xi_origin=list(map(up,X)),inverse=list(map(up,[g0,g1,g2])))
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
dg=scale(L/nm,add(scale(N2,G),[L*F2]));dl=mul(dg,add(one,scale(2*F2*L/(nm*d),[1,1])))
# Integer walk counts for any shape, by inserting the last coordinate.
@lru_cache(None)
def count(shape,N):
 if not shape:return (1,)+(0,)*N
 u=count(shape[:-1],N);a=shape[-1]
 return tuple(sum(comb(m,j)*comb(j,(j+a)//2)*u[m-j]for j in range(a,m+1,2))for m in range(N+1))
M=128;orig=count((0,)*d,M);mom=[F(v,n**j) for j,v in enumerate(orig)]
# Scaled Bessel-product recurrence with simultaneous floor bounds. Exact tail for J_1..J_3.
K=8192;T=10**60;v=[T]+[0]*d;S=[0]+[T]*3
for s in range(1,2*K+1):
 v=[s*((d-i)*(v[i+1]if i<d else 0)+i*v[i-1])//(d*(s+i)) for i in range(d+1)]
 if s<=M:assert v[0]<=T*mom[s]<=v[0]+s
 if s%2==0:
  for j in range(1,4):S[j]+=comb(s+j-1,j-1)*v[0]
assert F(954,1000)**2>F(10,11) and F(954,1000)+16/sum(F(11*256,120)**i/factorial(i)for i in range(61))<1
J=[[F(1),F(1)]]
for j in range(1,4):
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
# Integer Bernstein coefficients on 32 subintervals of [0,1] in delta^2.
B=32;bc=0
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
# V=Q*t. Uniform bounds for Psi_HV, W_HV, W_VH, W_VV.
AV=absolute('mixed_mass',mul(H,Q),1,[L]);AH=absolute('mixed_head_d1',mul(x,der(H),Q),1,[L])+absolute('mixed_head_d2',mul(der(der(H)),Q),1,scale(L,Y))
def weighted_v(Bpol,j,factor,label):
 return (absolute(label+'_q1',mul(Bpol,x,der(Q)),1+j,[factor*L])+absolute(label+'_q2',mul(Bpol,der(der(Q))),1+j,scale(factor*L,Y))+
  absolute(label+'_cross',mul(Bpol,der(Q)),2+j,scale(factor*2,mul(Y,dg)))+absolute(label+'_lap',mul(Bpol,Q),2+j,scale(factor,dl)))
VH=weighted_v(H,0,F(1),'VH');VV=weighted_v(Q,1,L,'VV')
Agrad=up(L**2*integ(mul(der(Q),der(Q),Y),2));Bgrad=up(integ(mul(Q,Q,dg,dg,[1,1]),3)/d);Bmass=up(L**2*integ(mul(Q,Q),2));Egrad=up((rt(Agrad)+rt(Bgrad))**2)
# Physical short head on canonical signed-permutation representatives, with exact Laplacian.
A=prim(prim(mul(H,der(der(H)))));J1=mul(x,add(mul(H,der(H)),scale(-1,der(A))))
def shapes(length,ma=100,l=d):
 if length==0:yield ();return
 if l:
  for a in range(min(length,ma),0,-1):
   for v in shapes(length-a,a,l-1):yield (a,)+v
near=[];far=[]
for level in range(2,R):
 for shape in shapes(level):
  sq=sum(t*t for t in shape);Phead=add(J1,scale(sq,A));u=count(shape+(0,)*(d-len(shape)),M)
  head=sum(a*F(b,n**k)for k,(a,b)in enumerate(zip(Phead,u)));assert head>0
  mix=up(2*AH+sq*AV+2*rt(sq*AV*AH));tail=up(Egrad+sq*Bmass/2)
  near.append(dict(shape=shape,head=up(head),mixed=mix,tail=tail,total=up(head)+mix+tail))
# Every far shape descends by 2 until it reaches l1=R,R+1 or all coordinates have magnitude <=1.
fac=(19*P)**(2*h-2);c=F(18,19)
for level in range(R,max(d,R+1)+1):
 for shape in (shapes(level) if level<=R+1 else [(1,)*level]):
  sq=sum(t*t for t in shape);u=count(shape+(0,)*(d-len(shape)),M);gs=[]
  for j in [2,3]:
   coeff=lambda t:comb(t+j-1,j-1);tail=J[j][1]-sum(coeff(t)*mom[t]for t in range(0,M+1,2));assert tail>0
   if level%2:tail=(F(M+j,M+1)*(tail+coeff(M)*mom[M])+tail)/2
   gs.append(sum(F(coeff(t)*u[t],n**t)for t in range(M+1))+tail)
  head=up(fac*c*c*(gs[1]+(sq-1)*gs[0])/3)
  far.append(dict(shape=shape,head=head,mixed=AH+VH,tail=VV,total=head+AH+VH+VV))
upper=max(r['total']for r in near+far)
for tag,vs in [('near',near),('far',far)]:
 r=max(vs,key=lambda a:a['total']);print(tag,len(vs),r['shape'],*(float(r[k])for k in ['head','mixed','tail','total']),flush=True)
assert upper<F(1,20)
result=dict(critical_claim=False,analytic_NoBLE_inputs_assumed=True,standalone_sufficient_conditions=dict(d=d,p_max=P,lower_N=nm,N_second=N2,F_second=F2,L=L),scalar_handoff=scalars,
  length=h,threshold_l1=R,SRW=dict(J=J,cutoff=K,precision=T),bernstein_count=bc,absolute_terms=records,
  gradient=dict(head=Agrad,scalar=Bgrad,energy=Egrad,mass=Bmass),near=near,far=far,upper=upper,checker_sha256=sha(Path(__file__)),source_sha256=pins)
ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=root/'outputs/weighted-prefix-output-2026-12-16.json');args=ap.parse_args()
args.output.write_text(json.dumps(result,sort_keys=True,indent=2,default=str)+'\n')
