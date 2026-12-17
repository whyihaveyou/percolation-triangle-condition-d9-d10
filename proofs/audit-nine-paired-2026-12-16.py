"""Reprice the two sign classes by parity recurrences and characters of C2.
Uses only the independent spatial audit. Includes a three-integral variant and a loose control.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, isqrt
import json,hashlib,argparse
if not __debug__:raise RuntimeError('enable assertions')
base=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
space=base/'outputs/nine-space-audit-2026-12-16.json';doc=json.loads(space.read_text());assert not doc['critical_claim']
assert doc['source']==sha(base/'proofs/audit-nine-space-2026-12-16.py')
profile=doc['profile'];assert Q(profile['pmax'])<Q(3,50)
unit=10**15
def hi(x):return Q(-((-x.numerator*unit)//x.denominator),unit)
def lo(x):return -hi(-x)
def rt(x,j=2):
 t=(x.numerator*unit**j+x.denominator-1)//x.denominator
 if j==2:k=1+isqrt(t-1)if t else 0
 else:
  l,k=-1,1
  while k**j<t:k*=2
  while k>l+1:
   a=(k+l)//2
   if a**j<t:l=a
   else:k=a
 assert k**j>=t and (k==0 or (k-1)**j<t)
 return Q(k,unit)
P=Q(3,50);p=Q(1,17);n=18;d=9;z=n*P;L=Q('1.30');y=Q('1.299');split=Q('.54')
Vg,W1,v2,v,r=map(Q,['.139','.138','.06251','.0732','.071']);assert all(Q(a)<b for a,b in zip(doc['space'],[Vg,W1,v2,v,r]))
o1,o2,o3=map(Q,profile['origin']);e1,e2,e3=map(Q,profile['nearest']);r1,r2,r3=map(Q,profile['rest']);f1=Q(profile['far1'])
qa,A0=map(Q,[profile['qa'],profile['A0']]);eps=o1-P;Ai=P+(1-P)*eps;m=z*eps+Q(profile['remote'])/2
b1,b2,b3=map(max,[(e1,r1),(e2,r2),(e3,r3)])
Cs=max(2*Ai+o2,1/Q(n)+2*b1+b2);Ca=max(Ai+2*o2+o3,b1+2*b2+b3);Co=max(e1+2*e2+e3,r1+2*r2+r3)
B=A0+2*m;M=1+m;A=B+M;l=1-(1-p)*(1-p**3)**(n-2);l2=1-(1-p*p)**2;dl=l*2*((n-2)*l2+p*p)
ra=z*r1;rb=z*(r1+r2);assert ra<=Ai and rb<=o2 and Co<=Ca
phi=max(2*eps+o2,2*ra+rb);jstar=max(Ai*(2*eps+o2),ra*(2*ra+rb));jc=max(m,eps+o2,ra+rb)
assert max(Ai*(eps+o2),ra*(ra+rb))<=m
G0=z*max(o2,e1+e2-l*l,r1+r2);G1=G0+z*max(o3-n*l**3,e2+e3-l*dl-l*l,r2+r3);alpha=G0+G1
be=max(B,eps+2*o2+o3,ra+2*rb+z*(r2+r3));qD=z*(Co*(B-m)+Ca*m);q=alpha*(1+be)+qD
H=G0*M+G1*phi;rho=q+H;assert 0<rho<1
Vn=W1-l;Qp=max(Vn,v);Vt=max(Vn-dl/4,r,v-2*l2-p*p,v2-5*p*p);QD=comb(n,2)*P*P*v
Xa=max(v-(l2+l*l)/2,v2-3*(2*p*p+l*l)/4)
Hn=(Vg+(1+qa)/4+(n-1)*Xa)/n;hb=max(r,(2*W1+(n-2)*r)/n,(3*Xa+(n-3)*r)/n,Hn-1/Q(4*n))
assert Vn<hb and 0<Vt<Vg and v<Ai*rt(Q(2))
exc=max(Q(0),W1-hb)+n*max(Q(0),Hn-hb)
H2=z*(hb*A+exc*jstar)+QD*(G0+z*Cs/2)+Vt*G1
Kr=z*(rt(Vg*A)+rt(2*Cs*QD+Ca*Qp))**2/4
I=1/Q(n)+3*b1+3*b2+b3;J=1+3*qa+A0;G3=A0+2*(1-(1-P)**n)*qa
od=z*z*(Qp*I*rt(J*G3**2,3)+2*Cs*Ca*QD)/4
oe0=z*z*(Qp*Cs*Ca/4+Cs**2*QD/2)
oe=oe0+z*z*(Vt*Ca*(2*Cs+Ca)+Cs**2*((Vg-Vt)*qa+QD))
# Bridge squares split by channel. The exceptional 0/0 term vanishes for this box.
bfree=z*(hb*alpha*A+exc*Ai*H);bd=z*B*(hb*z*(Cs+Ca)*A+exc*Ai*H);be0=jc*bfree
K=bfree*(1+be)+bd+A*(od+oe)+Kr*H+2*(rt(bd*A*od)+rt(be0*A*oe0))
Tm=rt(1+qa);Cb=rt(1/Q(n)+2*e1+e2);R=(1+B+be)*rt(Vg*qa);R0=Tm*(1+be)+rt(qa)*B;bc=max(Ai,1/Q(n)+e1,r1)
bridge=(q+z*max((1+Ai)*R,Ai*(Tm+Cb)*R0+(Ai+bc)*R))/2
Db=max(qa/n,o2*rt(Q(d))/n);Dp=max((1+qa)/n,(2*Ai+o2)*rt(Q(d))/n);ellb=max(e1,r1*2,7*f1,v*7/36)
jh=z*(M*(Db+ellb)+Dp*B+Ai*bc*A+(3/Q(n)+ellb)*Ai*B)/2
qI=qD+alpha*jc;kI=A*(od+oe0);u=bridge+rt(H*Kr)
crossH=u*jh+rt(qI*kI*H2);crossT=u*(u*H+rt(qI*kI*H))+rt(qI*kI*K*rho)
# Direct moments on even/odd j. Z[power][parity] is the sum of j^power * rho^j.
Z=[[1/(1-rho**2),rho/(1-rho**2)]]
for power in [1,2]:
 Rhs=[rho*sum(comb(power,k)*Z[k][1-i]for k in range(power))for i in [0,1]]
 Z.append([(Rhs[i]+rho*Rhs[1-i])/(1-rho**2)for i in [0,1]])
def sumsq(i,a,b):return a*a*Z[0][i]+2*a*b*Z[1][i]+b*b*Z[2][i]
cc=M*(eps+o2);a2=((eps+o2)*QD+M*(eps+Vn))/4
# In the exponential generating series the quadratic coefficient equals M2/2.
def mul(a,b):return [sum(a[i]*b[k-i]for i in range(k+1))for k in range(3)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(c,a):return [c*j for j in a]
def moments(mass,second):return [mass,rt(mass*second),second/2]
def quotient(top,bot):
 a,b,c=bot;assert a>0;inv=[1/a,-b/(a*a),(b*b-a*c)/(a**3)]
 ans=mul(top,inv);assert mul(ans,bot)==top;return ans
one=[Q(1),Q(0),Q(0)];ell=1/(1-P*P);mu=p*(1-eps);beta=1/(1-mu);ay=y*ell*P
assert 0<mu<P<1-split and split*beta<1
# Check the variance upper bound by counting the three types of axes independently.
penalty=Q(0);even=Q(0);cases=0
for double in range(d+1):
 for single in range(d-double+1):
  t=2*double+single
  if t==n:continue
  coeff=Q((4*double+single)*d-t*t,d-1);var=Q(2*n,d-1)*min(t,n-t)
  assert 2*max(coeff,single)<=var
  if t:even=max(even,var/(2*t*(1-split-P)))
  for g in (Q(0),split):penalty=max(penalty,g/2+ay*t*(1-g-mu)+ay*ay*var/2)
  cases+=1
assert cases==54

def price(hcost,tcost):
 bs=[];ds=[]
 for sign in [0,1]:
  i=1-sign
  m0=(m if sign==0 else Q(0))+Z[0][i]*A*H
  m2=(QD if sign==0 else Q(0))+Z[0][i]*(A*H2+3*QD*H/2+Vt*alpha*A)+A*Z[1][i]*(K+2*hcost)/rho+A*(Z[2][i]-Z[1][i])*tcost/(rho*rho)
  bs.append(moments(m0,m2))
  d0=eps*m0+(eps if sign==0 else Q(0))+(cc+1/Q(n))*H*Z[0][i]
  d2=eps*m2+sumsq(i,rt(a2*H)+rt(cc*H2),rt(cc*K/rho))+sumsq(i,rt(H)+rt(H2),rt(K/rho))/n
  ds.append(moments(d0,d2))
 chars=[]
 for h in [1,-1]:
  b=add(bs[0],scale(h,bs[1]));dd=add(ds[0],scale(h,ds[1]))
  kernel=scale(ell,[P+h,P,P/2]);Y=mul(dd,kernel)
  chars.append(quotient(add(b,scale(z,Y)),add(one,scale((1-n)*P,Y))))
 assert chars[0][0]>sum(v[0]for v in bs)
 plus,minus=[scale(Q(1,2),add(chars[0],scale(i,chars[1])))for i in (1,-1)]
 assert all(x>0 for x in plus+minus)
 mass,j1,n2half=chars[0];n2=2*n2half;fl=ell*(z+(n-1)*P*(mass+2*j1+n2*(1+P)))
 assert (n-1)*P*mass<n*mu
 low=y*beta-1-(1+ay*even)*plus[0]-2*penalty*minus[2]
 high=[]
 for g in (split,1-mu,Q(2)):
  baseV=(z*ell if g<=1-mu else n*mu)*(1-g-mu)
  high.append(y*(1-baseV-(n-1)*P*mass/(1-P))-g*(1+mass))
 pair=[[hi(a),hi(b),hi(2*c)]for a,b,c in [plus,minus]]
 return dict(cross_terminal=hi(hcost),cross_middle=hi(tcost),N_lower=lo(1-mass),N2=hi(n2),F2=hi(fl),low=lo(low),high=list(map(lo,high)),pair=pair)
new=price(crossH,crossT);uncentered=price(rt(K*H2*rho),K*rho)
assert uncentered['low']<0
# Only the following variant uses the fourth return integral through profile['A4'].
Ct0=Cs+Ca;Ct1=max(1/Q(n)+3*e1+3*e2+e3,3*r1+3*r2+r3);assert Ct0>=Ct1
Fm=2*rt(m*QD)+rt(Vg*Q(profile['A4']));Fp=max(rt(m*QD),Ai*(Ai+rt(Qp*o2)))
jrow=u+z*(Ct1*Fm+(Ct0-Ct1)*Fp)/2;old=price(jrow*jh,jrow*jrow*H)
for t in (old,new):
 print({key:float(t[key])for key in ('N_lower','N2','F2','low')},min(map(float,t['high'])))
 assert t['N_lower']>Q('.90') and t['N2']<Q('.7') and t['F2']<Q('2.40') and t['low']>Q('.0235') and min(t['high'])>Q('.035')
keys='q H rho H2 Kr K qI kI u jh penalty even bridge'.split();env=locals().copy()
result=dict(critical_claim=False,scope='conditional audit using group characters, independent space inputs, and a suffix-bound variant',source=sha(Path(__file__)),space_sha=sha(space),variance_types=cases,local={k:hi(env[k])for k in keys},original=old,third_only=new,loose_control=uncentered)
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,default=base/'outputs/nine-paired-audit-2026-12-16.json');args=parser.parse_args()
args.output.write_text(json.dumps(result,default=str,indent=2,sort_keys=True)+'\n')
