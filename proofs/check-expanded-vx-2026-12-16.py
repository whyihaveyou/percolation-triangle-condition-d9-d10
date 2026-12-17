from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb, isqrt, factorial
import sys,json,hashlib,argparse
if not __debug__:raise RuntimeError('Assertions required')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'work/continuation-2026-12-16'))
from verify_inputs import load
old,Z0,pins=load();Z={k:F(v) for k,v in Z0['exact'].items()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def get(path):
 f=ROOT/path;u=sha(f);assert pins.setdefault(path,u)==u
 doc=json.loads(f.read_text());assert not doc['critical_claim'];return doc
a0=get('work/L13-fixed-box-rebuild-2026-11-13/module-A-L13.json')['unweighted_endpoint_core']

P=10**27
def up(x):return F(-(-x.numerator*P//x.denominator),P)
def rt(x):
 u=F(isqrt(x.numerator*P**2//x.denominator),P)
 if u*u<x:u+=F(1,P)
 assert u*u>=x and (not u or (u-1/F(P))**2<x);return u
n=20;d=10;L=F(13,10);pI=F(1,19);z=F(a0['z']);p=z/n;assert z==20*Z['mu_upper']
qa,m,A0,Daa,be=[F(a0[k])for k in ['Q_a','m','closed_triangle','Daa','BE_row']]
M=1+m;B=2*m+A0;A=M+B;eps=Z['epsilon'];nn=Ai=p+(1-p)*eps
assert eps>=F(a0['epsilon']) and F(a0['m1'])>=Ai
assert be>=max(B,2*qa+A0) and (be-2*qa-A0)**2>=m/n
si=json.loads((ROOT/'computations/rigorous-srw-left-matrix.json').read_text())['dimensions']['10']['moment_intervals']
si.update(next(v['fourth_moment_intervals']for v in json.loads((ROOT/'computations/full-mixed-boundary-certificates.json').read_text())['results']if v['dimension']==10))
for path in ['computations/rigorous-srw-left-matrix.json','computations/full-mixed-boundary-certificates.json']:
 assert pins.setdefault(path,sha(ROOT/path))==sha(ROOT/path)
hi=lambda k:F(si[k][1]);lo=lambda k:F(si[k][0])
def cubert(x):
 a=0;b=P
 while F(b,P)**3<x:b*=2
 while b>a+1:
  q=(a+b)//2
  if F(q,P)**3<x:a=q
  else:b=q
 assert F(b,P)**3>=x
 return F(b,P)
# Even positive spatial prefix expansion with a certified shift for each signed term.
def mul(a,b):
 c=[F(0)]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,t in enumerate(b):c[i+j]+=v*t
 return c
x=[F(0),F(1)];one=[F(1)];P2=[-F(1,n),F(1)];P3=[-F(2*n-1,n*n),F(1)];P4=[F(1,n**3),-F(3*n-2,n*n),F(1)];P5=[F(n*n+3*n-5,n**4),-F(4*n-3,n*n),F(1)]
E=[(2,0,0,P2),(4,1,0,P4)];O=[(1,0,1,one),(3,0,1,P3),(5,1,1,P5)]
prob=[F(1)]+[F(0)]*8
for _ in range(10):prob=mul(prob,[F(1,factorial(r)**2) for r in range(9)])[:9]
prob=[v*factorial(2*r)/20**(2*r) for r,v in enumerate(prob)];assert prob[1]==F(1,n) and prob[2]==F(57,8000)
# B_j(x)=x^r/(1-x)^j, x=delta^2. Forms are in [1,J1,J2,J3].
f0=[F(0)]*4
forms=[[[v,F(0),F(0),F(0)]for v in prob]]
for j,row in enumerate([[0,1,0,0],[0,F(1,2),F(1,2),0],[0,F(3,8),F(3,8),F(1,4)]],1):
 rr=[list(map(F,row))]
 for r in range(1,9):rr.append([u-v for u,v in zip(rr[-1],forms[j-1][r-1])])
 forms.append(rr)
intervals=[[F(1),F(1)]]+[[lo('J'+str(j)),hi('J'+str(j))]for j in range(1,4)]
def bern(q):
 m0=len(q)-1;values=[]
 for i in range(128):
  a=F(i,128);b=F(1,128)
  u=[sum(q[l]*comb(l,k)*a**(l-k)*b**k for l in range(k,m0+1)) for k in range(m0+1)]
  values.extend(sum(u[k]*F(comb(r,k),comb(m0,k))for k in range(r+1)) for r in range(m0+1))
 return min(values)
from functools import lru_cache
@lru_cache(None)
def bound(coeff,j):
 if j==0:return sum(u*v for u,v in zip(coeff,prob)),F(0),F(0)
 r=next(i for i,v in enumerate(coeff)if v);lam=max(F(0),-bern(coeff[r:]));adj=list(coeff);adj[r]+=lam
 assert len(adj)<=9
 expr=[sum(v*forms[j][k][l]for k,v in enumerate(adj))for l in range(4)]
 raw=L**j*sum(v*intervals[l][int(v>=0)] for l,v in enumerate(expr))-lam*prob[r]
 credit=F(0)
 return raw,credit,lam
# All terms are nonnegative spatial convolutions before applying Fourier bounds.
def expand(deg,steps,do_save):
 total=F(0);terms=[]
 for row in product(E+O,repeat=deg):
  zdeg=sum(t[0]for t in row);j=sum(t[1]for t in row);delta=steps+sum(t[2]for t in row)
  if delta%2:continue
  poly=[F(0)]*(delta//2)+one
  for item in row:poly=mul(poly,item[3])
  raw,credit,lam=bound(tuple(poly),j);val=raw-max(F(0),credit) if do_save else raw
  assert val>=0,(deg,steps,row,val);total+=z**zdeg*val
  terms.append(dict(zpow=zdeg,j=j,poly=poly,shift=lam,raw=up(raw),upper=up(val)))
 return up(total),terms
# The same signed polynomial in each integration correction must be summed before rounding.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,v):return [dot(r,v)for r in A]
def mat(A,B):return [[dot(r,c)for c in zip(*B)]for r in A]
def pos(v):return max(F(0),v)
D2,D2t=expand(2,2,False);D3,D3t=expand(3,2,False);E3,E3t=expand(3,1,False)
# Retain only local unweighted data that were computed under L=13/10 without any physical VX assumption.
Rmt=F(a0['remote']);contact=F(a0['contact']);S2=F(a0['S2']);rhoL=pI+(1-pI)*(1-(1-pI**3)**18)
g=up(contact*(1+n*nn)+rt(Rmt*S2));assert g>0
h0=qa+A0;h2=D2+D3;S=rt(h0*h2);N=up(z*S);N0=up(z*(E3-n*rhoL**3));assert N0>0
TDa=max(Daa+nn,g+nn*Ai);DT=max(nn,F(1,n)+contact)
Cs=up(DT+TDa);Ca=up(TDa+S);la=up(z*(Cs+Ca));KD=z*B*Ca
G=[[z*Daa,z*Daa+N0],[z*g,z*g+N]];alpha=up(max(map(sum,G)))
# Weighted marks, displacement and directional sources at a new common bound.
def run(vx):
 assert vx/2<=Ai and pI<=p and z*p<1
 epL=1-(1-pI**3)**18;Kret=n*pI*(pI+(1-p)*epL)*(1-p)*epL
 qnn=up(((n-1)*p*vx-Kret)/(1-n*p*p));assert qnn>0
 W1=up(nn+qnn);Vg=up(max(z*W1,W1,vx));QP=max(vx,qnn);QD=up(min(Vg,190*p*p*vx))
 dd=min(Ai,rt(m/n),eps);bulk=qa+A0;e0=max(dd+Daa,3*vx/2);d0=min(Ai*Ai,m/n,max(Ai*eps,(vx/2)**2))+Ai*qa;phip=max(2*dd+Daa,2*vx)
 h=[up(M*g0+phip*gp)for g0,gp in G];H=max(h)
 V=[[up(M*g0+(e0+d0)*gp),up((m+A0)*g0+(1+bulk)*gp+KD+h[i])]for i,(g0,gp)in enumerate(G)]
 q=up(max((1+B)*g0+(1+bulk+e0)*gp+KD for g0,gp in G))
 assert h[1]>=h[0] and all(V[1][k]>=V[0][k] for k in range(2)) and max(map(sum,V))<1 and q+H<1
 Fn=QP+Ai;Hn=(Vg+(1+qa)/4+19*vx)/n
 hh=max(QP,vx+pos(Fn-vx)/10,Hn-F(1,80));bd=pos(Fn-hh);bnn=pos(Hn-hh)
 jn=2*min(nn*nn,m/n,nn*eps)+nn*Daa;jf=vx*vx
 CS=[QP,Hn-F(1,80),vx+pos(Fn-vx)/n,vx+2*pos(Fn-vx)/n-pI/n,vx]
 B2=[]
 for i,sv in enumerate(CS):
  jv=min(B,jn if i==1 else jf);nbr=min(B,19*jf if i==1 else n*jf+2*pos(jn-jf))
  B2.append(z*(M*sv+hh*B+(bd*jv+bnn*nbr if i else 0)))
 H2=[up(a+QD*G[i][0]+z*(Cs*QD/2+Ca*QP))for i,a in enumerate([B2[0],max(B2[1:])])]
 K2=up((rt(z*Vg*A)+rt(z*(2*Cs*QD+Ca*QP)))**2/4);A4=z**4*L**4*hi('h4');C2=L**2*hi('b');Bt=1+qa
 # Signed current slices.
 U1=max(Ai,vx*rt(F(1,2)));ci=(1+19*Ai)/20;R1=(1+be+B)*rt(Vg*qa);K0=(1+be)*rt(Bt)+B*rt(qa)
 Ct=rt(Bt)*K0;Cc=rt(C2)*K0;RR=(1+be+B)*rt(qa)
 Npsi=L*L*rt((hi('J3')-lo('J2'))/3);Nt=L*rt(hi('J1')-1);ih=rt(F(1,d))/2
 Kn=z/2*(Ai*Cc+vx*F(19,40)*Ct+(Ai+(1+vx/4+9*vx)/n)*R1)
 uf=rt(vx*vx/2);vf=uf+pos(Ai-uf)/10;cf=(2*Ai+9*vx)/n
 Kf=z/2*(uf*Cc+vf*Ct+(vx/2+cf)*R1);Kz=z*(1+Ai)*R1/2;r0=1+B+Ai*(m+A0)
 Pn=z/2*(r0*(qa+vx/4)/n+RR*(Npsi+Ai*Nt+rt(qa)/n))
 Pf=z/2*(r0*(Ai+qa)*ih+RR*(Npsi+vx*Nt/2+Ai*ih*rt(qa)))
 Pz=z*RR*rt((qa+2*A0+A4)/d)/2
 ji=la*(2*rt(m*QD)+rt(Vg*A4))/2;jr=up(max(Kn+Pn,Kf+Pf,Kz+Pz)+ji+rt(H*K2))
 t1=rt(H*max(H2))
 if vf+rt(F(d))*Ai/n<F(1,n) and F(39,4)*vx<1 and d*(2*Ai+qa)**2<=Bt**2:
  t1=up(min(t1,z/2*(A*Bt/n+U1*(Ai*M+ci*B)+(M+Ai*B)/n)))
 # Flat norm is used between both currents. A better odd bound is optional.
 rn=(1+be+B)*Ai;rf=min(rn,(1+be+m)*vx/2+Ai*(m+A0));Sn=n*rf+2*pos(rn-rf)
 RF=(1+be)*rt(qa-n*rhoL**2)+B*rt(qa)
 o=up(H+min(q,z*rt(F(d))*rn*Cs+z*RF*L**2*rt(hi('q4')/2)))
 # Local spatial, Fourier and weighted bridge coefficients.
 F3=1+3*qa+A0;ell0=(1-p)**n;ell1=n*pI*(1-p)**38;DL=74*pI**3-36*pI**5
 assert ell0+2*ell1<1
 Fa3=A0+2*((1-ell0-ell1)*qa-ell1*DL);assert Fa3>0
 Fa2=cubert(Fa3**2);Knorm2=min(cubert(F3**4),L**3*hi('q')*cubert(F3));a3=cubert(Ai*qa)
 od=min(z*z*Knorm2*(2*Fa2*Vg+2*a3*QD)/4,z*z*(vx*L**4*hi('q4')*rt(qa*A4)+pos(nn-vx)*n*Daa*a3*Knorm2+2*a3*Knorm2*QD)/4)
 oe=min(2*z*z*Knorm2*Fa2*Vg,z*z*(vx*Ca*Ca+pos(Vg-vx)*Cs**2*qa+pos(QP-vx)*Cs**2*n*Daa))+F(9,4)*z*z*Cs*Ca*QP+F(3,2)*z*z*Cs**2*QD
 bm=z*((1+be)*alpha+B*la)*hh;bt=z*(bd*rn+bnn*Sn);im=od+oe;eta=F(9,10)
 km=up((1+eta)*bm+(1+1/eta)*im);kt=up((1+eta)*bt+K2)
 # Depth one positive ST bound. Both copies of source variance use absolute upper profiles.
 cross=2*hh*B;diag=B*max(jn,jf);adj=B*min(B,n*jf+2*pos(jn-jf))
 bridge=z*(M**2*qnn+M*cross+hh*B**2+bd*diag+bnn*adj)
 var=QD*h[0]+QD*h[1]/2+QP*(M*G[0][1]+B*G[1][1]);N1=up(bridge+2*var)
 params=dict(V_00=V[0][0],V_01=V[0][1],V_10=V[1][0],V_11=V[1][1],h_0=h[0],h_1=h[1],qflat=q,H2_0=H2[0],H2_1=H2[1],source_alpha=alpha,jrow=jr,t1=t1,cubic_rate=o,reset_km=km,reset_kt=kt)
 ell=[up(M),up(B)];AA=sum(ell);qd=QD;qp=QP
 def formulas(s):
  det=(1-s*V[0][0])*(1-s*V[1][1])-V[0][1]*V[1][0]*s*s;assert det>0
  R=[[(1-s*V[1][1])/det,s*V[0][1]/det],[s*V[1][0]/det,(1-s*V[0][0])/det]]
  J=dot(ell,mv(R,[1,1]));T=mv(R,h)[1];U=(1+s*T)/(1-s*q)
  parts=[F(3,2)*qd*T+qp*alpha*AA*U,dot(ell,mv(R,H2)),s*J*(km*AA*U+kt*T),2*s*s*jr*jr*J*T/(1-s*o),2*s*jr*t1*J/(1-s*o)]
  return [dot(ell,mv(R,h)),sum(parts)],parts
 plus,pp=formulas(F(1));minus,mparts=formulas(F(-1))
 totals=[[(a+sg*b)/2 for a,b in zip(plus,minus)]for sg in [1,-1]]
 # Coefficients of r^(N-1), 40 finite orders and two parity tails.
 NS=40;Id=[[F(1),F(0)],[F(0),F(1)]];powers=[Id]
 for _ in range(NS):powers.append(mat(powers[-1],V))
 J=[dot(ell,mv(Q,[1,1]))for Q in powers];T=[mv(Q,h)[1]for Q in powers];U=[F(1)]
 for i in range(NS):U.append(q*U[-1]+T[i])
 def conv(a,b):return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(NS)]
 JT=conv(J,T);JTo=conv(JT,[o**i for i in range(NS)]);Jo=conv(J,[o**i for i in range(NS)])
 multi=conv(J,[km*AA*U[i]+kt*T[i] for i in range(NS)])
 rows=[]
 for j in range(NS):
  sec=F(3,2)*qd*T[j]+qp*alpha*AA*U[j]+dot(ell,mv(powers[j],H2))
  if j:sec+=multi[j-1]+2*jr*t1*Jo[j-1]
  if j>=2:sec+=2*jr*jr*JTo[j-2]
  rows.append([dot(ell,mv(powers[j],h)),sec])
 for par in range(2):
  tail=[totals[par][k]-sum(row[k]for row in rows[par:NS:2]) for k in [0,1]]
  assert min(tail)>0;rows.append(tail)
 rows[0][1]=min(rows[0][1],N1);rows=[[up(a)for a in row]for row in rows]
 assert len(rows)==42 and all(min(row)>0 for row in rows)
 oddsec=sum(v[1]for v in rows[::2]);odmass=sum(v[0]for v in rows[::2]);evmass=sum(v[0]for v in rows[1::2]);
 return dict(vx=vx,inputs=dict(QD=QD,QP=QP,W1=W1,Vg=Vg,N1=N1,bridge=up(bridge),var=up(var),g=g,Cs=Cs,Ca=Ca,la=la,N=N,N0=N0,alpha=alpha),local=params,rows=rows,odd_second=oddsec,odd_mass=odmass,even_mass=evmass)
def full(obj):
 params=obj['local'];V=[[params[f'V_{i}{j}']for j in range(2)]for i in range(2)];h=[params[f'h_{i}']for i in range(2)]
 H=max(h);Hc=max(params['H2_0'],params['H2_1']);rho=H+params['qflat'];assert rho<1
 K=up(A*params['reset_km']+H*params['reset_kt']);jr=params['jrow'];t1=params['t1'];eps=Z['epsilon']
 # Independently using the flat smoothing cone, allowance K per unit left mass.
 def poly(c,a2):
  k=rt(c*a2);return [up(a2*H+c*Hc+2*k*t1),up(c*K+2*c*jr*t1+2*k*H*jr),up(c*H*jr**2)]
 def seq(poly):
  a,b,c=poly
  def val(x):return a/(1-rho*x)+b*x/(1-rho*x)**2+2*c*x*x/(1-rho*x)**3
  v=[a*rho**i+(b*i*rho**(i-1)if i else 0)+(c*i*(i-1)*rho**(i-2)if i>1 else 0)for i in range(40)]
  for k in [0,1]:v.append((val(1)+(-1)**k*val(-1))/2-sum(v[k:40:2]))
  assert min(v)>0;return list(map(up,v))
 QD=obj['inputs']['QD'];W1=obj['inputs']['W1'];c=M*(eps+Daa);a2=((eps+Daa)*QD+M*(eps+W1-pI))/4
 first=seq(poly(c,a2));second=seq(poly(F(1),F(0)))
 mrows=[h]
 for i in range(39):mrows.append(mv(V,mrows[-1]))
 def law(x):
  a,b=V[0];c1,d1=V[1];den=(1-a*x)*(1-d1*x)-x*x*b*c1
  return [(h[0]*(1-x*d1)+x*b*h[1])/den,(h[1]*(1-x*a)+x*c1*h[0])/den]
 for k in [0,1]:mrows.append([(law(1)[l]+(-1)**k*law(-1)[l])/2-sum(v[l]for v in mrows[k:40:2])for l in range(2)])
 assert min(map(min,mrows))>0
 def moments(m,s):return [up(m),rt(m*s),up(s)]
 def add(v):return [sum(row[k]for row in v)for k in range(3)]
 raw=[moments(eps*M,eps*QD)]
 for (om,os),(u,v),f,b in zip(obj['rows'],mrows,first,second):
  raw.append(add([moments(eps*om,eps*os),moments(c*v,f),moments(u/n,(rt(b)+rt(u))**2/n)]))
 assert len(raw)==43
 ra=add(raw);ra[1]=min(ra[1],rt(ra[0]*ra[2]));mu=p;fac=19*mu;pi0,pi1,pi2=[fac*u for u in ra];assert pi0<F(1,50)
 R=1/(1-eps);O=obj['odd_mass'];E=obj['even_mass'];SO=obj['odd_second'];SE=sum(r[1]for r in obj['rows'][1::2]);e0,ep=F(9,10),F(19,20)
 psi0=R*(e0*m+ep*(O+E));psi2=R*(e0*QD+ep*(SO+SE));psi1=R*(e0*rt(m*QD)+ep*sum(rt(x*y)for x,y in obj['rows']))
 ap=1+R*(e0*m+ep*E)
 g00=1/(1-mu);g01=1/(1-mu**2);v01=mu*g01
 k0=g00*pi0;k1=v01*pi0+g00*pi1;g0=g00/(1-k0);g1=g01/(1-k0)+g00*k1/(1-k0)**2
 u1=v01/(1-k0)**2;c0=k0*g0;c1=k1*g0+k0*g1;uc0=c0;uc1=u1-v01
 assert uc1==v01*pi0*g0+k0*u1
 low=Z['mu_lower'];Cplus=pi0/((1+low)*(1+low-pi0));Cminus=pi0/((1+low)*(1+low+pi0))
 gc=max(Cplus*ep*R*SO,Cminus*R*(e0*QD+ep*SE))+2*psi1*c1
 kappa=rt(F(37))/19
 def freepay(v,j):
  M,J,T=[fac*u for u in v];Jo=kappa*J;off=min(M,J,T)
  od=2*mu*T+2*mu*(J+Jo)+(1+4*mu+mu**2)*off;ev=(1+mu*mu)*T+2*Jo+2*mu**2*J+4*mu*off
  return up(ap*min(od if j%2 else ev,(1+mu)**2*T+2*(1+mu)*(Jo+mu*J))/(1-mu**2)**2)
 pays=[freepay(v,j)for j,v in enumerate(raw)]
 rem=[ap*pi2*uc0*g0,ap*pi2*g00*c0,2*ap*pi1*uc1*g0,2*ap*pi1*uc0*g1,2*ap*pi1*v01*c0,2*ap*pi1*g00*c1]
 pcost=sum(pays)+sum(map(up,rem));base=1+m+E+z*(1+psi0)*g0*ra[0];assert base+O<2
 # The reference shape is rechecked independently of all old weighted values.
 return dict(rho=rho,K=K,raw_rows=raw,free_terms=pays,inverse_remainders=list(map(up,rem)),
             numbers={k:up(v) for k,v in dict(pi0=pi0,pi1=pi1,pi2=pi2,psi0=psi0,psi1=psi1,psi2=psi2,ap=ap,g0=g0,c0=c0,gc=gc,pcost=pcost,base=base,me=m+E).items()})
def root(v,V,r):
 if not r:
  assert v<0;return V/(-2*v)
 return (v+rt(v*v+r*V))/r
@lru_cache(None)
def variance(i):
 r,t=F(i,500),F(i+1,500)
 return [max(s*(2-r)+pos(F(20*T-10*s-T*T,9)-s)*min(9*t,2-r)for s in range(T%2,min(T,20-T)+1,2)) for T in range(21)]
def cell(i,y,obj):
 v=obj['directional']['numbers'];odd=obj['rows'][::2]
 pi,psi,g0,c0,ap,base,me=[v[k]for k in ['pi0','psi0','g0','c0','ap','base','me']]
 K=up(p/((1-eps)*(1-p*p)));lo=Z['mu_lower'];assert 0<lo<=pI*(1-eps) and 0<pi<F(1,50);u=1+pi;s=1-pi;beta=-up(-min(s*(u+lo)/((s+lo)*(u-lo)),u/(u-lo),u*(u+lo)*(s-lo)/((u-lo)**2*(s+lo))));r=F(i,500);t=F(i+1,500);h=1-t-p;c=1-r-lo;V=variance(i)
 if i>=250:
  W=rt(max(T*T*max(abs(h),abs(c))**2+t*V[T]for T in range(21)))
  cor=min(z*psi/(1-p),K*(me+obj['odd_mass'])*W)+z*(1+psi)*c0
  free=z*c/(1-p*p) if c>=0 else 20*lo*c
  den=-up(-(1-free-cor)/t);num=up(base+sum(min(b,t*s/2)for b,s in odd));assert den>0
  return dict(margin=-up(-(y*den-num)),den_lower=den,num_upper=num)
 assert h>0 and t*beta<1
 e=max(root(-T*h,V[T],r)for T in range(1,21))
 gc=min(v['gc'],2*psi*c0/r)if r else v['gc'];pc=min(v['pcost'],2*ap*pi*g0**2/r)if r else v['pcost']
 den=-up(-(beta-z*(gc+pc)-K*me*e));a=y*K
 u=up(max(F(0),max(t+a*T*c+(a*a*V[T]-r)/2 for T in range(20))))
 w=None if not r else up(pos(max(root(a*T*c+t,a*a*V[T],r)for T in range(20))-1))
 cost=up(sum(min(u*s,w*b) if r else u*s for b,s in odd))
 return dict(margin=-up(-(y*den-base-cost)),den_nonodd=den,cost=cost,u=u,w=w)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=ROOT/'outputs/expanded-vx-2026-12-16.json');args=ap.parse_args()
 sc={};cert={}
 for k,target in [(55,1295),(50,1270)]:
  obj=run(F(k,1000));obj['directional']=full(obj);nrs=obj['directional']['numbers'];y=F(target,1000)
  vals=[cell(i,y,obj)for i in range(1000)];margins=[r['margin']for r in vals];minimum=min(margins);index=margins.index(minimum)
  print(k,'g',float(g),'odd',float(obj['odd_second']),'pi',float(nrs['pi0']),'pcost',float(nrs['pcost']),'minimum',float(minimum),'index',index,flush=True)
  assert minimum>0 and y<L;key=str(k);sc[key]=obj;cert[key]=dict(target=y,cells=vals,minimum=minimum,weakest=index)
 result=dict(critical_claim=False,analytic_cover_assumed=True,weighted_output_claim=False,dimension=10,scenarios=sc,certificates=cert,
  unweighted=dict(p=p,eps=eps,muL=Z['mu_lower'],z=z,contact=contact,remote=Rmt,S2=S2,Ai=Ai,be=be,DT=DT,TDa=TDa,H2=h2,E3=E3,spatial_g=g,terms=[D2t,D3t,E3t]),
  source_sha256=pins,checker_sha256=sha(Path(__file__)))
 args.output.write_text(json.dumps(result,sort_keys=True,indent=2,default=str)+'\n')
