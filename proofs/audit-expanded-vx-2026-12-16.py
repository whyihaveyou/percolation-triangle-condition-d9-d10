"""Read-only verification of every cell, ordinary and directional series from local bounds.
No import of project code or floating point arithmetic. Local analytic inequalities are premises."""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import hashlib,sys,json,copy,argparse
if not __debug__:raise RuntimeError('Assertions required')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(n):return json.loads((base/n).read_text())
pre='work/L13-fixed-box-rebuild-2026-11-13/'
doc=read('outputs/expanded-vx-2026-12-16.json');assert not doc['critical_claim']
for k,h in doc['source_sha256'].items():assert sha(base/k)==h
assert sha(base/'proofs/check-expanded-vx-2026-12-16.py')==doc['checker_sha256']
A=read(pre+'module-A-L13.json')['unweighted_endpoint_core'];Z=read('outputs/recovered-zero-mode-output-2026-11-16.json')['exact']
def q(v):return Q(v)
def ceilroot(x):
 t=10**42;return Q(isqrt((x.numerator*t*t+x.denominator-1)//x.denominator-1)+1,t) if x else Q(0)
def sumv(A,B):return [a+b for a,b in zip(A,B)]
def times(t,A):return [t*a for a in A]
def dot(w,a):return sum(x*y for x,y in zip(w,a))
def mv(V,a):return [dot(r,a)for r in V]
# Formal power series by iterative triangular recurrence. At +1 and -1 solve the law independently.
def ordinary(v):
 l={k:Q(u) for k,u in v['local'].items()};out=[list(map(Q,row)) for row in v['rows']];assert len(out)==42
 p=v['inputs'];m=Q(A['m']);scale=10**27
 ell=[Q(-(-u.numerator*scale//u.denominator),scale)for u in (1+m,2*m+Q(A['closed_triangle']))]
 V=[[l['V_'+str(i)+str(j)]for j in (0,1)]for i in (0,1)]
 h=[l['h_0'],l['h_1']];H2=[l['H2_0'],l['H2_1']];assert max(map(sum,V))<1 and h[0]<=h[1] and all(V[0][i]<=V[1][i] for i in range(2))
 qf,o,km,kt,cur,t1,alpha=[l[k]for k in ('qflat','cubic_rate','reset_km','reset_kt','jrow','t1','source_alpha')];assert 0<o<1
 rho=qf+max(h);assert rho==Q(v['directional']['rho'])<1
 ad=Q(p['QD']);ap=Q(p['QP']);area=sum(ell)
 def evaluate(t,num):
  a,b=V[0];c,d=V[1];det=1-t*(a+d)+t*t*(a*d-b*c)
  def solve(x):
   y=[((1-t*d)*x[0]+t*b*x[1])/det,((1-t*a)*x[1]+t*c*x[0])/det]
   assert sumv(x,times(t,mv(V,y)))==y;return y
  first=solve(h);T=first[1];u=(1+t*T)/(1-t*qf)
  return [dot(ell,first),Q(3,2)*ad*T+ap*alpha*area*u+dot(ell,solve([x+t*(km*area*u+kt*T+2*cur*(cur*t*T+t1)/(1-t*o)) for x in H2])),*first]
 def seq():
  ph=h;u=Q(1);pair=t1;w=H2
  while True:
   yield [dot(ell,ph),Q(3,2)*ad*ph[1]+ap*alpha*area*u+dot(ell,w),*ph]
   w=sumv(mv(V,w),[km*area*u+kt*ph[1]+2*cur*pair]*2);pair=o*pair+cur*ph[1];u=qf*u+ph[1];ph=mv(V,ph)
 it=seq();rows=[next(it)for _ in range(40)]
 for parity in range(2):
  s=times(Q(1,2),sumv(evaluate(Q(1),0),times((-1)**parity,evaluate(Q(-1),0))))
  for row in rows[parity:40:2]:s=sumv(s,times(-1,row))
  assert min(s)>0;rows.append(s)
 rows[0][1]=min(rows[0][1],Q(p['N1']))
 for r,rr in zip(rows,out):
  for a,b in zip(r,rr):assert a<=b<a+Q(1,10**27)
 # Independently sum the two arbitrary-source polynomials. Tail by geometric moments on even j.
 hmax=max(h);hc=max(H2);area0=1+3*Q(A['m'])+Q(A['closed_triangle']);K=Q(v['directional']['K']);assert K>=area0*km+hmax*kt
 def coefficients(c,s):
  k=ceilroot(c*s);return [s*hmax+c*hc+2*k*t1,c*K+2*cur*(c*t1+k*hmax),c*hmax*cur**2]
 def single(b,j):
  a,u,w=b
  if j<40:return rho**j*(a+u*j/rho+w*j*(j-1)/rho**2)
  r=rho*rho;S=1/(1-r);T=r*S*S;U=r*(1+r)*S**3
  return rho**j*(a*S+u*(j*S+2*T)/rho+w*(j*(j-1)*S+(4*j-2)*T+4*U)/rho**2)
 eps=Q(Z['epsilon']);c=(1+m)*(eps+Q(A['Daa']));s=((eps+Q(A['Daa']))*ad+(1+m)*(eps+Q(p['W1'])-Q(1,19)))/4
 first=coefficients(c,s);sec=coefficients(Q(1),Q(0));raw=[list(map(Q,row)) for row in v['directional']['raw_rows']];assert len(raw)==43
 eps=Q(Z['epsilon']);b0=eps*(1+Q(A['m']));t0=eps*Q(v['inputs']['QD']);assert raw[0][0]>=b0 and raw[0][2]>=t0 and raw[0][1]**2>=b0*t0
 for j,((b,t),(_,_,z0,z1),(r0,r1,r2)) in enumerate(zip(out,rows,raw[1:])):
  pairs=[[eps*b,eps*t],[c*z1,single(first,j)],[z0/20,(ceilroot(z0)+ceilroot(single(sec,j)))**2/20]]
  assert sum(r[0]for r in pairs)<=r0 and sum(r[1]for r in pairs)<=r2 and sum(ceilroot(a*b)for a,b in pairs)<=r1
 return out,raw

def inverse(v,ord,raw):
 x={k:Q(y)for k,y in v['directional']['numbers'].items()};mu=Q(Z['mu_upper']);lo=Q(Z['mu_lower']);z=20*mu;R=1/(1-Q(Z['epsilon']));fac=19*mu
 rm,rj,rt=map(sum,zip(*raw));rj=min(rj,ceilroot(rm*rt));pi0,pi1,pi2=[fac*u for u in [rm,rj,rt]]
 assert pi0<=x['pi0']<Q(1,50) and pi1<=x['pi1'] and pi2<=x['pi2']
 m=Q(A['m']);qd=Q(v['inputs']['QD']);E=sum(a for a,b in ord[1::2]);SO=sum(b for a,b in ord[::2]);SE=sum(b for a,b in ord[1::2]);assert x['me']>=m+E
 ep=Q(19,20);e0=Q(9,10);ap=1+R*(e0*m+ep*E);psi0=R*(e0*m+ep*sum(a for a,b in ord));psi1=R*(e0*ceilroot(m*qd)+ep*sum(ceilroot(a*b)for a,b in ord));psi2=R*(e0*qd+ep*(SO+SE))
 for name,c in zip(['ap','psi0','psi1','psi2'],[ap,psi0,psi1,psi2]):assert x[name]>=c
 g0=1/(1-mu-pi0);g00=1/(1-mu);c0=g0-g00;v01=mu/(1-mu**2);k=pi0*g00;g1=1/((1-k)*(1-mu**2))+g00*(pi0*v01+pi1*g00)/(1-k)**2
 c1=g1-1/(1-mu**2);u1=v01/(1-k)**2
 assert x['c0']>=c0 and x['g0']>=g0 and 1+m+E+z*(1+psi0)*g0*rm<=x['base'] and x['base']+sum(a for a,b in ord[::2])<2
 assert x['gc']>=pi0*R/(1+lo)*max(ep*SO/(1+lo-pi0),(e0*qd+ep*SE)/(1+lo+pi0))+2*psi1*c1
 rem=[ap*pi2*c0*g0,ap*pi2*g00*c0,2*ap*pi1*(u1-v01)*g0,2*ap*pi1*c0*g1,2*ap*pi1*v01*c0,2*ap*pi1*g00*c1]
 nonfree=list(map(Q,v['directional']['inverse_remainders']));assert len(nonfree)==6 and all(a<=b for a,b in zip(rem,nonfree))
 fees=list(map(Q,v['directional']['free_terms']));assert len(fees)==43 and sum(fees+nonfree)<=x['pcost']
 for j,(M,I,T) in enumerate(raw):
  O=ceilroot(Q(37))*I/19;h=min(M,I,T);full=(1+mu)*((1+mu)*T+2*(O+mu*I))
  odd=2*mu*(T+I+O)+(1+4*mu+mu*mu)*h;even=T+mu**2*(T+2*I)+2*O+4*mu*h
  assert min(full,odd if j%2 else even)*ap*fac/(1-mu*mu)**2<=fees[j]
 return x

def check_cells(cert,v,ord):
 mu=Q(Z['mu_upper']);lo=Q(Z['mu_lower']);z=20*mu;K=mu/(1-mu**2)/(1-Q(Z['epsilon']));y=Q(cert['target']);assert 0<y<Q(13,10)
 assert 0<lo<=(1-Q(Z['epsilon']))/19 and Q(Z['epsilon'])>=Q(A['epsilon']) and mu==Q(A['z'])/20
 U=1+v['pi0'];l=2-U;f=U/(U-lo);beta=min(f,l*(U+lo)/((U-lo)*(l+lo)),f*(U+lo)*(l-lo)/((U-lo)*(l+lo)))
 assert len(cert['cells'])==1000
 for i,d in enumerate(cert['cells']):
  r=Q(i,500);t=Q(i+1,500);h=1-t-mu;c=1-r-lo
  bs=[Q(0)]*21
  for a in range(11):
   for b in range(11-a):
    j=2*a+b
    for f in (Q(0),min(2-r,9*t)):bs[j]=max(bs[j],b*(2-r-f)+f*Q(10*(4*a+b)-j*j,9))
  if i>=250:
   num,den=Q(d['num_upper']),Q(d['den_lower']);W=ceilroot(max(j*j*max(c*c,h*h)+t*b for j,b in enumerate(bs)))
   cost=min(z*v['psi0']/(1-mu),K*(v['me']+sum(a for a,b in ord[::2]))*W)+z*(1+v['psi0'])*v['c0']
   assert 0<den*t<=1-max(z*c/(1-mu**2),20*lo*c)-cost and num>=v['base']+sum(min(a,b*t/2)for a,b in ord[::2])
   slack=y*den-num
  else:
   u=Q(d['u']);a=y*K;assert u>=0 and all(2*(u-t-j*a*c)+r>=a*a*bs[j]for j in range(20))
   if i:
    w=Q(d['w'])+1;assert w>=1 and all(w*(r*w-2*t-2*a*j*c)>=a*a*bs[j]for j in range(20))
    costs=sum(min(u*b,(w-1)*m)for m,b in ord[::2]);G=min(v['gc'],2*v['psi0']*v['c0']/r);P=min(v['pcost'],2*v['ap']*v['pi0']*v['g0']**2/r)
   else:costs=u*sum(b for m,b in ord[::2]);G,P=v['gc'],v['pcost']
   margin=beta-z*(G+P)-Q(d['den_nonodd']);assert margin>=0 and beta*t<1 and h>0
   e=margin/(K*v['me']);assert all(e*(r*e+2*j*h)>=b for j,b in enumerate(bs)) and costs<=Q(d['cost'])
   slack=y*Q(d['den_nonodd'])-v['base']-costs
  assert 0<Q(d['margin'])<=slack,(i,float(slack))
 return min(Q(row['margin'])for row in cert['cells'])
notes={};rejects=[]
def reject(key,fn):
 try:fn()
 except AssertionError:rejects.append(key);return
 raise RuntimeError(key)
for key,cert in doc['certificates'].items():
 v=doc['scenarios'][key];ord,raw=ordinary(v);x=inverse(v,ord,raw);minimum=check_cells(cert,x,ord);print(key,'PASS',float(minimum));assert minimum==Q(cert['minimum']) and Q(cert['cells'][cert['weakest']]['margin'])==minimum and v['vx']==str(Q(int(key),1000));notes[key]=dict(minimum=str(minimum),cells=len(cert['cells']),ordinary=len(ord),directional=len(raw),inverse_terms=6)
 for i in [40,41]:
  bad=copy.deepcopy(v);bad['rows'][i][1]='0';reject(key+' tail '+str(i),lambda:ordinary(bad))
 bad=copy.deepcopy(v);bad['directional']['inverse_remainders'][2]='0';reject(key+' inverse',lambda:inverse(bad,ord,raw))
 for i in [0,249,250,999]:
  test=copy.deepcopy(cert);test['cells'][i]['margin']='1';reject(key+' cell '+str(i),lambda:check_cells(test,x,ord))
assert len(rejects)==14 and set(notes)=={'50','55'}
result=dict(critical_claim=False,local_estimates_assumed=True,certificate=sha(base/'outputs/expanded-vx-2026-12-16.json'),audit=sha(Path(__file__)),checks=notes,rejected=rejects)
ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=base/'outputs/expanded-vx-audit-2026-12-16.json');args=ap.parse_args()
args.output.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n');print('negative controls',len(rejects))
