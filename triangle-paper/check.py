"""Integer enclosures for the seed and the final frequency comparisons in the paper.
Run with Python >=3.9. Only the frequency arithmetic takes moment bounds as input.
"""
from fractions import Fraction as Q
from math import isqrt, comb
import json
if not __debug__: raise RuntimeError('enable assertions')

def green(d):
    # 2*(pi*d/16)^(d/2) <= 64 for d=9,10. Sum out to level 2*K.
    assert 4*(Q(22,7)*d/16)**d < 64**2
    K=262144
    A=10**40
    v=[A]+[0]*d
    sums=[A,A,A]
    for r in range(1,2*K+1):
        v=[r*((d-j)*(v[j+1] if j<d else 0)+j*v[j-1])//(d*(r+j)) for j in range(d+1)]
        if r%2==0:
            sums[0]+=v[0]
            sums[1]+=(r+1)*v[0]
            sums[2]+=((r+2)*(r+1)//2)*v[0]
    value=[]
    for j in [1,2,3]:
        lower=Q(sums[j-1],A)
        tail=64/(Q(d,2)-j)/isqrt(K**(d-2*j))
        for i in range(1,j): tail*=(2+Q(i,K))/i
        upper=lower+Q((2*K+2)**(j+1),A)+tail
        value.append([lower,upper])
    return value

def seed(d):
    n=2*d; p=Q(1,n-1); c=1-p
    (lo,hi),(ulo,u),j3=green(d)
    if d==9:
        l,r,z,target,cap,P,cut=map(Q,['1.067746086381','1.067746086382','1.239873031021','70.90959','.0599852','.06','.36520'])
    else:
        l,r,z,target,cap,P,cut=map(Q,['1.05954374','1.05954375','1.20560749','95.63','.053325','.053978375397','.285'])
    assert l<=lo<=hi<=r and ulo<=u<=z and 0<=c*l-1
    V=p+c*(c*(r-1)-2*p*c/(1-p*p)*(c*l+p)+p+p*p*(c*(r-1)-p))
    S=c*c/(1-p*p)**2*(n*(n-1)*c*c*z+(-2*n*n+2*p*n*(n-1))*l+n*n-n*(n-1)*(c*l-1)**2)
    R=1-n*p/(1+V)+p*p/2*S
    assert 0<R<1/target and p+c/(n*(1-cut)*target)<cap<P
    return dict(J=[lo,hi],U=[ulo,u],J3=j3,max_nu=V,max_S=S,inv_chi_bound=R,seed=target,conditional_cap=cap)

def phase(d):
    if d==9:
        P,y,m,A,B,Nb,E,S,R,N,h,low,high=map(Q,['.06','1.299','.05850511','.07822160','1.06214065','1.03000547','.03000547','.24393950','.08831590','1.08138916','.54','.027749','.035027'])
    else:
        P,y,m,A,B,Nb,E,S,R,N,h,low,high=map(Q,['.053978375397','1.29','.05241','.07013084','.95295544','1.02708110','.017988','.14665105','.07061358','1.06489928','.5','.009174','.041304'])
    n=2*d;c=Q(n,d-1);D=1-h-P
    assert A*c<=D and A*(n-1)>=Q(1,2) and 0<m<=P
    if d==9: assert B*(1-m)<=1 and h*B<=1 and y*P<=A*(1-P*P)
    odd=A*(n-1)*(1-m)+c*A*A
    L=y*B-Nb-A*c/D*E-odd*S
    H=[y*(1-r*(1-g-m)-R)-g*N for r in [n*P/(1-P**2),n*m] for g in [h,2]]
    assert L>low and min(H)>high
    return dict(odd=odd,low=L,high=H)
if __name__=='__main__':
    print(json.dumps({d:dict(seed=seed(d),conditional_phase=phase(d)) for d in (9,10)},default=str,indent=2))
