"""Independent rational inequalities for the signed exit lemma, with six place inputs."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
if not __debug__: raise RuntimeError('enable assertions')
# Ordinary triples (mass, first, second), rather than coefficients of t^2.
def lift(w):
    x,y=map(Q,w); t=isqrt(x*y*10**12//1);r=Q(t+1,10**6)
    assert (r-Q(1,10**6))**2<=x*y<=r*r
    return (x,r,y)
def mul(x,y):
    a,b,c=x;u,v,w=y
    return (a*u,a*v+b*u,a*w+2*b*v+c*u)
def add(*args):return tuple(map(sum,zip(*args)))
def sc(c,x):return tuple(c*t for t in x)
def compare(d):
    data=json.loads(Path(__file__).with_name('pair_inputs.json').read_text())[str(d)]
    b=list(map(lift,data['ordinary']));a=list(map(lift,data['directional']))
    n=2*d
    P,h,y,m=map(Q, ('.06','.54','1.299','.05850511') if d==9 else ('.053978375397','.5','1.29','.05241'))
    L=1/(1-P**2);z=n*P;r=(n-1)*P
    Y=[sc(L,add(mul((P,P,P),a[i]),a[1-i])) for i in range(2)]
    def step(X):return [add(b[i],sc(z,Y[i]),sc(r,add(mul(X[i],Y[0]),mul(X[1-i],Y[1])))) for i in range(2)]
    nums = (((3002,8148,22438),(5140,11091,24396)) if d==9 else
            ((2155,6346,18775),(4338,8499,16921)))
    X=[tuple(Q(v,100000) for v in row) for row in nums]
    assert all(y<x for row,col in zip(step(X),X) for y,x in zip(row,col))
    x,j,k=add(*X);E=X[0][0];S=X[1][2];c=Q(n,d-1);R=r*x/(1-P);A=y*P*L
    assert 0<m<P and x<1 and r*x<n*m and h<=1-m and r*(Y[0][0]+Y[1][0])<1
    assert A*c<=1-h-P and A*(n-1)>=Q(1,2)
    low=y/(1-m)-1-E*(1+A*c/(1-h-P))-(A*(n-1)*(1-m)+A*A*c)*S
    high=min(y*(1-R-q*(1-u-m))-u*(1+x) for q in (n*m,z*L) for u in (h,2))
    f2=L*(z+r*(x+2*j+(1+P)*k))
    assert all(x>=Q(y) for x,y in zip([1-x,low,high],
              ['.91858','.02770','.03496'] if d==9 else ['.93507','.11771','.04157']))
    assert f2<Q('2.070' if d==9 else '1.842') and k<Q('.70' if d==9 else '.65')
    return dict(ordinary=b,directional=a,X=X,image=step(X),positive=1-x,N2=k,F2=f2,low=low,high=high)
if __name__=='__main__':
    print(json.dumps({d:compare(d) for d in (9,10)},default=str,indent=2))
