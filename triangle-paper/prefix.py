"""Standalone test of gf<=1.30 => U small. Uses only exact fractions and check.green."""
from fractions import Fraction as Q
from math import comb
from check import green
import json
if not __debug__:raise RuntimeError('enable assertions')

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def scale(x,a):return [x*z for z in a]
def prod(*args):
    r=[Q(1)]
    for b in args:
        t=[Q(0)]*(len(r)+len(b)-1)
        for i,x in enumerate(r):
            if x:
                for j,y in enumerate(b):t[i+j]+=x*y
        r=t
    return r

def shift(a,u,v):
    # p(u+v*x) by Horner's rule.
    b=[a[-1]]
    for c in reversed(a[:-1]):b=add([c],prod(b,[u,v]))
    return b

def deficit(a):
    if not a:return 0
    m=len(a)-1
    # Coefficients in the degree-m Bernstein basis on the whole unit interval.
    b=[sum(a[j]*comb(k,j)/comb(m,j) for j in range(k+1)) for k in range(m+1)]
    def split(b,depth):
        if min(b)>=0:return Q(0)
        if not depth:return -min(b)
        l,r=[],[]
        while b:
            l.append(b[0]);r.append(b[-1]);b=[(u+v)/2 for u,v in zip(b,b[1:])]
        return max(split(l,depth-1),split(r[::-1],depth-1))
    return split(b,5)

def certify(d):
    P=Q('.06') if d==9 else Q('.053978375397');n=2*d;L=Q('1.30');h=16
    J=[None]+green(d)
    # Integer simple walk counts via interleaved coordinate pairs.
    b=[1]+[0]*26
    for _ in range(d):b=[sum(b[i]*comb(k,i)**2 for i in range(k+1)) for k in range(len(b))]
    moment=[Q(0) if i%2 else Q(comb(i,i//2)*b[i//2],n**i) for i in range(53)]
    def integrate(a,j):
        # s=1-g, powers g^{-1},g^{-2},g^{-3} use interval ends, all others exact.
        p=shift(a,Q(1),Q(-1));res=Q(0)
        for i,z in enumerate(p[:j]):res+=z*J[j-i][int(z>=0)]
        r=shift(p[j:],Q(1),Q(-1));assert len(r)<=len(moment)
        return res+sum(x*y for x,y in zip(r,moment))
    def absolute(a,j):
        even,odd=a[::2],a[1::2]
        u,v=deficit(even),deficit(odd)
        q=scale(Q(0),a+[0]);q[0]=2*(u+v)
        for i,x in enumerate(a):
            if i%2:q[i-1]+=x/2;q[i+1]+=x/2
            else:q[i]+=x
        return integrate(q,j)
    s=[Q(0),Q(1)];walk=[[Q(1)],scale(n,s)]
    for i in range(2,h+1):walk.append(add(prod(walk[-1],scale(n,s)),scale(-n if i==2 else 1-n,walk[-2])))
    W=[Q(0)]
    for i in range(1,h):W=add(W,scale(P**i,walk[i]))
    T=scale(P**h,walk[h]); assert sum(T)==P**h*n*(n-1)**(h-1)
    M=[]
    for r in range(1,4):
        total=Q(0)
        for j in range(r+1):
            f=prod(s,*([W]*(r-j)+[T]*j)); total+=comb(r,j)*L**j*(absolute(f,j) if j else integrate(f,0))
        M.append(total)
    a=P+(1-P)*(M[0]-P);u=3*a+3*M[1]+M[2]
    assert M[0]>=P and u<(Q('.36520') if d==9 else Q('.285'))
    return dict(prefix=h,raw=M,neighbor=a,shifted_upper=u)
if __name__=='__main__':print(json.dumps({d:certify(d) for d in [9,10]},default=str,indent=2))
