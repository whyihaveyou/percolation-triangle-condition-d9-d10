"""Produce parity moments from the two independent spatial/moment audits.
These are bounds for the proposed diagram majorants. Their probabilistic
interpretation is a separate hypothesis of the paired-kernel lemma.
"""
from fractions import Fraction as Q
import json
from verify_interfaces import replay
if not __debug__:raise RuntimeError('enable assertions')

def rounded(x,precision=6):
    c=10**precision
    i=-((-x*c)//1)
    return f'{i//c}.{i%c:0{precision}d}'

def inputs(d):
    n=2*d
    v,out=replay('nine-paired' if d==9 else 'short-positive')
    A,H,H2,r,K,Z=[v[k] for k in ('A','H','H2','rho','K','Z')]
    eps,c,a2,root,sq=[v[k] for k in (('eps','cc','a2','rt','sumsq') if d==9 else ('xi','c','a2','sqrt','tot'))]
    assert 0<r<1 and K>0 and eps>0
    assert (1-eps)/(n-1)>=Q('.05850511' if d==9 else '.05241')
    b=[];t=[]
    for i in (1,0):
        # Positive total orders j+1 have odd j. Add order zero to the positive sign.
        x=i*v['m']+Z[0][i]*A*H
        if d==9:
            ch=v['jrow']*v['jh'];ct=v['jrow']**2*H
            w=i*v['QD']+Z[0][i]*(A*H2+3*v['QD']*H/2+v['Vt']*v['alpha']*A)
            w+=A*Z[1][i]*(K+2*ch)/r+A*(Z[2][i]-Z[1][i])*ct/(r*r)
        else:
            w=i*v['D2']+Z[0][i]*(3*v['D2']*H/2+v['V']*v['alpha']*A)+sq(i,root(A*H2),root(A*K/r))
            assert (x,w)==((v['E'],v['SE']) if i else (v['O'],v['SO']))
        xdir=eps*(x+i)+(c+Q(1,n))*H*Z[0][i]
        wdir=eps*w+sq(i,root(a2*H)+root(c*H2),root(c*K/r))+sq(i,root(H)+root(H2),root(K/r))/n
        b.append((x,w));t.append((xdir,wdir))
    assert sum(x for x,_ in t)==eps*(1+v['m']+A*H/(1-r))+(c+Q(1,n))*H/(1-r)
    if d==10:
        assert sum(x for x,_ in t)==v['r'][0]
        assert sum(w for _,w in t)==v['r'][2]
    return {k:[[rounded(x),rounded(w)] for x,w in a] for k,a in [('ordinary',b),('directional',t)]}
if __name__=='__main__':
    print(json.dumps({d:inputs(d) for d in [9,10]},indent=2))
