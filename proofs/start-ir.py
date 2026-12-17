"""Rational checks for the star comparison and the all-frequency start at p_I."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from hashlib import sha256
import json, runpy
if not __debug__: raise RuntimeError('Run without -O')
here=Path(__file__).resolve().parent
polygon=runpy.run_path(str(here/'polygon-seed.py'))
dec=polygon['dec']


def outside(d):
    # Signed directions are +/- powers of 32. Through length four all
    # coordinates and their pairwise differences have absolute value < 16.
    U={s*32**i for i in range(d) for s in (-1,1)}
    def paths(seq):
        if len(seq)>1 and seq[-1] in U:
            yield frozenset(tuple(sorted(e)) for e in zip(seq,seq[1:]))
            return
        if len(seq)==5: return
        for a in U:
            y=seq[-1]+a
            if y and y not in seq:yield from paths(seq+(y,))
    ws=list(paths((1,)))
    assert len(set(ws))==len(ws)
    counts=Counter(map(len,ws)); joint=Counter(len(x|y) for x,y in combinations(ws,2))
    n=2*d
    assert counts=={2:n-2,4:(n-2)*(3*n-10)} and sum(joint.values())==comb(len(ws),2)
    return counts,joint


def component(q,x):
    c=[Q(0),Q(1)]
    for n in range(2,q+2):
        c.append(1-sum(comb(n-1,k-1)*c[k]*(1-x)**(k*(n-k)) for k in range(1,n)))
    mu=[Q(0)]+[comb(q,k-1)*c[k]*(1-x)**(k*(q+1-k)) for k in range(1,q+2)]
    assert sum(mu)==1 and min(mu[1:])>0
    return mu


def solve(d):
    seed=polygon['solve'](d)
    n=2*d;p=Q(1,n-1);q=n-2;x=p*p
    counts,pairs=outside(d)
    bon=sum(c*p**k for k,c in counts.items())-sum(c*p**k for k,c in pairs.items())
    mu=component(q,x)+[Q(0)]
    sub=component(q-1,x)
    tail=[sum(mu[j+1:]) for j in range(n)]
    assert 1>bon>tail[1]
    B=n*x*((1-p)*bon+sum((1-p)**j*tail[j] for j in range(2,n)))
    F=[1-(1-p)**j for j in range(n+1)]
    Y=[j*p-(1+(j-1)*x)*F[j]+p*(B-j*p*(F[j]-p)) for j in range(n+1)]
    theta=p/(2-p);alpha=(theta-x)*(1-x)**(q-1)
    assert x<theta and alpha<=theta*(1-x)**q and alpha<=mu[1]
    delta=[Q(0),-alpha]+[alpha*v for v in sub[1:]]+[Q(0)]
    assert len(delta)==len(mu)==n+1 and sum(delta)==0
    def dot(a,b):
        assert len(a)==len(b)
        return sum(i*j for i,j in zip(a,b))
    rho0=dot(mu,Y)/dot(mu,F)
    eta=[u+v for u,v in zip(mu,delta)]
    rho=dot(eta,Y)/dot(eta,F)
    R=[y-rho*f for y,f in zip(Y,F)]
    for r in (rho0,rho):
        slack=[y-r*f for y,f in zip(Y[1:],F[1:])]
        assert all(t>s for s,t in zip(slack,slack[1:]))
    b=dot(delta,R); a=rho/(n*p);a0=rho0/(n*p)
    assert dot(mu,R)==-b and 0<b<a0<a
    v=Q(seed['nu_upper']);lo=p+(1-p)*(1-(1-p**3)**(n-2))
    X=Q(seed['chi_lower']);C=1+a-lo;F1=n*(a-a0)*v
    raw=2*(C+F1)-(a-b)*X
    assert raw>0
    bound=raw/(1+(a-b)/2)
    assert bound<Q({7:'1.413',8:'1.347',9:'1.298',10:'1.261'}[d])
    return dict(n=n,p=str(p),chi_lower=str(X),nu_upper=dec(v,True),exterior_counts=dict(counts),
                pair_unions=dict(pairs),B_lower=dec(B),a0_lower=dec(a0),a_upper=dec(a,True),
                b_upper=dec(b,True),a_minus_b_lower=dec(a-b),C_plus_F_upper=dec(C+F1,True),
                gf_upper=dec(bound,True),IR_1_30_at_start=bound<Q('1.30'))


if __name__=='__main__':
    cases={d:solve(d) for d in range(7,11)}
    rec=dict(critical_claim=False,scope='Only p_I. Exact rational computations for Appendix C.',cases=cases,
        files={f.name:sha256(f.read_bytes()).hexdigest() for f in [Path(__file__),here/'polygon-seed.py']})
    (here/'start-ir.json').write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
    for d,v in cases.items():print(d,v)
