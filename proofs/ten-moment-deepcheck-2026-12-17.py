"""d=10. Read-only arithmetic after the spatial bounds. No imported checker."""
import html
import json
import re
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')
root = Path(__file__).resolve().parents[1]
s = (root/'triangle-paper/supplement.html').read_text()
print('supplement sha256', sha256(s.encode()).hexdigest())
counts = []
for n, name in [(1,'common-probability-review'),(5,'ten-unweighted-review'),
                (6,'ten-moment-review'),(8,'short-positive'),(11,'weighted-prefix-output'),
                (12,'seed-spatial-entry'),(19,'fourier-savings'),(21,'ten-gluing')]:
    sec = s.split(f'<section id="s{n-1}">')[1].split('</section>')[0]
    md = (root/f'proofs/{name}-2026-12-16.md').read_text()
    a = [html.unescape(x).strip() for x in re.findall(r'<annotation encoding="application/x-tex">(.*?)</annotation>',sec,re.S)]
    b = [(x or y).strip() for x,y in re.findall(r'\\\((.*?)\\\)|\\\[(.*?)\\\]',md,re.S)]
    assert a == b and a, n
    counts.append(len(a))
print('formulae', counts, sum(counts))
tables = [[list(map(Q,re.findall(r'<td[^>]*>([0-9.]+)</td>',row))) for row in re.findall('<tr>(.*?)</tr>',t,re.S)] for t in re.findall('<table>(.*?)</table>',sec,re.S)]
inputs = [row for t in tables for row in t if len(row)==4]
outputs = [row for t in tables for row in t if len(row)==3]
assert len(inputs)==2 and len(outputs)==11

def read(name):
    return json.loads((root/f'outputs/{name}-2026-12-16.json').read_text())

def sqrt_up(x):
    unit = 10**26
    y = Q(isqrt(x.numerator*unit**2//x.denominator),unit)
    if y*y < x:
        y += Q(1,unit)
    assert x <= y*y and (not y or (y-Q(1,unit))**2 < x)
    return y

def show(**values):
    print(' '.join(f'{k}={float(v):.15g}' for k,v in values.items()))

raw, alt = read('short-positive'), read('short-positive-audit')
P, v = Q('.053978375397'), Q('.046')
z = 20*P
assert Q(raw['P'])==P and raw['step']==16 and Q(raw['L'])==Q('1.3')
assert len(raw['seed'])==12 and max(map(Q,raw['seed'].values())) < Q('.035')
e,m,qa,aa,a0,a4,ai,cs,ca,c2 = map(Q,'.00421 .0113 .081 .021 .0645 .422 .0582 .138 .148 1.145'.split())
d = list(map(Q,'.058184 .020922 .046403'.split()))
D = list(map(Q,'.007048 .016791 .030505'.split()))
u = raw['unweighted']
for x,y,w in [(raw['origin'],raw['maximum'],u['origpow'][2:]+[u['remote'],u['q4']]),
              (alt['walk_origin'],alt['walk_other'],alt['walk_moments'])]:
    assert len(x)==len(y)==3 and len(w)==5
    assert all(Q(t)<=cap for t,cap in zip(x+y+w,d+D+[qa,a0,a4,Q('.013345'),c2]))
assert d[0]-P <= e and z*e+Q('.013345')/2 <= m and d[1]<=aa
assert max(d[0],z*D[0])<=ai and D[0]+D[1]<Q('.024') and D[1]+D[2]<Q('.048')
assert max(2*ai+aa,Q(1,20)+2*D[0]+D[1])<=cs
assert max(ai+2*aa+d[2],D[0]+2*D[1]+D[2])<=ca
assert max(d[1],D[0]+D[1]) <= Q('.024') and max(d[2],D[1]+D[2]) <= Q('.048')
assert max(ai*(2*e+aa),z*D[0]*z*(3*D[0]+D[1])) < Q('.00172') < v**2
assert 3*ai+3*aa+d[2]<Q('.285')
M,J = 1+m,2*m+a0
A = M+J
zero,other = z*Q('.024'),z*Q('.072')
alpha = zero+other
be = max(J,sqrt_up(m/20)+2*qa+a0)
q = alpha*(1+be)+z*ca*J
H0 = zero*M+other*max(2*e+aa,2*v)
assert max(2*e+aa,z*(3*D[0]+D[1])) < Q('.041')
Hsmall = zero*M+other*Q('.041')
assert Hsmall < Q('.029390')
qp,qd = 19*P*v/(1-20*P**2),190*P**2*v
W = ai+qp
V = z*W
assert V>=W>=qp>=v
hn = (V+(1+qa)/4+19*v)/20
hb = max(qp,v+(W-v)/10,hn-Q(1,80))
exc = max(W-hb,0)+20*max(hn-hb,0)
jmax = max(v*v,ai*(2*e+aa))
H2raw = z*(A*hb+exc*jmax)+zero*qd+z*(cs*qd/2+ca*qp)
bridge = z*(hb*((1+be)*alpha+J*z*(cs+ca))*A+exc*(1+be+J)*ai*H0)
tri = z*z*(ai*c2*sqrt_up(qa*a4)+2*ca*cs*qd)/4
quad = z*z*(v*ca**2+cs**2*((V-v)*qa+(qp-v)*20*aa)+cs*ca*qp*(1+1+Q(1,4))+cs**2*qd*(1+Q(1,4)+Q(1,4)))
carry = (sqrt_up(z*V*A)+sqrt_up(z*(2*cs*qd+ca*qp)))**2/4
Kraw = (sqrt_up(bridge)+sqrt_up((tri+quad)*A))**2 + carry*H0
show(q=q,H0=H0,Hsmall=Hsmall,rho=q+H0,H2=H2raw,bridge=bridge,tri=tri,quad=quad,carryH=carry*H0,K=Kraw)
bad = m+A*H0*Q('.177')/(1-Q('.177')**2)
assert bad>Q('.017994194220')>Q('.017988')
show(badE=bad)

# Coefficients of 1,t,t^2 (second moment divided by 2).
def mult(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(3)]

def scale(k,x):
    return [k*t for t in x]

def total(r, poly, start=0, stride=1):
    # Forward differences of the polynomial along the specified progression.
    a,b,c = [poly(start+i*stride) for i in range(3)]
    assert 0<=a<=b and c-b>=b-a
    ratio = r**stride
    x = ratio/(1-ratio)
    return r**start*(a+(b-a)*x+(c-2*b+a)*x*x)/(1-ratio)

lo = (1-e)/19
R = 1/(1-e)
L0,L1 = 1/(1-P),1/(1-P**2)
assert lo == Q('.05241')
for col,(H,r,H2,K) in enumerate(inputs):
    assert [H0,Hsmall][col]<=H and q+H<=r<1 and q+H0<=r
    assert H2raw<=H2 and Kraw<=K
    c = M*(e+aa)
    a2 = ((e+aa)*qd+M*(e+W-Q(1,19)))/4
    def ordinary(j):
        return 3*qd*H/2+qp*alpha*A+(sqrt_up(A*H2)+j*sqrt_up(A*K/r))**2
    def entry(j):
        return (sqrt_up(a2*H)+sqrt_up(c*H2)+j*sqrt_up(c*K/r))**2
    def fixed(j):
        return (sqrt_up(H)+sqrt_up(H2)+j*sqrt_up(K/r))**2/20
    def direction(j):
        return e*ordinary(j)+entry(j)+fixed(j)
    for poly in (ordinary,entry,fixed,direction):
        for stride in (1,2):
            for start in range(stride):
                head = sum(poly(j)*r**j for j in range(start,16,stride))
                assert head+total(r,poly,start+16,stride)==total(r,poly,start,stride)
    SO = total(r,ordinary,0,2)
    SE = qd+total(r,ordinary,1,2)
    E,O = m+A*H*r/(1-r*r),A*H/(1-r*r)
    mass = [e*M,e*A*H/(1-r),c*H/(1-r),H/(20*(1-r))]
    sec2 = [e*qd,e*(SE-qd+SO),total(r,entry),total(r,fixed)]
    r0,r2 = sum(mass),sum(sec2)
    r1 = sum(sqrt_up(x*y) for x,y in zip(mass,sec2))
    assert r2 == e*qd+total(r,direction)
    assert r1<Q('.011173') and r2<Q('.034183')
    assert (SE < Q('.158413') if col==0 else SE > Q('.158413'))
    psi = scale(19*R/20,[E+O,sqrt_up((E+O)*(SE+SO)),(SE+SO)/2])
    pi = scale(19*P,[r0,r1,r2/2])
    k = mult([L0,P*L1,P*L1/2],pi)
    assert psi[0]<1 and pi[0]<1+lo and 0<k[0]<1
    inv = 1/(1-k[0])
    resolvent = [inv,k[1]*inv**2,k[2]*inv**2+k[1]**2*inv**3]
    free = [L0,L1,L1/2]
    G = mult(resolvent,free)
    correction = mult(k,G)
    assert G == [x+y for x,y in zip(free,correction)]
    row = [1+psi[0],*psi[1:]]
    Z = scale(z,mult(row,G))
    X = mult([1,1,Q(1,2)],[r0,r1,r2/2])
    Nb = 1+E+Z[0]*r0
    Nplus = Nb+O
    N2,F2 = SE+SO+2*mult(Z,X)[2],2*Z[2]
    beta = (1+lo-pi[0])/(1-lo*lo)
    B = beta-2*z*mult(row,correction)[2]
    err = z*(psi[0]*L0+row[0]*correction[0])
    values = [r0,k[0],B,Nb,E,SO,err,Nplus,2-Nplus,N2,F2]
    for i,value in enumerate(values):
        sign = -1 if i in (2,8) else 1
        assert sign*value <= sign*outputs[i][col] <= sign*outputs[i][2], (col,i,float(value))
    assert 0<B<beta<2 and N2<Q('.445304') and F2<Q('1.836673') and 2-Nplus>Q('.9351')
    show(H=H,SE=SE,SO=SO,r0=r0,r1=r1,r2=r2,k0=k[0],B=B,Nb=Nb,E=E,R=err,Nplus=Nplus,N2=N2,F2=F2)
    show(SO_tail_j8=total(r,ordinary,8,2),SO_tail_j12=total(r,ordinary,12,2),
         SO_tail_j16=total(r,ordinary,16,2),r2_tail_j16=total(r,direction,16),SO_margin=outputs[5][2]-SO)
    if col==0:
        assert total(r,ordinary,12,2)>outputs[5][2]-SO>total(r,ordinary,16,2)
        assert r==Q('.1768459982') and r0<Q('.0075039279') and k[0]<Q('.0081350644')
        # Two deliberately inadequate budgets, at the level of majorants only.
        assert SO>Q('.14665104') and E>Q('.01798799')

_,_,B,Nb,E,SO,err,Nplus,*_ = [line[2] for line in outputs]
y,h,a,C = Q('1.29'),Q('.5'),Q('.07013084'),Q(20,9)
assert y*P*R*L1<a and a*C<=1-h-P and 19*a>=h
low = y*B-Nb-a*C*E/(1-h-P)-(19*a*(1-lo)+a*a*C)*SO
high = min(y*(1-t*(1-g-lo)-err)-g*Nplus for t in (z*L1,20*lo) for g in (h,2))
assert low>Q('.009174') and high>Q('.041304')
show(low=low,high=high)
w = read('weighted-prefix-output')
assert w['standalone_sufficient_conditions']==dict(d=10,p_max=str(P),L='13/10',lower_N='91/100',N_second='13/20',F_second='21/10')
assert Q(w['upper'])<Q('.044971')<v
print('PASS: both tables conditional on spatial inputs. critical_claim=false')

# Separate finite stress test. Enumerate simple paths, never read an exit table.
from functools import lru_cache
from collections import defaultdict

edges = [(i,(i+1)%4) for i in range(4)]
star = lambda x: sum(1<<i for i,edge in enumerate(edges) if x in edge)
p = Q(1,3)
@lru_cache(None)
def paths(mask,h,x):
    if h==x:
        return [(h,)]
    return [(h,)+tail for i,edge in enumerate(edges) if (mask>>i)&1 and h in edge
            for tail in paths(mask^(1<<i), sum(edge)-h,x) if h not in tail]

def through(mask,h,x,A):
    ways = paths(mask,h,x)
    return bool(ways) and all(A.intersection(w) for w in ways)

@lru_cache(None)
def stop(mask,h,x,A):
    if not through(mask,h,x,A):
        return False
    for i,edge in enumerate(edges):
        if mask>>i&1 and not paths(mask^(1<<i),h,x):
            c = next(v for v in edge if paths(mask^(1<<i),h,v))
            if through(mask,h,c,A):
                return False
    return True

def configurations(B):
    for mask in range(16):
        if not mask&B:
            opened = bin(mask).count('1')
            yield mask,p**opened*(1-p)**(4-bin(B).count('1')-opened)

def component(mask,h):
    return frozenset(x for x in range(4) if paths(mask,h,x))

@lru_cache(None)
def explore(state):
    B,h,L,A = state
    transitions = defaultdict(Q)
    prob,terminal,exitmass = [[Q(0)]*4 for _ in range(3)]
    for mask,weight in configurations(B):
        for x in range(4):
            prob[x] += weight*through(mask,h,x,A)
            terminal[x] += weight*stop(mask,h,x,A)
            count = 0
            for i,edge in enumerate(edges):
                if B>>i&1 or x not in edge:
                    continue
                j = sum(edge)-x
                closed = mask & ~(1<<i)
                S = component(closed,h)|L
                if j in S or not stop(closed,h,x,A):
                    continue
                assert stop(mask,h,x,A)
                count += 1
                transitions[(star(x),j,frozenset([x]),S)] += p*weight
                exitmass[x] += weight
            if x!=h or h not in A:
                assert count <= int(stop(mask,h,x,A))  # degree two minus one
    return prob,terminal,exitmass,transitions

@lru_cache(None)
def rem(state,m,x):
    if m<0:
        return explore(state)[0][x]
    return -sum(w*rem(child,m-1,x) for child,w in explore(state)[3].items())

empty = frozenset()
o = (0,0,empty,frozenset([0]))
a = (1,0,empty,frozenset([1]))
outer = defaultdict(Q)
for mask,weight in configurations(1):
    A = component(mask,0)
    if 1 not in A:
        outer[(star(0),1,frozenset([0]),A)] += p*weight
seen = set()
pending = [a,o,*outer]
while pending:
    state = pending.pop()
    if state in seen:
        continue
    seen.add(state)
    P0,Z0,ex,trans = explore(state)
    pending.extend(trans)
    for x in range(4):
        reconstructed = Z0[x]
        for child,weight in trans.items():
            B,j,_,_ = child
            deleted = sum(w for mask,w in configurations(B) if paths(mask,j,x))
            reconstructed += weight*(deleted-explore(child)[0][x])
        assert reconstructed == P0[x]
for x in range(4):
    delta = sum(w for mask,w in configurations(0) if paths(mask,0,x) and not paths(mask&~star(1),0,x))
    deleted = sum(w for mask,w in configurations(star(0)) if paths(mask,1,x))
    assert delta == explore(a)[0][x]+sum(outer.values())*deleted-sum(w*explore(child)[0][x] for child,w in outer.items())
assert rem(o,0,2)==-2*p**4*(1-p) and sum(explore(o)[2][1:])==0
assert rem(a,0,2)-sum(w*rem(st,-1,2) for st,w in outer.items())==-p**4*(1-p)
assert rem(a,1,0)-sum(w*rem(st,0,0) for st,w in outer.items())==p**6*(1-p)
print('PASS: cycle C4, p=1/3, reachable states',len(seen),'including both direction branches')
