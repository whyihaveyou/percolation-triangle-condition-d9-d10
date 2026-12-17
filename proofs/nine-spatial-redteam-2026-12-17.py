"""Independent d=9 spatial certificate. Python 3.9+, stdlib only, no writes.
Run with python3 -B. Existing code and archives enter only in the final
comparison and a separate stress test of the original moment calculation.
The percolation hypotheses and the analytic reductions are in the companion note.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('assertions are necessary')

p0, P, L, D = F(1,17), F(3,50), F(13,10), 9
n, c, z = 18, 1-p0, 18*P

def dec(x, upper=True, digits=16):
    # Exact decimal rounding (also for negative counterexamples).
    m = 10**digits
    y = -(-x*m//1) if upper else x*m//1
    return ('-' if y < 0 else '') + f'{abs(y)//m}.{abs(y)%m:0{digits}d}'

def show(name, *xs):
    print(name, *(dec(x) for x in xs), flush=True)

def sqrt_up(x):
    y = F(1 + isqrt(x * 10**40 // 1), 10**20)
    assert y*y >= x >= 0
    return y

# Exact counts to every needed orbit, using the exchangeability identity in the note.
def partitions(m, maximum=10, slots=9):
    if m == 0:
        yield ()
    elif slots:
        for i in range(1, min(m, maximum)+1):
            for rest in partitions(m-i, i, slots-1):
                yield (i,) + rest

shapes = [x for m in range(11) for x in partitions(m)]
near = [x for x in shapes if sum(x) <= 8]
far = [x for x in shapes if sum(x) in (9,10)]
assert (len(near), len(far)) == (67,71)

def canon(x):
    return tuple(sorted((abs(i) for i in x if i), reverse=True))

def shifted(x):
    v = x + (0,)*(9-len(x))
    return Counter(canon(v[:i] + (v[i]+step,) + v[i+1:])
                   for i in range(9) for step in (2,-2))

def count_walks(points, steps):
    todo, edges = set(points), {}
    while todo:
        x = todo.pop()
        v = x + (0,)*(9-len(x))
        edges[x] = Counter(canon(v[:i] + (v[i]-1,) + v[i+1:]) for i in range(9))
        todo.update(set(edges[x]).difference(edges))
    table = {x: [int(not x)] for x in edges}
    rows = [[], []]
    for x, pred in edges.items():
        rows[sum(x)%2].append((sum(x),table[x],[(table[y],b) for y,b in pred.items()]))
    for r in range(1,steps+1):
        for _,out,_ in rows[1-r%2]:
            out.append(0)
        for a,out,pred in rows[r%2]:
            q, rem = divmod(2*r*sum(row[r-1]*b for row,b in pred), r+a)
            assert rem == 0
            out.append(q)
    return table

R = 288
counts = count_walks(set(shapes).union(*(shifted(x) for x in near)), R)
ax_counts = count_walks([(16,)], 1152)
assert counts[()][0:7] == [1,0,18,0,918,0,20*(9+9*9*8+36*comb(9,3))]
assert counts[()] == ax_counts[()][:R+1]
assert counts[(2,)][2] == 1 and counts[(1,1)][2] == 2
assert ax_counts[(16,)][16] == 1

# Return probabilities. Downward fixed-point arithmetic on alternating parity states.
K, scale = 400**2, 2**175
assert F(905,1000)**2 > F(9,11)
assert 16*factorial(6) / F(11*256,108)**6 < F(5,1000)
assert 2*F(91,100)**9 < 1
row = [scale] + [0]*D
acc = [0] + [scale]*4
for r in range(1,2*K+1):
    for i in range(r%2,D+1,2):
        total = i*row[i-1] + ((D-i)*row[i+1] if i < D else 0)
        row[i] = r*total//(D*(r+i))
    if r%2:
        continue
    if r <= 1152:
        assert row[0]*n**r <= scale*ax_counts[()][r] <= (row[0]+r)*n**r
    for j in range(1,5):
        acc[j] += comb(r+j-1,j-1)*row[0]
J = {}
for j in range(1,5):
    tail = prod((2+F(i,K))/i for i in range(1,j)) / ((F(9,2)-j)*isqrt(K)**(9-2*j))
    error = F(K*(2*K)*comb(2*K+j-1,j-1),scale)
    lo = F(acc[j],scale)
    J[j] = lo, lo + error + tail
    print('J'+str(j), dec(lo, False, 20), dec(J[j][1], True, 20))

@lru_cache(None)
def partial(x,j,axis=False):
    raw = (ax_counts if axis else counts)[x]
    a = 0
    for r,t in enumerate(raw):
        a = a*n + comb(r+j-1,j-1)*t
    return F(a, n**(len(raw)-1))

def green(x,j,axis=False):
    cutoff = len((ax_counts if axis else counts)[x])-1
    assert cutoff%2 == 0
    tail = J[j][1]-partial((),j,axis)
    assert tail > 0
    if sum(x)%2:
        # p_(2k+1)(x) <= p_(2k)(0). Include the time cutoff in the tail.
        tail += F(comb(cutoff+j-1,j-1)*counts[()][cutoff], n**cutoff)
        tail *= F(cutoff+j,cutoff+1)
    return partial(x,j,axis)+tail

def wgreen(x):
    return c*c*(green(x,3)+(sum(i*i for i in x)-1)*green(x,2))/3

axis = green((16,),3,True)
seed0 = c*c*(J[3][1]-J[2][0])/3
seed_orbits = [(2,), (3,), (2,1)] + [(1,)*i for i in range(2,10)]
seed1 = max(map(wgreen, seed_orbits))
show('axis, initial W(0 or e), initial W(rest)',axis,seed0,seed1)
assert seed0 < F('.113824') and seed1 < F('.050894')

# At p0 the signs of the two return terms in the cavity lower bound matter.
Jl, Ju = J[1]
assert c*Jl > 1
bypass = c*(Ju-1) - 2*p0*c*(c*Jl+p0)/(1-p0**2) + p0 + p0**2*(c*(Ju-1)-p0)
pair = (c/(1-p0**2))**2 * (n*(n-1)*c*c*J[2][1]-2*n*(n-p0*(n-1))*Jl
                            + n*n - n*(n-1)*(c*Jl-1)**2)
invchi = 1-n*p0/(1+p0+c*bypass) + p0*p0*pair/2
assert 0 < invchi < 1/F('70.90959')
print('seed chi lower',dec(1/invchi,False))

# Coefficients in s. Quotients by g are handled by repeated division at s=1.
class Poly(tuple):
    def __new__(cls, a):
        v = list(map(F, a))
        while len(v)>1 and not v[-1]:
            v.pop()
        return tuple.__new__(cls, v or [F(0)])
    def __add__(self, other):
        b = aspoly(other)
        out = [F(0)]*max(len(self),len(b))
        for v in (self,b):
            for i,t in enumerate(v):
                out[i] += t
        return Poly(out)
    __radd__ = __add__
    def __neg__(self):
        return Poly(-x for x in self)
    def __sub__(self, b):
        return self+(-aspoly(b))
    def __rsub__(self, b):
        return aspoly(b)+(-self)
    def __mul__(self, other):
        b = aspoly(other)
        out = [F(0)]*(len(self)+len(b)-1)
        for i,a in enumerate(self):
            if a:
                for j,t in enumerate(b):
                    if t:
                        out[i+j] += a*t
        return Poly(out)
    __rmul__ = __mul__
    def __pow__(self,r):
        assert r >= 0
        return prod([self]*r, start=aspoly(1))
    def der(self):
        return Poly(i*v for i,v in enumerate(self) if i)
    def at(self,x):
        total = F(0)
        for a in reversed(self):
            total = total*x+a
        return total

def aspoly(a):
    return a if isinstance(a,Poly) else Poly([a])

s = Poly([0,1])
g = 1-s
Y = (1-s*s)*F(1,D)
B = [aspoly(1), n*s, (n*s)**2-n]
for r in range(3,39):
    B.append(n*s*B[-1]-(n-1)*B[-2])
assert all(b.at(1) == n*17**(i-1) for i,b in enumerate(B) if i)
walk = [b*P**i for i,b in enumerate(B)]

def coeff(pol,x=()):
    assert len(pol) <= len(counts[x])
    return sum(v*F(counts[x][i],n**i) for i,v in enumerate(pol) if v)

def integrate(pol,j):
    total = F(0)
    while j:
        remainder = sum(pol)
        total += remainder*J[j][int(remainder>0)]
        # pol = remainder + (1-s)*quotient
        q = [-remainder]
        for t in pol:
            q.append(q[-1]+t)
        assert q[-1] == 0
        pol = Poly(q[1:-1])
        j -= 1
    return total + coeff(pol)

# Prove positivity on [a/q,(a+1)/q] by the change t >= 0,
# x=(a+(a+1)t)/(q(1+t)). Test ordinary integer coefficients after clearing.
cells = Counter()
def certify(v, slack):
    p = Poly(v)+slack
    d = len(p)-1
    den = lcm(*(t.denominator for t in p))
    co = [int(t*den) for t in p]
    def interval(a,q,depth):
        v = [co[-1]]
        for j in range(1,d+1):
            c0 = co[-1-j]*q**j
            v = [a*x + (a+1)*y + c0*comb(j,i)
                 for i,(x,y) in enumerate(zip(v+[0],[0]+v))]
        if min(v) >= 0:
            cells[depth] += 1
            return
        assert depth < 12 and v[0] >= 0 and v[-1] >= 0, (a,q,depth)
        for k in range(3):
            interval(3*a+k,3*q,depth+1)
    interval(0,1,0)

def envelope(pol, slack):
    certify(pol[::2],slack)
    certify(pol[1::2],slack)
    # x^(2i+1) -> (x^(2i)+x^(2i+2))/2 in the odd part.
    out = [F(0)]*(len(pol)+1)
    for i,t in enumerate(pol):
        out[i-i%2] += t/2
        out[i+i%2] += t/2
    return Poly(out) + 4*slack

# Spatial unweighted domination, including the fourth convolution.
H, Q = sum(walk[1:16]), walk[16]
def profile(h,r,offset,eps=F(1,10**8)):
    tail = sum(comb(r,i)*L**i*integrate(envelope(s**offset*h**(r-i)*Q**i,eps),i)
               for i in range(1,r+1))
    return s**offset*h**r,tail

def power0(h,r):
    head, tail = profile(h,r,0)
    return coeff(head)+tail

origin, nearest, rest, far1 = [], [], [], None
for j in range(1,4):
    head, tail = profile(H,j,1)
    def entry(x):
        short = coeff(head,x) if sum(x)<7 else (c*(17*P)**15)**j*green(x,j)
        return short+tail
    origin.append(entry(()))
    nearest.append(entry((1,)))
    rest.append(max(entry(x) for x in near if sum(x)>=2))
    if j == 1:
        far1 = max(entry(x) for x in near if sum(x)>=3)
    show('d'+str(j)+' head, tail, total', coeff(head), tail, origin[-1])
qa, A0, A4 = [power0(H,j) for j in (2,3,4)]
remote = power0(H-z*s,2)
eps = origin[0]-P
Ai = P+(1-P)*eps
shift = 3*Ai + 3*origin[1]+origin[2]
assert 0 < eps < 1 and shift < F('.365189')
show('nearest', *nearest)
show('rest', *rest)
show('far1, qa, A0, A4, remote',far1,qa,A0,A4,remote)
show('eps, Ai, U',eps,Ai,shift)
price = p0 + c/(18*F('70.90959')*(1-F('.36520')))
assert price == F(103280167397,1721762845749) < F('.0599852') < P
assert F('.36520')/p0 == F('6.2084')
# Alternative certificate for the narrower display in the older unweighted note.
small = []
for j in (1,2,3):
    head,tail = profile(H,j,1,F(1,10**9))
    small.append(coeff(head)+tail)
shift_small = 3*(P+(1-P)*(small[0]-P)) + 3*small[1]+small[2]
assert shift_small < F('.365185') < shift
show('U with smaller certified deficits',shift_small)

# Use the proposed supersolution here. The six inequalities are tested below.
plus = list(map(F,['.030005466','.081466488','.224363381']))
minus = list(map(F,['.051383691','.110886824','.243939499']))
mass, first, second = [a+b for a,b in zip(plus,minus)]
ell = 1/(1-P*P)
F2 = ell*(z+17*P*(mass+2*first+(1+P)*second))
m0,u,v = F('.90'), F('.70'), F('2.40')
assert 1-mass >= m0 and second <= u and F2 <= v
muL = p0*(1-eps)
y,h,m,A,Bmin,Nb,E,S,Rhigh,Nplus = map(F,
    '1.299 .54 .05850511 .07822160 1.06214065 1.03000547 .03000547 .24393950 .08831590 1.08138916'.split())
phase = F(n,D-1)
assert 17*P*mass < n*muL and m <= muL < P and h <= 1-muL
assert Bmin <= 1/(1-muL) and y*P*ell <= A and A*phase <= 1-h-P and A*17 >= F(1,2)
assert 1+plus[0] <= Nb and E >= plus[0] and S >= minus[2]
assert Rhigh >= 17*P*mass/(1-P) and Nplus >= 1+mass
lm = y*Bmin-Nb-(A*phase/(1-h-P))*E-(A*17*(1-m)+A*A*phase)*S
hm = min(y*(1-r*(1-q-m)-Rhigh) - q*Nplus for q in (h,2) for r in (z*ell,n*m))
assert lm > F('.027749') and hm > F('.035027') and y < L
show('N minimum, max N2, max F2',1-mass,second,F2)
print('conditional phase margins lower',dec(lm,False),dec(hm,False))

# Weighted prefix. Construct the ten individual bounds as (numerator, pole order).
H, Q = sum(walk[:38]),walk[38]
Hp,Hpp,Qp,Qpp = H.der(),H.der().der(),Q.der(),Q.der().der()
b = L*(u*g+L*v)*(1/m0)
a = b*(1+(1+s)*(2*v*L/(D*m0)))
@lru_cache(None)
def upabs(pol):
    return envelope(pol,F(1,10**14))

terms = [(L*upabs(s*Hp*Q),1),(L*Y*upabs(Hpp*Q),1)]
for pol,k,mult in [(H,1,F(1)),(Q,2,L)]:
    terms += [(mult*L*upabs(s*pol*Qp), k), (mult*L*Y*upabs(pol*Qpp), k),
              (mult*2*Y*b*upabs(pol*Qp),k+1), (mult*a*upabs(pol*Q),k+1)]
assert len(terms) == 10
AH = integrate(L*upabs(H*Q),1)
BH = sum(integrate(t,i) for t,i in terms[:2])
DH = integrate(L*(1+s)*upabs(Hp*Q),0)
M = integrate(L*L*Q*Q,2)
e1 = integrate(L*L*Y*Qp**2,2)
e2 = integrate(Q**2*(L**3*v+L**2*u*g+2*L*u*Y*b)*(1/m0),3)
e3 = sum(integrate(t,i) for t,i in terms[6:8])
ev = (e1+e2+2*e3)/3
show('AH, BH, DH, M',AH,BH,DH,M)
show('energy A, inverse term, Laplacian cost, EV',e1,e2,e3,ev)
assert min(AH,BH,DH,M,e1,e2,e3) >= 0

def extra(w, reflect=False):
    cross = 2*sqrt_up(w*AH*BH) if w else F(0)
    if reflect:
        cross = min(cross,2*w*DH/D)
    return 2*BH+w*AH+ev+w*M/2+cross

# Independent weighted short term by conditioning on the sum of exchangeable steps.
# Precompute the affine dependence of the conditional expectation on |x|^2.
constant = [F(0)]*(2*len(H)-1)
slope = constant.copy()
for i,hi in enumerate(H):
    for j,hj in enumerate(H):
        r = i+j
        if r < 2:
            constant[r] += i*hi*hj
        else:
            constant[r] += hi*hj*F(i*j,r-1)
            slope[r] += hi*hj*F(i*(i-1),r*(r-1))
part1 = s*H*Hp
part2 = H*Hpp*F(1,18)
@lru_cache(None)
def half_shift(x):
    return coeff(part2,x)/18
short = {}
for x in near:
    w = sum(k*k for k in x)
    short[x] = coeff(constant,x)+w*coeff(slope,x)
    correction = sum(b*half_shift(t) for t,b in shifted(x).items())
    assert short[x] == coeff(part1-part2,x)+correction >= 0
assert shifted((2,)) == {():1,(4,):1,(2,2):16}
show('W(H,H) at 2e1, mixed terms, long-long', short[(2,)],extra(4)-ev-2*M,ev+2*M)
show('2e1 total, reflected',short[(2,)]+extra(4),short[(2,)]+extra(4,True))
assert short[(2,)]+extra(4,True) < F('.060180')

# Verify the frequency pairing and the eight images. A comparison before pairing fails.
P0 = sum(t*g**(3-i) for t,i in terms)
cap = F(1,10**7)+22*s**36+26*s**38+25*s**78+5*s**80
assert min(cap) >= 0
Rcap = cap-P0
witness = Rcap.at(F(-9,10))
assert witness < -138
certify((Rcap*(1+s)**3)[::2],F(0))
show('unpaired cap difference at s=-0.9',witness)
raw = integrate(P0,3)
cap_mass = integrate(cap,3)
assert raw > 0 and cap_mass > 0
perms = [(1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1)]
images = []
for sig in (-1,1):
    for perm in perms:
        x = tuple(sig*i for i in perm) + tuple(sig*(i+4 if i>0 else i-4) for i in perm)
        assert sorted(abs(i) for i in x) == list(range(1,9))
        images.append([[int(abs(i)==j)*(1 if i>0 else -1) for j in range(1,9)] for i in x])
seps = Counter()
for U in images:
    for V in images:
        C = [[i-j for i,j in zip(u,v)] for u,v in zip(U,V)]
        gram = [[sum(t[i]*t[j] for t in C) for j in range(8)] for i in range(8)]
        weight = gram[0][0]
        assert all(gram[i][j] == weight*(i==j) for i in range(8) for j in range(8))
        seps[weight] += 1
assert seps == {0:8,2:48,4:8} and 2*8*12**2 == 9*16**2
far_short = (17*P)**74 * max(map(wgreen,far))
mid = far_short+extra(143)
outer = far_short+sqrt_up(raw*(cap_mass+7*cap.at(1)*axis)/8)
show('P0/g^3, cap/g^3, distant head, middle zone, outer zone',raw,cap_mass,far_short,mid,outer)
near_values = {x:short[x]+extra(sum(i*i for i in x)) for x in near}
near_rest = max(near_values[x] for x in near if sum(x)>=3)
spatial = [near_values[x] for x in [(),(1,),(2,),(1,1)]] + [max(near_rest,mid,outer)]
show('near rest',near_rest)
show('all 5 classes',*spatial)
targets = list(map(F,['.138591','.137910','.062506','.073102','.070605']))
constraints = list(map(F,['.139','.138','.06251','.0732','.071']))
assert all(a < t < b for a,t,b in zip(spatial,targets,constraints))
print('polynomial certificate cells by ternary depth',sorted(cells.items()))

# Check the two Fourier integrals in the type-D term and the fourth convolution
# in the vector estimate, using the original closed constraints throughout.
W0, W1, Waxis, Wdiag, Wfar = constraints
I3 = F(1,n)+3*nearest[0]+3*nearest[1]+nearest[2]
J3 = 1+3*qa+A0
L3 = A0+2*(1-(1-P)**n)*qa
ell1 = 1-(1-p0)*(1-p0**3)**16
Qplus = max(Wdiag, W1-ell1)
Qdelta = comb(n,2)*P**2 * Wdiag
mdelta = z*eps+remote/2
Fm = 2*sqrt_up(mdelta*Qdelta)+sqrt_up(W0*A4)
# C=D*t*t and C*a at 0, at neighbours and in the remaining orbits.
Cs = max(2*Ai+origin[1], F(1,n)+2*nearest[0]+nearest[1],2*rest[0]+rest[1])
Ca = max(Ai+2*origin[1]+origin[2], nearest[0]+2*nearest[1]+nearest[2],
         rest[0]+2*rest[1]+rest[2])
energy_cap = F('.092145097')
assert I3**3*J3*L3**2 < energy_cap**3
oD = z*z*(Qplus*energy_cap+2*Cs*Ca*Qdelta)/4
show('I3, J3, L3, type D, Fm',I3,J3,L3,oD,Fm)

# Independently insert these values in the local moment formulas of U and M.
# This verifies the arithmetic only. The path and moment inequalities remain
# analytic obligations. All inputs are still pre-archive and pre-improvement.
def check_moment_arithmetic():
    d2,d3 = origin[1:]
    e1,e2,e3 = nearest
    r1,r2,r3 = rest
    ra,rb = z*r1,z*(r1+r2)
    assert ra < Ai and rb < d2 and Wdiag**2 < 2*Ai**2 and 3*Ai < 1
    assert max(Ai*(eps+d2),ra*(ra+rb)) <= mdelta
    M0 = 1+mdelta
    B = 2*mdelta+A0
    A = M0+B
    ell2 = 1-(1-p0**2)**2
    dl = 2*ell1*(16*ell2+p0**2)
    jratio = max(2*eps+d2,2*ra+rb)
    jmax = max(Ai*(2*eps+d2),ra*(2*ra+rb))
    jc = max(mdelta,eps+d2,ra+rb)
    g0 = z*max(d2,e1+e2-ell1**2,r1+r2)
    gp = g0+z*max(d3-n*ell1**3,e2+e3-ell1*dl-ell1**2,r2+r3)
    alpha = g0+gp
    be = max(B,eps+2*d2+d3,ra+2*rb+z*(r2+r3))
    Co = max(e1+2*e2+e3,r1+2*r2+r3)
    assert Co <= Ca
    q = alpha*(1+be)+z*(Co*(B-mdelta)+Ca*mdelta)
    H = M0*g0+jratio*gp
    rho = q+H
    assert 0 < rho < 1
    QN = W1-ell1
    Vt = max(QN-dl/4,Wfar,Wdiag-2*ell2-p0**2,Waxis-5*p0**2)
    X2 = max(Wdiag-(ell2+ell1**2)/2,Waxis-3*(2*p0**2+ell1**2)/4)
    Hn = (W0+(1+qa)/4+17*X2)/n
    hb = max((16*Wfar+2*W1)/18,(15*Wfar+3*X2)/18,Wfar,Hn-F(1,4*n))
    assert QN < hb and Vt < W0
    bp = max(0,W1-hb)+n*max(0,Hn-hb)
    H2 = z*(hb*A+bp*jmax)+(g0+z*Cs/2)*Qdelta+gp*Vt
    K2 = z*(sqrt_up(W0*A)+sqrt_up(2*Cs*Qdelta+Ca*Qplus))**2/4
    oE0 = z*z*(Cs*Ca*Qplus/4+Cs*Cs*Qdelta/2)
    oE = oE0+z*z*(Vt*Ca**2+(W0-Vt)*Cs**2*qa+2*Vt*Cs*Ca+Cs**2*Qdelta)
    def bridge(c0,c1):
        return z*(hb*A*(alpha*c0+z*(Cs+Ca)*B*c1)+bp*Ai*H*(c0+B*c1))
    K = (bridge(1+be,1)+A*(oD+oE)+K2*H
         +2*sqrt_up(bridge(0,1)*A*oD)+2*sqrt_up(bridge(jc,0)*A*oE0))
    tm,cb = sqrt_up(1+qa),sqrt_up(F(1,n)+2*e1+e2)
    bmax = max(F(1,n)+e1,r1,Ai)
    R1,K0 = (1+be+B)*sqrt_up(W0*qa),(1+be)*tm+B*sqrt_up(qa)
    jg = (q+z*max((1+Ai)*R1,Ai*(tm+cb)*K0+(Ai+bmax)*R1))/2
    Lb = max(e1,2*r1,7*far1,7*Wdiag/36)
    jh = z*(M0*(max(qa/n,d2/6)+Lb)+B*max((1+qa)/n,(2*Ai+d2)/6)
            +Ai*bmax*A+(F(3,n)+Lb)*Ai*B)/2
    Ct0,Ct1 = Cs+Ca,max(I3,3*r1+3*r2+r3)
    assert Ct1 <= Ct0
    Fstar = max(sqrt_up(mdelta*Qdelta), Ai**2+Ai*sqrt_up(Qplus*d2))
    jT = jg+sqrt_up(H*K2)+z*(Ct1*Fm+(Ct0-Ct1)*Fstar)/2
    show('rho, H, H2, K2, K, jh, jT',rho,H,H2,K2,K,jh,jT)

    c0 = M0*(eps+d2)
    a2 = ((eps+d2)*Qdelta+M0*(eps+QN))/4
    ordinary,directional = [],[]
    for e in (1,0):
        # S = rho^e/(1-rho^2) selects j odd for + and even for -.
        # D1 and D2 are derivatives of S, avoiding subtraction of two series.
        k = 1-rho**2
        S = rho**e/k
        D1 = S*(e/rho+2*rho/k)
        D2 = S*((2+4*e)/k+8*rho**2/k**2)
        def quadratic(a,b):
            return a*a*S+(2*a*b+b*b)*rho*D1+b*b*rho*rho*D2
        w = e*mdelta+A*H*S
        v = (e*Qdelta+(A*H2+3*Qdelta*H/2+Vt*alpha*A)*S
             +A*((K+2*jT*jh)*D1+jT**2*H*D2))
        dw = eps*(w+e)+(c0+F(1,n))*H*S
        dv = (eps*v+quadratic(sqrt_up(a2*H)+sqrt_up(c0*H2),sqrt_up(c0*K/rho))
              +quadratic(sqrt_up(H)+sqrt_up(H2),sqrt_up(K/rho))/n)
        ordinary.append((w,sqrt_up(w*v),v))
        directional.append((dw,sqrt_up(dw*dv),dv))
    for rows,limits in [(ordinary, ['.025168 .065597 .170966','.043876 .094006 .201409']),
                        (directional,['.006327 .012743 .025662','.003652 .011483 .036104'])]:
        for row,limit in zip(rows,limits):
            assert all(a <= F(b) for a,b in zip(row,limit.split()))
    # Exponential generating coefficients. Ordinary multiplication of the
    # quadratic jets handles the binomial multiplicities in the second moment.
    def jet(v):
        return Poly([v[0],v[1],F(v[2])/2])
    U = [jet(plus),jet(minus)]
    dirjet = list(map(jet,directional))
    ins = [ell*(P*jet((1,1,1))*dirjet[i]+dirjet[1-i]) for i in (0,1)]
    assert 17*P*sum(t[0] for t in ins) < 1
    for i in (0,1):
        diff = U[i]-jet(ordinary[i])-z*ins[i]-17*P*(U[0]*ins[i]+U[1]*ins[1-i])
        slack = [diff[j]*factorial(j) for j in range(3)]
        assert min(slack)>0
        print('new supersolution residual lower', '+-'[i],*(dec(x,False) for x in slack))
check_moment_arithmetic()

# Compare with the actual profile used in Appendix 20, only after reconstruction.
archive = json.loads((Path(__file__).resolve().parents[1]/'outputs/nine-space-audit-2026-12-16.json').read_text())
pr = archive['profile']
for j,(lo,hi) in J.items():
    l,r = map(F,archive['returns'][str(j)])
    assert l <= lo <= hi <= r
for key,values in [('origin',origin),('nearest',nearest),('rest',rest)]:
    assert len(pr[key]) == len(values) and all(x <= F(b) for x,b in zip(values,pr[key])),key
for key,t in dict(far1=far1,qa=qa,A0=A0,A4=A4,remote=remote,seed=seed1).items():
    assert t <= F(pr[key]),key
assert 1/invchi > F(pr['seed_chi'])
assert len(archive['space']) == 5 and all(x <= F(b) for x,b in zip(spatial,archive['space']))
for key,t in dict(energy=ev,axis=axis,raw=raw,tail_mass=cap_mass,middle=mid,outer=outer).items():
    assert t <= F(archive[key]),key
ad1,ad2,ad3 = map(F,pr['origin'])
archived_shift = 3*F(pr['Ai'])+3*ad2+ad3
gluing_shift = 3*(P+(1-P)*(ad1-P))+3*ad2+ad3
assert F(pr['cut']) == F('.3651854872579222')
assert archived_shift == F('.3651854872579223')
assert gluing_shift == F('.365185487257922468')
assert shift <= F(pr['cut']) < archived_shift < gluing_shift < F('.365189')
assert Ai <= F(pr['Ai']) and eps <= F(pr['eps'])
for key,amount in [('cut',F(pr['cut'])), ('archived Ai',archived_shift), ('gluing',gluing_shift)]:
    print('U using',key,dec(amount,True,18))
glue = json.loads((Path(__file__).resolve().parents[1]/'outputs/nine-gluing-2026-12-16.json').read_text())
for key,t in dict(I=I3,J=J3,L3=L3,m=mdelta,A4=A4,shifted_triangle=gluing_shift).items():
    assert 10**15*t <= glue['upper'][key],key
print('PASS independent conditional spatial estimates and archive comparisons')

# Separate control. Run the existing calculation under a non-main module name
# (the guarded output writer is never reached). Repeat the A4-dependent part
# with the old fourth-convolution display and keep every other parameter fixed.
def stress_old_bound():
    import runpy
    orig = Path(__file__).resolve().with_name('nine-gluing-2026-12-16.py')
    env = runpy.run_path(str(orig),run_name='read_only_gluing')
    assert env['shift'] == gluing_shift and env['result'] == glue
    def recalc(fourth):
        rt = env['rt']
        jt = env['jT'] + z*env['Ct1']*(rt(W0*fourth)-rt(W0*env['A4']))/2
        rho, A, H = (env[k] for k in ('rho','A','H'))
        rows = env['rows']
        old_ordinary, old_dir = env['base'],env['direction']
        new_ordinary, new_dir = [],[]
        for i in (0,1):
            # The change in ordinary second moment also enters the directional
            # second moment multiplied by epsilon. All other terms stay fixed.
            e = 1-i
            k = 1-rho*rho
            D1 = rho**e/k*(e/rho+2*rho/k)
            D2 = rho**e/k*((2+4*e)/k+8*rho**2/k**2)
            delta = A*(2*env['jh']*(jt-env['jT'])*D1+H*(jt**2-env['jT']**2)*D2)
            for target,source,change in ((new_ordinary,old_ordinary,delta),
                                         (new_dir,old_dir,env['eps']*delta)):
                weight,_,v = source[i]
                target.append((weight,rt(weight*(v+change)),v+change))
        mul = env['product']
        ins = [[ell*(P*mul((1,1,1),new_dir[i])[j]+new_dir[1-i][j]) for j in range(3)]
               for i in range(2)]
        return [[rows[i][k]-new_ordinary[i][k]-z*ins[i][k]
                 -17*P*sum(mul(rows[j],ins[i^j])[k] for j in range(2))
                 for k in range(3)] for i in range(2)]
    assert recalc(env['A4']) == env['residual']
    assert min(map(min,env['residual'])) > F('0.00000000161')
    bad = recalc(F('2.357046135'))
    assert all(t[0]>0 and t[1]<0 and t[2]<0 for t in bad)
    for i in (0,1):
        print('archived residual lower', '+-'[i],*(dec(x,False) for x in env['residual'][i]))
        show('counterfactual residual upper '+('+-'[i]),*bad[i])
    print('PASS original gluing replay, detected four failures with substituted A4')

stress_old_bound()
