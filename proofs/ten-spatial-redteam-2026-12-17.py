"""Exact checks of the d=10 estimates in the accompanying report.

Run with Python 3.9+ and assertions enabled. No project modules are imported.
The archive is read only in the optional final comparison. No files are written.
This checks deterministic inequalities given the probability and analytic lemmas.
"""
from fractions import Fraction as R
from functools import lru_cache
from itertools import combinations_with_replacement, zip_longest
from math import comb, factorial, isqrt, lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run without -O')

P, L, v = map(R, ('.053978375397', '1.30', '.046'))
z, p0, c = 20*P, R(1, 19), R(18, 19)
M, K, scale = 192, 65536, 2**192


def dec(x, digits=15):
    d = 10**digits
    a = -((-x*d)//1)
    return f'{a//d}.{a%d:0{digits}d}'


def sqrt_up(x):
    t = 10**24
    y = R(1+isqrt((x*t*t)//1), t)
    assert y*y >= x
    return y


# Each d-dimensional path has a specified sequence of signed coordinate steps.
# Split on the number of pairs of cancelling steps on the last coordinate.
@lru_cache(None)
def ways(x):
    if not x:
        return (1,) + (0,)*(M//2)
    h, a = sum(x), x[-1]
    shorter = ways(x[:-1])
    return tuple(sum(comb(h+2*r, a+2*i)*comb(a+2*i, i)*shorter[r-i]
                     for i in range(r+1)) for r in range((M-h)//2+1))


@lru_cache(None)
def prob(x):
    assert len(x) == 10
    h = sum(x)
    coeff = [R(0)]*(M+1)
    for j, num in enumerate(ways(x)):
        coeff[h+2*j] = R(num, 20**(h+2*j))
    return coeff


origin = (0,)*10
ret = prob(origin)


def returns():
    # Both directed endpoints, odd/even sublattices separately. u_i(r) is the
    # walk probability at i ones. Check directly through M for all 11 states.
    sample = [prob((0,)*(10-i)+(1,)*i) for i in range(11)]
    lo = [scale]+[0]*11
    hi = lo[:]
    left, right = [scale]*5, [scale]*5
    for r in range(1, 2*K+1):
        for i in range(r % 2, 11, 2):
            den = 10*(r+i)
            lo[i] = r*((10-i)*lo[i+1]+i*lo[i-1])//den
            hi[i] = (r*((10-i)*hi[i+1]+i*hi[i-1])+den-1)//den
            if r <= M:
                assert lo[i] <= sample[i][r]*scale <= hi[i]
        if r % 2 == 0:
            for j in range(1, 5):
                w = comb(r+j-1, j-1)
                left[j] += w*lo[0]
                right[j] += w*hi[0]
    assert R('.954')**2 > R(10, 11)
    # exp(t) >= t^8/8! at t=11*256/120 is enough for the Gaussian tail.
    assert R('.954') + 16*factorial(8)/R(11*256, 120)**8 < 1
    J = {}
    for j in range(1, 5):
        tail = R(2, (5-j)*K**(5-j)*factorial(j-1))
        for i in range(1, j):
            tail *= 2+R(i, K)
        J[j] = R(left[j], scale), R(right[j], scale)+tail
        print('J', j, 'upper', dec(J[j][1], 19), 'width', dec(J[j][1]-J[j][0], 24))
    return J


J = returns()


@lru_cache(None)
def green(x, j):
    # Retain exact parity and bound the rest by integrals of |s|^r.
    w = [comb(r+j-1, j-1) for r in range(M+1)]
    extra = J[j][1] - sum(a*b for a, b in zip(ret, w))
    assert extra > 0
    if sum(x) % 2:
        extra = (extra+R(M+j, M+1)*(extra+w[M]*ret[M]))/2
    return sum(a*b for a, b in zip(prob(x), w))+extra


def seed():
    # The displayed d=10 intervals in triangle-paper/seed.tex, including the
    # sign of the subtracted origin term and both endpoints of the bypass.
    j, k, u = map(R, ('1.05954374', '1.05954375', '1.20560749'))
    assert j < J[1][0] <= J[1][1] < k and J[2][1] < u and c*j > 1
    p = p0
    pairs = (c/(1-p*p))**2*(380*c*c*u+(-800+760*p)*j+400-380*(c*j-1)**2)
    bypass = c*(k-1)-2*p*c*(c*j+p)/(1-p*p)+p+p*p*(c*(k-1)-p)
    inv = 1-20*p/(1+p+c*bypass)+p*p*pairs/2
    assert 0 < inv < 1/R('95.63')
    print('seed chi inverse upper', dec(inv))


seed()


class Poly:
    def __init__(self, seq):
        self.v = tuple(map(R, seq)) or (R(0),)

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly([other])
        return Poly(a+b for a, b in zip_longest(self.v, other.v, fillvalue=0))

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(a*other for a in self.v)
        out = [R(0)]*(len(self.v)+len(other.v)-1)
        for i, a in enumerate(self.v):
            if a:
                for j, b in enumerate(other.v):
                    if b:
                        out[i+j] += a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        return Poly([1]) if n == 0 else self*self**(n-1)

    def diff(self):
        return Poly(i*a for i, a in enumerate(self.v) if i)

    def at(self, x):
        assert len(self.v) <= M+1
        return sum(a*b for a, b in zip(self.v, prob(x)) if a and b)


s = Poly([0, 1])
Y = (1+(-1)*s*s)*R(1, 10)


def prefixes(n):
    # Coefficients of (1-u^2) sum_m (20su-19u^2)^m.
    def part(j):
        a = [0]*max(1, j+1)
        for i in range(j//2+1):
            a[j-2*i] = comb(j-i, i)*20**(j-2*i)*(-19)**i
        return Poly(a)
    all_b = [(part(j)+(-1)*part(j-2))*P**j for j in range(n+1)]
    for j, b in enumerate(all_b[1:], 1):
        assert sum(b.v) == P**j*20*19**(j-1)
    return sum(all_b[:-1]), all_b[-1]


# Coefficients of the constant, J_1,...,J_4 via s^i/g^j = s^(i-1)(g^-j-g^(1-j)).
@lru_cache(None)
def basis(i, j):
    if not j:
        return (ret[i], 0, 0, 0, 0)
    if not i:
        return tuple(int(h == j) for h in range(5))
    return tuple(x-y for x, y in zip(basis(i-1, j), basis(i-1, j-1)))


def integral(poly, j):
    row = [sum(a*basis(i, j)[k] for i, a in enumerate(poly.v) if a) for k in range(5)]
    return row[0]+sum(a*J[k][int(a > 0)] for k, a in enumerate(row[1:], 1))


def positive(values, eps):
    # Prove P+eps >= 0 on [0,1] by adaptive midpoint subdivision in Bernstein form.
    if not values:
        return 0
    vals = [values[0]+eps, *values[1:]]
    n = len(vals)-1
    coeff = [sum(vals[j]*R(comb(i, j), comb(n, j)) for j in range(i+1)) for i in range(n+1)]
    den = lcm(*(x.denominator for x in coeff))
    def visit(row, depth):
        if min(row) >= 0:
            return 1
        assert depth < 12 and row[0] >= 0 and row[-1] >= 0
        a, b = [], []
        for i in range(n+1):
            a.append(row[0]*2**(n-i))
            b.append(row[-1]*2**(n-i))
            row = [l+r for l, r in zip(row, row[1:])]
        return visit(a, depth+1)+visit(b[::-1], depth+1)
    return visit([int(x*den) for x in coeff], 0)


checks = []


def absolute(poly, factor, j, eps):
    even, odd = poly.v[::2], poly.v[1::2]
    checks.append(positive(even, eps)+positive(odd, eps))
    def lift(y):
        return Poly(t for a in y for t in (a, 0))
    envelope = lift(even)+lift(odd)*(1+s*s)*R(1, 2)+4*eps
    val = integral(envelope*factor, j)
    assert val >= 0
    return val


# Independent enumeration by multiplicities of absolute coordinates, including zeros.
shapes = [x for x in combinations_with_replacement(range(9), 10) if 1 <= sum(x) <= 8]
ones = [(0,)*(10-j)+(1,)*j for j in range(2, 11)]
near = [x for x in shapes if 2 <= sum(x) <= 6]
far = [x for x in shapes if sum(x) in (7, 8)] + ones[-2:]
starts = ones+[(0,)*9+(2,), (0,)*9+(3,), (0,)*8+(1, 2)]
assert (len(near), len(far), len(starts)) == (28, 39, 12)


def norm2(x):
    return sum(a*a for a in x)


def weighted_green(x):
    return c*c*(green(x, 3)+(norm2(x)-1)*green(x, 2))/3


seed_v = max(map(weighted_green, starts))
assert seed_v < R('.035')
print('seed V upper', dec(seed_v))


def short():
    head, q = prefixes(16)
    ha = head+(-1)
    hr = ha+(-z)*s
    def errors(h, n, b):
        return sum(comb(n, j)*absolute(s**b*h**(n-j)*q**j, L**j, j, R(2, 10**9))
                   for j in range(1, n+1))
    orig, peak = [], []
    for j in (1, 2, 3):
        poly = s*ha**j
        e = errors(ha, j, 1)
        orig.append(poly.at(origin)+e)
        peak.append(e+max(poly.at(x) if sum(x) < 7 else (c*(19*P)**15)**j*green(x, j)
                          for x in shapes))
    powers = [(ha**j).at(origin)+errors(ha, j, 0) for j in range(2, 5)]
    remote = (hr**2).at(origin)+errors(hr, 2, 0)
    c2 = L**4*integral(s*s, 4)
    for label, data, caps in [('d_j(0)', orig, ('.058184', '.020922', '.046403')),
                              ('D_j', peak, ('.007048', '.016791', '.030505')),
                              ('powers', powers, ('.081', '.0645', '.422')),
                              ('remote and C2', [remote, c2], ('.013345', '1.145'))]:
        print(label, *map(dec, data))
        assert all(a < R(b) for a, b in zip(data, caps))
    assert orig[0]-P < R('.00421') and z*R('.00421')+remote/2 < R('.0113')
    assert max(2*orig[0]+orig[1], R(1, 20)+2*peak[0]+peak[1]) < R('.138')
    assert max(orig[0]+2*orig[1]+orig[2], peak[0]+2*peak[1]+peak[2]) < R('.148')
    assert peak[0]+peak[1] < R('.024') and peak[1]+peak[2] < R('.048')
    assert 3*orig[0]+3*orig[1]+orig[2] < R('.284003')
    print('U upper', dec(3*orig[0]+3*orig[1]+orig[2]))
    assert len(checks) == 17


short()


def moments():
    # Main paper's first row. Compute the marked constants from the local caps.
    eps, m, ai, daa, qa, a0, a4, cs, ca, c2 = map(R, (
        '.00421', '.0113', '.0582', '.021', '.081', '.0645', '.422', '.138', '.148', '1.145'))
    plus, delta = 19*P*v/(1-20*P*P), 190*P*P*v
    w1, vg = ai+plus, z*(ai+plus)
    md, bstar = 1+m, 2*m+a0
    A = md+bstar
    g0, gp, alpha = [z*t/1000 for t in (24, 72, 96)]
    be = max(bstar, sqrt_up(m/20)+2*qa+a0)
    q = alpha*(1+be)+z*ca*bstar
    h0 = g0*md+gp*max(2*eps+daa, 2*v)
    hn = (vg+(1+qa)/4+19*v)/20
    hb = max(plus, v+(w1-v)/10, hn-R(1, 80))
    exc = max(0, w1-hb)+20*max(0, hn-hb)
    jstar = max(v**2, ai*(2*eps+daa))
    h2 = z*(A*hb+exc*jstar)+g0*delta+z*(cs*delta/2+ca*plus)
    od = z*z*(max(ai, v)*c2*sqrt_up(qa*a4)+2*cs*ca*delta)/4
    oe = z*z*(v*ca**2+(vg-v)*cs**2*qa+(plus-v)*cs**2*20*daa
              +R(9, 4)*cs*ca*plus+R(3, 2)*cs**2*delta)
    br = z*(hb*((1+be)*alpha+bstar*z*(cs+ca))*A+exc*(1+be+bstar)*ai*h0)
    carry = (sqrt_up(z*vg*A)+sqrt_up(z*(2*cs*delta+ca*plus)))**2/4
    step = (sqrt_up(br)+sqrt_up((od+oe)*A))**2+carry*h0
    H, rho, H2, cost = map(R, ('.0333534541', '.1768459982', '.0731174714', '.0422059297'))
    assert vg >= w1 >= plus >= v and ai >= v and q+H <= rho < 1
    assert h0 <= H and h2 <= H2 and step <= cost
    for k, t in [('Q+', plus), ('Vg', vg), ('QD', delta), ('hb', hb), ('H0', h0),
                 ('rho0', q+h0), ('H2', h2), ('bridge', br), ('oD', od), ('oE', oe),
                 ('K2', carry), ('carry charge', carry*h0), ('K', step)]:
        print(k, dec(t))
    # Sum j=2l+i directly, with nonnegative coefficients, using geometric moments.
    def quadratic(a, b, i, const=0):
        t = rho*rho
        a, b = a+i*b, 2*b
        return rho**i*((const+a*a)/(1-t)+2*a*b*t/(1-t)**2+b*b*t*(1+t)/(1-t)**3)
    def full(a, b):
        return quadratic(a, b, 0)+quadratic(a, b, 1)
    so, se = [quadratic(sqrt_up(A*H2), sqrt_up(A*cost/rho), i,
                        3*delta*H/2+plus*alpha*A)+i*delta for i in (0, 1)]
    odd, even = A*H/(1-rho**2), m+A*H*rho/(1-rho**2)
    wrong = m+A*h0*R('.177')/(1-R('.177')**2)
    assert even < R('.017988') < wrong and so < R('.14665105')
    source = md*(eps+daa)
    src2 = ((eps+daa)*delta+md*(eps+w1-p0))/4
    four = [(eps*md, eps*delta), (eps*A*H/(1-rho), eps*(so+se-delta)),
            (source*H/(1-rho), full(sqrt_up(src2*H)+sqrt_up(source*H2), sqrt_up(source*cost/rho))),
            (H/(20*(1-rho)), full(sqrt_up(H)+sqrt_up(H2), sqrt_up(cost/rho))/20)]
    r0 = sum(a for a, b in four)
    r1 = sum(sqrt_up(a*b) for a, b in four)
    r2 = sum(b for a, b in four)
    # Exponential generating polynomials through order two (divide by 2! once).
    def jet(a, b, d):
        return Poly([a, b, d/2])
    l0, l1 = 1/(1-P), 1/(1-P*P)
    k = jet(l0, P*l1, P*l1)*jet(r0, r1, r2)*(19*P)
    k0, k1, k2 = k.v[:3]
    assert k0 < R('.00814')
    inv = Poly([1/(1-k0), k1/(1-k0)**2, k2/(1-k0)**2+k1**2/(1-k0)**3])
    gf = jet(l0, l1, l1)
    psi = jet(odd+even, sqrt_up((odd+even)*(se+so)), se+so)*R(19, 20)*(1/(1-eps))
    Z = (1+psi)*gf*inv*z
    Ncor = Z*jet(r0, r0+r1, r0+2*r1+r2)
    N2, F2 = se+so+2*Ncor.v[2], 2*Z.v[2]
    nb, nplus = 1+even+Ncor.v[0], 1+even+odd+Ncor.v[0]
    assert N2 < R('.445304') and F2 < R('1.836673') and 2-nplus > R('.9351')
    print('E, S_O, erroneous E', *map(dec, (even, so, wrong)))
    print('r0, r1, r2', *map(dec, (r0, r1, r2)))
    print('N2, F2, 1-N upper', *map(dec, (N2, F2, nplus-1)))
    mu, y, a, b, h = (1-eps)/19, R('1.29'), R('.07013084'), R(20, 9), R(1, 2)
    corr = (1+psi)*gf*(inv+(-1))*z
    B = (1+mu-19*P*r0)/(1-mu*mu)-2*corr.v[2]
    error = z*psi.v[0]*l0+corr.v[0]
    assert psi.v[0] < 1 and y*P*l1/(1-eps) <= a and a*b <= 1-h-P and 19*a >= h
    assert B >= R('.95295544') and nb <= R('1.02708110')
    assert error <= R('.07061358') and nplus <= R('1.06489928')
    low = y*R('.95295544')-R('1.02708110')-a*b*R('.017988')/(1-h-P) \
          -(19*a*(1-mu)+a*a*b)*R('.14665105')
    high = min(y*(1-rate*(1-g-mu)-R('.07061358'))-g*R('1.06489928')
               for rate in (z*l1, 20*mu) for g in (h, 2))
    assert low > R('.009174') and high > R('.041304')


moments()


def spatial():
    m, n2, f2 = R('.91'), R('.65'), R('2.10')
    b = ((1+(-1)*s)*n2+L*f2)*(L/m)
    a = b*(1+(1+s)*(L*f2/(5*m)))
    H, q = prefixes(38)
    H1, q1 = H.diff(), q.diff()
    H2, q2 = H1.diff(), q1.diff()
    def I(T, C, j):
        return absolute(T, C, j, R(1, 10**15))
    A = I(H*q, L, 1)
    B = I(s*H1*q, L, 1)+I(H2*q, L*Y, 1)
    def weighted(F, i):
        return (I(F*s*q1, L**(i+1), 1+i)+I(F*q2, L**(i+1)*Y, 1+i)
                +I(F*q1, 2*L**i*Y*b, 2+i)+I(F*q, L**i*a, 2+i))
    VH, VV = weighted(H, 0), weighted(q, 1)
    E1 = L**2*integral(q1**2*Y, 2)
    E2 = integral(q**2*b**2*(1+s), 3)/10
    mass = L**2*integral(q**2, 2)
    energy = (sqrt_up(E1)+sqrt_up(E2))**2
    print('A, B, VH, VV', *map(dec, (A, B, VH, VV)))
    print('E1, E2, mass, energy', *map(dec, (E1, E2, mass, energy)))
    # Use the 20 shifts, independently of the antiderivative in the primary proof.
    direct, shift = s*H*H1, H*H2*R(1, 20)
    def head(x):
        ans = direct.at(x)-shift.at(x)
        for i in range(10):
            for a in (-2, 2):
                y = tuple(sorted(x[:i]+(abs(x[i]+a),)+x[i+1:]))
                ans += shift.at(y)/20
        assert ans > 0
        return ans
    near_rows, far_rows = {}, {}
    for x in near:
        w = norm2(x)
        near_rows[x] = (head(x), 2*B+w*A+2*sqrt_up(w*A*B), energy+w*mass/2)
    for x in far:
        far_rows[x] = ((19*P)**74*weighted_green(x), B+VH, VV)
    assert len(checks) == 28
    print('absolute integrals, Bernstein leaves', len(checks), sum(checks))
    for name, rows, shape in [('near', near_rows, ones[0]), ('far', far_rows, ones[5])]:
        x = max(rows, key=lambda y: sum(rows[y]))
        assert x == shape
        print(name, x, *map(dec, rows[x]), 'total', dec(sum(rows[x]), 18))
    target = R(4497050201376442383, 10**20)
    assert max(map(sum, near_rows.values())) < target < R('.044971') < v
    assert max(map(sum, far_rows.values())) < R('.032021')
    # Optional comparison. All bounds above are independent of stored output.
    archive = Path(__file__).resolve().parents[1]/'outputs/weighted-prefix-output-2026-12-16.json'
    if archive.exists():
        data = json.loads(archive.read_text())
        assert R(data['upper']) == target
        for name, rows in [('near', near_rows), ('far', far_rows)]:
            def key(r):
                return tuple(sorted([0]*(10-len(r['shape']))+r['shape']))
            old = {key(r): r for r in data[name]}
            assert len(data[name]) == len(rows) and old.keys() == rows.keys()
            for x, (h, mix, tail) in rows.items():
                o = old[x]
                assert sum(R(o[k]) for k in ('head', 'mixed', 'tail')) == R(o['total'])
                if name == 'near':
                    assert 0 <= R(o['head'])-h < R(1, 10**21)
                assert h+mix+tail <= R(o['total']) <= target
        print('archive comparison passed on 67 orbits')


spatial()
Q = p0+(1-p0)/(20*R('95.63')*(1-R('.285')))
assert Q == R(1385509, 25982671) < R('.053325') < P
assert R('.285')/p0 == R('5.415')
print('All deterministic checks passed. No percolation event identity was tested by the program.')
