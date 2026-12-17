"""Standalone rational mass certificate for model.tex. Only writes to stdout."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
import json

if not __debug__:
    raise RuntimeError('run without -O')

STOP = 4096
UNIT = 10**32


def sqrt_up(x):
    assert x >= 0
    scale = 10**14
    y = F(1 + isqrt(x.numerator * scale**2 // x.denominator), scale)
    assert (y - F(1, scale))**2 <= x < y*y
    return y


def ceilstr(x):
    u = -((-x.numerator * 10**10) // x.denominator)
    return f'{u // 10**10}.{u % 10**10:010d}'


def walk(d):
    # Lower integer enclosures at 10^{-32}, plus an upper error and a Gaussian tail.
    a = [UNIT] + [0] * d
    sums = [UNIT] * 3
    for r in range(1, 2 * STOP + 1):
        a = [r * (j * a[j-1] + ((d-j) * a[j+1] if j < d else 0))
             // (d * (r+j)) for j in range(d+1)]
        if r % 2 == 0:
            for i in range(3):
                sums[i] += a[0] * comb(r+i, i)
    assert 4 * (F(22*d, 7*16))**d < 64**2
    ret = {}
    for j in range(1, 4):
        low = F(sums[j-1], UNIT)
        tail = 64 / (F(d, 2)-j) / isqrt(STOP**(d-2*j))
        for i in range(1, j):
            tail *= (2 + F(i, STOP)) / i
        ret[j] = low, low + F((2*STOP+2)**(j+1), UNIT) + tail
    return ret


def mul(a, b):
    c = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i+j] += x*y
    return tuple(c)


def row(d):
    n = 2*d
    # Enlarge the d=10 window slightly. z is the same in both dimensions.
    P, L = F(27, 25*n), F(13, 10)
    z = n*P
    ints = walk(d)
    # Independently count even walk moments by interleaving coordinate pairs.
    counts = [1]+[0]*32
    for _ in range(d):
        counts = [sum(comb(k, i)**2 * counts[i] for i in range(k+1)) for k in range(33)]
    mom = [F(comb(i, i//2) * counts[i//2], n**i) if i%2 == 0 else F(0) for i in range(65)]
    # Interval for integral of s^i / (1-s)^j by s = 1 - (1-s).
    # Use exact signed coefficients of J_1,J_2,J_3, collect before enclosing.
    @lru_cache(None)
    def form(i, j):
        if j == 0:
            return (mom[i], 0, 0, 0)
        if i == 0:
            return tuple(int(r == j) for r in range(4))
        return tuple(x-y for x,y in zip(form(i-1, j), form(i-1, j-1)))

    w = [F(0)]*16
    B = [(1,), (0, n)]
    for i in range(1,16):
        if i >= 2:
            b = [0] + list(mul(B[-1], (n,)))
            for j, val in enumerate(B[-2]):
                b[j] -= (n if i == 2 else n-1)*val
            B.append(tuple(b))
        assert sum(B[i]) == n*(n-1)**(i-1)
        for j,c in enumerate(B[i]):
            w[j] += P**i*c
    q = tuple(P**16 * c for c in mul(B[8], B[8]))
    w = tuple(w)
    ss = (0, 0, 1)

    @lru_cache(None)
    def integral(i, j, l=0):
        # integral s^(2l) w^i q^j/g^j, upper endpoint
        poly = (1,)
        for f in [w]*i + [q]*j + [ss]*l:
            poly = mul(poly, f)
        coef = [sum(c*form(r, j)[h] for r,c in enumerate(poly)) for h in range(4)]
        v = coef[0] + sum(coef[h]*ints[h][int(coef[h] >= 0)] for h in range(1,4))
        assert v >= 0
        return v

    def abs_one(j, l=0):
        return sqrt_up(integral(0,j,l) * integral(2,j,l))

    def square(l):
        return integral(2,0,l) + 2*L*abs_one(1,l) + L**2*integral(0,2,l)

    Q, Qs = square(0), square(1)
    A = (integral(3,0) + 3*L*integral(2,1) + 3*L**2*abs_one(2)
         + L**3*integral(0,3))
    amax = sqrt_up(Q/n)
    off = 2*P/n + sqrt_up((Q-n*P*P)/n)
    two = sqrt_up(Q*Qs)
    r = Q+A
    zero = z*(off+two)
    other = zero + z*r
    alpha = zero+other
    Bmass = 2*Q+A
    E = max(Bmass, amax+Q+r)
    phi = 2*amax+Q
    end = (1+Q)*zero + phi*other
    Drow = z*(max(amax,off)+two+r)*Bmass
    M = alpha*(1+E) + Drow
    rho = M + end
    assert rho < F('0.90' if d == 9 else '0.615')
    assert end < F('0.193' if d == 9 else '0.139')
    # At p >= 1/(n-1), the ordinary free exits alone preclude one-step contraction.
    assert F(n, n-2) * (1-amax) > F('1.04')
    # Use coarse bounds, rounded outwards BEFORE the matrix estimate.
    Qb,Ab,ub,Hb,rhob = map(F, ('.096','.116','.073','.193','.900') if d == 9
                           else ('.081','.066','.064','.139','.615'))
    assert Q <= Qb and A <= Ab and amax <= ub and end <= Hb and rho <= rhob < 1
    src = ub*(1+3*Qb+Ab) + (1+Qb)*(ub+Qb) + F(1,n)
    dir_mass = ub*(1+Qb) + src*Hb/(1-rhob)
    matrix = (n-1)*P*dir_mass/(1-P)
    assert matrix < F('.806' if d == 9 else '.189')
    numerics = dict(Q=Q, Qs=Qs, A=A, amax=amax, d1off=off, d2=two, r=r,
                    g0=zero, gplus=other, alpha=alpha, B=Bmass, E=E, phi=phi,
                    H=end, Drow=Drow, M=M, rho=rho, dir_mass=dir_mass, matrix=matrix)
    return dict(P=str(P), green=[[str(x) for x in ints[j]] for j in (1,2,3)],
                upper={k:ceilstr(v) for k,v in numerics.items()})


if __name__ == '__main__':
    print(json.dumps({d: row(d) for d in (9,10)}, indent=2))
