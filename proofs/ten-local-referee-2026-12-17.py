"""Exact finite checks for the d=10 marked-step review. No file I/O."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def root(x):
    scale = 10**26
    n = isqrt((x.numerator * scale**2) // x.denominator)
    r = F(n + 1, scale)
    assert (r - F(1, scale))**2 <= x < r**2
    return r


def text(x, up=True, places=15):
    scale = 10**places
    n = -((-x * scale) // 1) if up else (x * scale) // 1
    return f'{n // scale}.{n % scale:0{places}d}'


def identity_lower():
    # Per dimension track support sizes of (contact, l-e, k), the two
    # exclusions contact=0,e and accumulated |contact+l|^2, with e=e_1.
    counts = {(0, 0, 0, True, True): (1, 0)}
    for h in (1,) + (0,) * 9:
        new = {}
        for (i, j, k, zero, head), (n, weight) in counts.items():
            for a, b in product((-1, 0, 1), repeat=2):
                c = a - h - b
                key = (i+abs(a), j+abs(b), k+abs(c), zero and a == 0, head and a == h)
                if abs(c) > 1 or max(key[:3]) > 3:
                    continue
                v, w = new.get(key, (0, 0))
                new[key] = (v+n, w+weight+n*(a+h+b)**2)
        counts = new
    coeff = Counter()
    for (i, j, k, zero, head), (_, weight) in counts.items():
        if not zero and not head:
            coeff[tuple(sorted((i, j, k)))] += weight
    # Independent by-hand generating polynomial after coalescing equal products.
    assert coeff == {(0,1,2):342, (1,1,1):109, (1,2,2):12078,
                     (0,2,3):4176, (1,1,3):4896, (2,2,3):205344,
                     (1,3,3):111408, (3,3,3):818496}
    p = F(1, 19)
    t = (F(1), 1-(1-p)*(1-p**3)**18, 1-(1-p**2)**2, 1-(1-p**3)**3)
    lower = 5*p*sum(n*t[i]*t[j]*t[k] for (i,j,k), n in coeff.items())
    print('identity coefficients', sorted(coeff.items()))
    print('identity lower, rounded down', text(lower, False))
    assert lower > F('.04302788054405') > F('.042207')


def local():
    # S §§2-4 caps. The script does not prove the probabilistic hypotheses.
    P = F(53978375397, 10**12)
    z = 20*P
    v, eps, m, ai = map(F, ('.046', '.00421', '.0113', '.0582'))
    qa, daa, a0, a4 = map(F, ('.081', '.021', '.0645', '.422'))
    cs, ca, c2 = map(F, ('.138', '.148', '1.145'))
    B = 2*m+a0
    A = 1+m+B
    be = max(B, root(m/20)+2*qa+a0)
    g0, gp = z*F('.024'), z*F('.072')
    alpha = g0+gp
    H = g0*(1+m)+gp*max(2*eps+daa, 2*v)
    rho = alpha*(1+be)+z*ca*B+H
    qp = 19*P*v/(1-20*P**2)
    w1 = ai+qp
    vg = z*w1
    qd = comb(20, 2)*P**2*v
    assert vg >= w1 >= qp >= v
    hn = (vg+(1+qa)/4+19*v)/20
    hb = max(qp, v+(w1-v)/10, hn-F(1,80))
    exc = max(w1-hb, 0)+20*max(hn-hb, 0)
    jmax = max(v*v, ai*(2*eps+daa))
    H2 = z*(A*hb+exc*jmax)+g0*qd+z*(cs*qd/2+ca*qp)
    carry = H*(root(z*vg*A)+root(z*(2*cs*qd+ca*qp)))**2/4
    od = z**2*(max(ai, v)*c2*root(qa*a4)+2*cs*ca*qd)/4
    oe = z**2*(v*ca**2+(vg-v)*cs**2*qa+(qp-v)*cs**2*20*daa
               +F(9,4)*cs*ca*qp+F(3,2)*cs**2*qd)
    inside = A*(od+oe)
    for label, value, cap in [('H',H,'.0333534541'), ('rho',rho,'.1768459982'),
                              ('H2',H2,'.0731174714')]:
        print(label, text(value))
        assert value < F(cap)
    for label, x in [('hb',hb), ('exc',exc), ('od',od), ('oe',oe),
                     ('inside',inside), ('carry',carry)]:
        print(label, text(x))
    for name, lam in [('original',z*(cs+ca)), ('a only',z*ca)]:
        bridge = z*(hb*((1+be)*alpha+B*lam)*A+exc*(1+be+B)*ai*H)
        K = (root(bridge)+root(inside))**2+carry
        print(name, 'bridge', text(bridge), 'K', text(K))
        assert K < F('.0422059297' if name == 'original' else '.040615694448')


if __name__ == '__main__':
    identity_lower()
    local()
