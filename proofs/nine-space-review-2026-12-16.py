"""Conditional W(t,t) bounds on Z^9. Python 3.9+, standard library, no floats.

--standalone computes the new certificate on stdout with no archive inputs.
The default also compares the frozen calculations in a temporary directory,
then writes just outputs/nine-space-review-2026-12-16.json.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError('Run without -O. The checks are part of the certificate.')

HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]
STEM = 'nine-space-review-2026-12-16'
D, N, P, L, HLEN = 9, 18, F(3, 50), F(13, 10), 38
U, V, M0 = F(7, 10), F(12, 5), F(9, 10)
STEPS, PAIRS, AXIS_PAIRS, SCALE = 200, 384**2, 8192, 2**192
GRID, EPS = 32, F(1, 10**14)


def ceil_at(x, scale):
    return F(-((-x.numerator * scale) // x.denominator), scale)


def dec(x, places=18, lower=False):
    """Decimal strings, rounded outwards. No decimal arithmetic in tests."""
    x = F(x)
    scale = 10**places
    a = x.numerator * scale
    k = a // x.denominator if lower else -((-a) // x.denominator)
    whole, rest = divmod(abs(k), scale)
    return ('-' if k < 0 else '') + f'{whole}.{rest:0{places}d}'


def root_up(x):
    assert x >= 0
    unit = 10**25
    v = isqrt(x.numerator * unit**2 // x.denominator)
    y = F(v, unit)
    if y*y < x:
        y += F(1, unit)
    assert y*y >= x and (not y or (y-F(1, unit))**2 < x)
    return y


def shape(coords):
    return tuple(sorted((abs(t) for t in coords if t), reverse=True))


def levels():
    rows = [{()}]
    for _ in range(10):
        rows.append({shape(y[:i]+(y[i]+1,)+y[i+1:]) for x in rows[-1]
                     for y in [x + (0,)*(D-len(x))] for i in range(D)})
    assert list(map(len, rows)) == [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41]
    return [sorted(row) for row in rows]


@lru_cache(None)
def multi(coords):
    """Number of separately ordered negative and positive word pairs."""
    if len(coords) == 1:
        return (1,) * (STEPS//2 + 1)
    a, rest = coords[-1], coords[:-1]
    prev, total = multi(rest), sum(coords)
    return tuple(sum(comb(k, i)*comb(k+total, i+a)*prev[k-i]
                     for i in range(k+1)) for k in range(STEPS//2+1))


@lru_cache(None)
def law(x):
    assert len(x) <= D and x == shape(x)
    a = sum(x)
    row = multi((0,)*(D-len(x)) + x[::-1])
    return tuple(F(comb(r, (r-a)//2)*row[(r-a)//2], N**r)
                 if r >= a and (r-a) % 2 == 0 else F(0) for r in range(STEPS+1))


def wt(r, j):
    return comb(r+j-1, j-1)


def green():
    """Nearest rounding on the corners, then solve *across* axial positions."""
    # For k >= 256, p_{2k}(0) <= k^(-9/2). See the accompanying proof.
    assert F(905, 1000)**2 > F(9, 11)
    assert F(905, 1000) + 16*factorial(6)/F(11*256, 108)**6 < F(91, 100)
    assert 2*F(91, 100)**9 < 1 and isqrt(PAIRS)**2 == PAIRS > 256
    state = [SCALE] + D*[0]
    saved = [SCALE]
    sums = [0, SCALE, SCALE, SCALE]
    errors = [0]*4
    corners = [law((1,)*i) for i in range(D+1)]
    for r in range(1, 2*PAIRS+1):
        old = state + [0]
        state = [0]*(D+1)
        for i in range(r % 2, D+1, 2):
            num = r*(i*old[i-1] + (D-i)*old[i+1])
            den = D*(r+i)
            state[i] = (2*num + den)//(2*den)
        if r <= STEPS:
            for i, value in enumerate(state):
                assert abs(value - SCALE*corners[i][r]) <= r
        if r <= 2*AXIS_PAIRS+16:
            saved.append(state[0])
        if not r % 2:
            for j in range(1, 4):
                c = wt(r, j)
                sums[j] += c*state[0]
                errors[j] += c*r
    intervals = {}
    for j in range(1, 4):
        tail = F(2, (D-2*j)*isqrt(PAIRS)**(D-2*j))
        tail *= prod((2+F(i, PAIRS))/i for i in range(1, j))
        intervals[j] = (F(sums[j]-errors[j], SCALE), F(sums[j]+errors[j], SCALE)+tail)
    # Intervals at scale SCALE. p_r(e) = p_{r+1}(0). Use a signed two-step
    # difference in space, rounding both endpoints including every subtraction.
    origin = [(a-r, a+r) for r, a in enumerate(saved)]
    prev2, prev = origin, origin[1:]
    for m in range(2, 17):
        c = N*(m-1)
        row = [(lo + (-c*b)//(r+1), hi - c*a//(r+1))
               for r, ((lo, hi), (a, b)) in enumerate(zip(prev2, prev[1:]))]
        direct = law((m,))
        for r, exact in enumerate(direct):
            assert row[r][0] <= SCALE*exact <= row[r][1]
        prev2, prev = prev, row
    assert len(prev) == 2*AXIS_PAIRS+1
    captured = sum(wt(r, 3)*prev[r][1] for r in range(0, len(prev), 2))
    ret_lo = sum(wt(r, 3)*origin[r][0] for r in range(0, len(prev), 2))
    remainder = intervals[3][1] - F(ret_lo, SCALE)
    axis = F(captured, SCALE) + remainder
    assert 0 < remainder < axis < F('.000060848')
    data = dict(pairs=PAIRS, scale=str(SCALE), rounding='nearest, absolute error <= r/scale',
                returns={j: [dec(a, 27, True), dec(b, 27)] for j, (a, b) in intervals.items()},
                axis_steps=2*AXIS_PAIRS, axis_prefix=dec(F(captured, SCALE)),
                axis_remainder=dec(remainder), axis=dec(axis), exact_through=STEPS)
    return intervals, axis, data


# Rational polynomial coefficients in increasing powers of s.
def add(*terms):
    return tuple(map(sum, zip(*(a+(F(0),)*(max(map(len, terms))-len(a)) for a in terms))))


def mul(*terms):
    out = (F(1),)
    for a in terms:
        if not isinstance(a, tuple):
            a = (a,)
        v = [F(0)]*(len(out)+len(a)-1)
        for i, b in enumerate(out):
            if b:
                for j, c in enumerate(a):
                    if c:
                        v[i+j] += b*c
        out = tuple(v)
    return out


def diff(p):
    return tuple(i*p[i] for i in range(1, len(p)))


def evaluate(p, x):
    v = F(0)
    for a in p[::-1]:
        v = v*x+a
    return v


ONE, S, G, PLUS, Y = (1,), (0, 1), (1, -1), (1, 1), (F(1, D), 0, F(-1, D))


def prefix():
    polys = [ONE, mul(N*P, S)]
    for i in range(2, HLEN+1):
        polys.append(add(mul(N*P, S, polys[-1]), mul(-(N if i == 2 else N-1)*P*P, polys[-2])))
    for i in range(1, HLEN+1):
        assert sum(polys[i]) == N*(N-1)**(i-1)*P**i
    return add(*polys[:-1]), polys[-1]


@lru_cache(None)
def basis(r, j):
    """Coordinates of integral(s^r/g^j) against (1,J1,J2,J3)."""
    if j == 0:
        return (law(())[r], 0, 0, 0)
    if not r:
        return tuple(int(h == j) for h in range(4))
    return tuple(a-b for a, b in zip(basis(r-1, j), basis(r-1, j-1)))


def integral(p, j, intervals):
    assert 0 <= j <= 3 and len(p) <= STEPS+1
    coeff = [sum(a*basis(r, j)[i] for r, a in enumerate(p)) for i in range(4)]
    return coeff[0]+sum(c*intervals[i][int(c > 0)] for i, c in enumerate(coeff[1:], 1))


@lru_cache(None)
def positive(p):
    """Coefficients after t = (i+(i+1)z)/(GRID*(1+z)), integer Horner."""
    if not p:
        return 0
    m = len(p)-1
    den = lcm(*(a.denominator for a in p))
    coeff = [int(a*den)*GRID**(m-j) for j, a in enumerate(p)]
    binom = [[comb(k, j) for j in range(k+1)] for k in range(m+1)]
    for i in range(GRID):
        row = [coeff[-1]]
        for k, a in enumerate(coeff[-2::-1], 1):
            row = [i*u+(i+1)*v+a*b for u, v, b in zip(row+[0], [0]+row, binom[k])]
        assert min(row) >= 0, (m, i, row.index(min(row)), 'negative coefficient')
    return (m+1)*GRID


def major(p):
    even, odd = p[::2], p[1::2]
    count = positive(add(even, (EPS,)))
    if odd:
        count += positive(add(odd, (EPS,)))
    # E(s^2) + (1+s^2)/2 O(s^2) + 4 EPS.
    out = [F(4)*EPS] + [F(0)]*len(p)
    for i, a in enumerate(p):
        if i % 2:
            out[i-1] += F(a, 2)
            out[i+1] += F(a, 2)
        else:
            out[i] += a
    return tuple(out), count


def bounds(h, q, intervals, axis):
    """Build each absolute-value polynomial before collecting ten far terms."""
    hp, hpp, qp, qpp = diff(h), diff(diff(h)), diff(q), diff(diff(q))
    b = mul(L/M0, add(mul(U, G), (L*V,)))
    a = mul(b, add(ONE, mul(2*V*L/(D*M0), PLUS)))
    counts, far = {}, []

    def absolute(name, p, c, j, collect=False):
        poly, counts[name] = major(p)
        numerator = mul(poly, c)
        if collect:
            far.append(mul(numerator, *((G,)*(3-j))))
        return integral(numerator, j, intervals)

    mass = absolute('HQ', mul(h, q), L, 1)
    first = absolute('Hprime_Q', mul(hp, q), mul(L, PLUS), 0)
    weighted = absolute('HV1', mul(S, hp, q), L, 1, True)
    weighted += absolute('HV2', mul(hpp, q), mul(L, Y), 1, True)
    for name, p, c, j in [('VH', h, F(1), 1), ('VV', q, L, 2)]:
        absolute(name+'1', mul(S, qp, p), c*L, j, True)
        absolute(name+'2', mul(qpp, p), mul(c*L, Y), j, True)
        absolute(name+'3', mul(qp, p), mul(2*c, Y, b), j+1, True)
        absolute(name+'4', mul(q, p), mul(c, a), j+1, True)
    norm = integral(mul(L*L, q, q), 2, intervals)
    ag = integral(mul(L*L, qp, qp, Y), 2, intervals)
    numerator = add((L**3*V,), mul(L*L*U, G), mul(2*L*U, Y, b))
    bg = integral(mul(1/M0, q, q, numerator), 3, intervals)
    cross = absolute('Qlap1', mul(S, q, qp), L*L, 2)
    cross += absolute('Qlap2', mul(q, qpp), mul(L*L, Y), 2)
    energy = (ag+bg+2*cross)/3
    assert 0 < ag < F('.000922') and 0 < bg < F('.014753')
    assert 0 < cross < F('.004047') and 0 < energy < F('.007923')
    assert min(mass, first, weighted, norm) > 0 and first < F('.000233118')
    assert len(far) == 10
    p0 = add(*far)
    cap = [F(0)]*81
    for i, t in [(0, F(1, 10**9)), (36, 22), (38, 26), (78, 25), (80, 5)]:
        cap[i] = t
    cap = tuple(cap)
    gap = add(cap, mul(-1, p0))
    even = mul(gap, PLUS, PLUS, PLUS)[::2]
    counts['paired'] = positive(even)
    raw, capmass = integral(p0, 3, intervals), integral(cap, 3, intervals)
    assert 0 < raw and 0 < capmass < F('.102171') and min(cap) >= 0
    outer_tail = root_up(raw*(capmass+7*sum(cap)*axis)/8)
    assert outer_tail < F('.040834')
    # Search for an exact obstruction to dropping the parity pairing.
    witness = next((F(i, 100) for i in range(-90, 91) if evaluate(gap, F(i, 100)) < 0), None)
    parts = dict(A_H=mass, B_H=weighted, D_H=first, M=norm, A=ag, B_Q=bg, Qlap=cross,
                 E_V=energy, raw=raw, cap_mass=capmass, cap_at_one=sum(cap), outer_tail=outer_tail)
    data = dict(upper={k: dec(v) for k, v in parts.items()}, grid=GRID, slack=str(EPS),
                coefficients_per_term=counts, coefficients_with_multiplicity=sum(counts.values()))
    assert witness is not None
    data['unpaired_counterexample'] = dict(s=str(witness), cap_minus_P0=dec(evaluate(gap, witness)))
    return parts, data


def images():
    # Signed input indices in each output row. Verify the full quadratic forms.
    units = [(1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1)]
    maps = []
    for sign in (1, -1):
        for unit in units:
            block = unit + tuple(k+(4 if k > 0 else -4) for k in unit)
            assert sorted(map(abs, block)) == list(range(1, 9))
            maps.append([[sign*((k == j)-(k == -j)) for j in range(1, 9)] for k in block])
    pairs = {2: 0, 4: 0}
    for i, a in enumerate(maps):
        for j, b in enumerate(maps):
            cols = list(zip(*[[u-v for u, v in zip(x, y)] for x, y in zip(a, b)]))
            scale = 0 if i == j else (4 if i % 4 == j % 4 else 2)
            for r, x in enumerate(cols):
                for s, y in enumerate(cols):
                    assert sum(u*v for u, v in zip(x, y)) == scale*(r == s)
            if i != j:
                pairs[scale] += 1
    assert pairs == {2: 48, 4: 8} and 2*8*12**2 == 9*16**2
    return dict(blocks=units, ordered_pairs_by_squared_factor=pairs, diagonal=8)


def heads(h, points):
    # Sum over two words of lengths a,b by exchangeability of their a+b steps.
    base, slope = [F(0)]*75, [F(0)]*75
    for a, ha in enumerate(h):
        for b, hb in enumerate(h):
            r, coef = a+b, ha*hb
            if r <= 1:
                base[r] += a*coef
            else:
                base[r] += coef*F(a*b, r-1)
                slope[r] += coef*F(a*(a-1), r*(r-1))
    assert len(base) == 2*len(h)-1
    hp = diff(h)
    p1, p2 = mul(S, h, hp), mul(F(1, N), h, diff(hp))

    @lru_cache(None)
    def coeff(p, x):
        assert len(p) <= len(law(x))
        return sum(a*u for a, u in zip(p, law(x)))

    result = {}
    for x in points:
        w = sum(a*a for a in x)
        head = coeff(tuple(base), x) + w*coeff(tuple(slope), x)
        y = x + (0,)*(D-len(x))
        moved = [shape(y[:i]+(y[i]+k,)+y[i+1:]) for k in (2, -2) for i in range(D)]
        shifted = coeff(p1, x)-coeff(p2, x)+sum(coeff(p2, t) for t in moved)/N
        assert shifted == head > 0, x
        result[x] = head
    x = (2,)
    axis = dict(P1=coeff(p1, x), P2=coeff(p2, x), P2_zero=coeff(p2, ()),
                P2_four=coeff(p2, (4,)), P2_two_two=coeff(p2, (2, 2)))
    shift = (axis['P2_zero']+axis['P2_four']+16*axis['P2_two_two'])/N
    assert axis['P1']-axis['P2']+shift == result[x]
    assert axis['P2_zero']/N > F('.00001')
    return result, dict(**{k: dec(v) for k, v in axis.items()}, positive_shift=dec(shift),
                        head_exact=str(result[x]), omitted_zero_error_lower=dec(axis['P2_zero']/N, lower=True))


def far_heads(points, intervals, steps=STEPS):
    assert steps % 2 == 0 and steps <= STEPS
    origin = law(())
    tails = {}
    for j in (2, 3):
        even = intervals[j][1]-sum(wt(r, j)*origin[r] for r in range(0, steps+1, 2))
        odd = (even+F(steps+j, steps+1)*(even+wt(steps, j)*origin[steps]))/2
        assert odd >= even > 0
        tails[j] = (even, odd)
    coeff = (17*P)**74 * F(16, 17)**2/3
    result = {}
    for x in points:
        parity = sum(x) % 2
        g = {j: tails[j][parity]+sum(wt(r, j)*law(x)[r] for r in range(parity, steps+1, 2))
             for j in (2, 3)}
        result[x] = coeff*(g[3]+(sum(i*i for i in x)-1)*g[2])
    return result


KEYS = ('origin', 'unit', 'axis_two', 'diagonal_two', 'l1_at_least_three')
ANCHORS = ((), (1,), (2,), (1, 1))
INPUTS = tuple(map(F, ('.139', '.138', '.06251', '.0732', '.071')))
TARGETS = tuple(map(F, ('.138591', '.137910', '.062506', '.073102', '.070605')))
IMPROVED = tuple(map(F, ('.138590', '.136694', '.060180', '.071414', '.062676')))


def summary(near, middle, outer, targets):
    tail = max(v for x, v in near.items() if sum(x) >= 3)
    values = [near[x] for x in ANCHORS]+[max(tail, middle, outer)]
    assert all(a < b <= c for a, b, c in zip(values, targets, INPUTS))
    assert max((x for x in near if sum(x) >= 2), key=near.get) == (1, 1)
    return dict(upper=dict(zip(KEYS, map(dec, values))), near_rest=dec(tail),
                axis_to_input_lower=dec(INPUTS[2]-values[2], lower=True),
                axis_to_062506_lower=dec(TARGETS[2]-values[2], lower=True),
                middle=dec(middle), outer=dec(outer), sup_norm_gt_one=dec(max(values[2:])))


def compute():
    rows = levels()
    h, q = prefix()
    intervals, axis, walk_data = green()
    parts, fourier = bounds(h, q, intervals, axis)
    head, shift = heads(h, sum(rows[:9], []))
    far = far_heads(sum(rows[9:], []), intervals)
    assert len(head) == 67 and len(far) == 71
    assert max(far, key=far.get) == (1,)*9 and max(far.values()) < F('.016024')
    outer = max(far.values()) + parts['outer_tail']
    assert outer < F('.056857')
    result = dict(critical_claim=False, conditional_on_scalar_moments=True,
                  inputs=dict(d=D, h=HLEN, P=str(P), L=str(L), u=str(U), v=str(V), m0=str(M0)),
                  walks=walk_data, fourier=fourier, geometry=images(), axis_shift=shift,
                  orbits_per_level=list(map(len, rows)), far_head=dec(max(far.values())),
                  near={}, far_by_shape={str(x): dec(v) for x, v in far.items()})
    a, b, c = parts['A_H'], parts['B_H'], parts['D_H']
    for name, targets in [('original_inequality', TARGETS), ('reflected', IMPROVED)]:
        def extra(w):
            cross = 2*root_up(w*a*b) if name == 'original_inequality' else 2*w*c/D
            return 2*b + w*a + cross + parts['E_V'] + w*parts['M']/2
        near = {x: y+extra(sum(t*t for t in x)) for x, y in head.items()}
        middle = max(far.values())+extra(143)
        result[name] = summary(near, middle, outer, targets)
        result[name]['axis_linear_term'] = dec(2*root_up(4*a*b) if name == 'original_inequality' else 8*c/D)
        for x in near:
            result['near'].setdefault(str(x), {'head': dec(head[x])})[name] = dec(near[x])
    return result, intervals, head, far


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(intervals, head, far):
    """Replay only the two reviewed revisions. No archive values feed compute()."""
    sources = [('check-nine-weighted', 'nine-weighted',
                '28069034f50fc6086149d8e0ff1a41a41ec7561b69af45fb2ecf14171c495817'),
               ('audit-nine-space', 'nine-space-audit',
                'b909c6e6ebafe103613173bbdb514c2674759673d45d909399cd756ce60b735b')]
    checked = []
    hashes = {}
    with TemporaryDirectory(prefix=STEM+'-') as tmp:
        for src, name, sha in sources:
            script = ROOT/'proofs'/(src+'-2026-12-16.py')
            archived = ROOT/'outputs'/(name+'-2026-12-16.json')
            assert digest(script) == sha
            target = Path(tmp)/(STEM+'-'+name+'.json')
            subprocess.run([sys.executable, '-B', str(script), '--output', str(target)],
                           cwd=tmp, check=True, stdout=subprocess.PIPE)
            assert target.read_bytes() == archived.read_bytes()
            old = json.loads(target.read_text())
            assert old['source'] == sha and old['critical_claim'] is False
            checked.append(old)
            hashes[script.name], hashes[archived.name] = sha, digest(archived)
    main, audit = checked
    official = {tuple(r['shape']): r for r in main['near']}
    assert official.keys() == head.keys() and len(main['near']) == audit['near'] == 67
    primary = {}
    for x, row in official.items():
        assert F(row['head']) == ceil_at(head[x], 10**21)
        primary[x] = sum(F(row[k]) for k in ('head', 'mixed', 'tail'))
        assert primary[x] == F(row['total'])
    assert F(main['inner']) == max(v for x, v in primary.items() if sum(x) >= 2)
    assert F(main['upper']) == max(F(main[k]) for k in ('inner', 'middle', 'outer')) < F('.073102')
    assert F(main['orbit']['shift']) == 0 and F(main['orbit']['axis_return_upper']) < F('.000060848')
    assert F(audit['axis']) < F('.000098524') and audit['far'] == len(main['far_head']) == 71
    original_j = {j: tuple(map(F, main['returns'][j])) for j in intervals}
    for j, (lo, hi) in intervals.items():
        for a, b in [original_j[j], tuple(map(F, audit['returns'][str(j)]))]:
            assert a <= lo <= hi <= b
    # Reconstruct all original short far bounds at the original cutoff as well.
    reconstructed = far_heads(far.keys(), original_j, 128)
    for x, y in reconstructed.items():
        assert ceil_at(y, 10**21) == F(main['far_head'][str(x)]) and far[x] <= y
    record = summary(primary, F(main['middle']), F(main['outer']), TARGETS)
    secondary = list(map(F, audit['space']))
    assert len(secondary) == 5 and all(a < b for a, b in zip(secondary, TARGETS))
    assert max(F(audit['middle']), F(audit['outer'])) <= secondary[4]
    record['axis_components'] = {k: dec(F(official[(2,)][k]), 21) for k in ('head', 'mixed', 'tail', 'total')}
    review = dict(upper=dict(zip(KEYS, map(dec, secondary))),
                  axis_to_input_lower=dec(INPUTS[2]-secondary[2], lower=True),
                  axis_to_062506_lower=dec(TARGETS[2]-secondary[2], lower=True),
                  middle=dec(F(audit['middle'])), outer=dec(F(audit['outer'])))
    return dict(sha256=hashes, byte_identical=True, matched_primary_heads=67,
                matched_primary_far=71, returns_contained=[1, 2, 3], primary=record, audit=review)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--standalone', action='store_true')
    args = parser.parse_args()
    result, intervals, head, far = compute()
    result['source'] = digest(HERE)
    if args.standalone:
        print(json.dumps(result, indent=2, sort_keys=True))
        return
    result['archive_comparison'] = compare(intervals, head, far)
    out = ROOT/'outputs'/(STEM+'.json')
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print('All exact checks passed. Both archived files reproduced byte for byte.')
    print(result['original_inequality'])
    print(result['reflected'])


if __name__ == '__main__':
    main()
