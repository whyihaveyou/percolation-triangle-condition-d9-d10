"""Exact scalar checks in Section 7 given the prefix and seed certificates."""
from fractions import Fraction as Q
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError('Use Python with assertions enabled')
folder = Path(__file__).resolve().parent
prefix = json.loads((folder / 'prefix.json').read_bytes())
seeds = json.loads((folder / 'certificates.json').read_bytes())

def check(d, P, b, u, cap, shift, m, triangle, expected_Q):
    n = 2*d
    s = Q(1, n-1)
    P, b, u, cap, shift, m, triangle = map(Q, (P, b, u, cap, shift, m, triangle))
    row = prefix[str(d)]
    seed = seeds[str(d)]['seed']
    assert 0 < Q(seed['inv_chi_bound']) < 1/b and Q(seed['seed']) == b
    assert Q(row['raw'][1]) <= m and Q(row['shifted_upper']) <= shift < u < 1
    assert 3*Q(row['neighbor']) + 3*Q(row['raw'][1]) + Q(row['raw'][2]) == Q(row['shifted_upper'])
    endpoint = s + (1-s)/(n*b*(1-u))
    assert endpoint == Q(expected_Q) and s < endpoint < cap < P < 1
    lo, hi = n*s, n*cap
    assert hi*shift/3 < 1
    bracket = shift + (1-lo*s)*m - lo*s**2
    exact = 1 + hi*bracket
    assert bracket > 0 and exact < triangle < u/s
    def coeff(x):
        return n*x/(1+(n-1)*x*x)
    assert coeff(s) == 1 and (n-1)*cap**2 < 1
    star_hi = coeff(cap)
    assert star_hi*shift/3 < 1
    star_bracket = shift + (1-s)*m - s*s
    star_exact = 1 + star_hi*star_bracket
    star_cap = Q({9:'1.39525',10:'1.30364'}[d])
    star_expected = {9:Q(4457188585810192,3194563287376495),
                     10:Q(19841577949417,15220157921275)}[d]
    assert star_bracket > 0 and star_exact == star_expected and star_exact < star_cap < exact
    return dict(Q=str(endpoint), cap=str(cap), shifted=str(shift), B=str(m),
                basic_cap=str(u/s), refined_exact=str(exact), refined_cap=str(triangle),
                positive_slack=str(triangle-exact), star_coeff=str(star_hi),
                star_exact=str(star_exact), star_cap=str(star_cap),
                star_slack=str(star_cap-star_exact))

if __name__ == '__main__':
    print(json.dumps({
        'scope':'Section 7 rational implications given the model and prefix inequalities',
        9: check(9,'.06','70.90959','.36520','.0599852','.365189','.02838761',
                 '1.4191','103280167397/1721762845749'),
        10: check(10,'.053978375397','95.63','.285','.053325','.283037','.02092135',
                  '1.31983','1385509/25982671')},indent=2))
