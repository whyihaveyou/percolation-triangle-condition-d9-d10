"""Check the d=10 handoff only. Read archived bounds, emit JSON to stdout."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
root = Path(__file__).resolve().parents[1]
files = {}


def digest(path):
    files[path] = sha256((root / path).read_bytes()).hexdigest()
    return files[path]


def load(path):
    digest(path)
    return json.loads((root / path).read_text())


def sqrt_up(t):
    scale = 10**16
    n = isqrt(t.numerator * scale**2 // t.denominator)
    s = Q(n + (Q(n, scale)**2 < t), scale)
    assert s**2 >= t
    return s


def display(t, lower=False):
    d = 10**12
    n = (t*d)//1 if lower else -((-t*d)//1)
    return f'{n//d}.{n%d:012d}'


def prod(a, b):
    return [sum(comb(i, j)*a[j]*b[i-j] for j in range(i+1)) for i in range(3)]


digest(str(Path(__file__).resolve().relative_to(root)))
# Compare the two walk reports at the common caps. No walk or integral replay.
cert = load('outputs/short-positive-2026-12-16.json')
audit = load('outputs/short-positive-audit-2026-12-16.json')
weight = load('outputs/weighted-prefix-output-2026-12-16.json')
second = load('outputs/weighted-prefix-audit-2026-12-16.json')
interface = load('triangle-paper/interfaces.json')
phase = load('triangle-paper/certificates.json')['10']['conditional_phase']
for path, h in interface['sha256'].items():
    if any(k in path for k in ('ten-', 'common-probability-review', 'short-positive',
                               'weighted-prefix-output', 'certificates.json')):
        assert digest(path) == h
assert audit['source'] == files['outputs/short-positive-2026-12-16.json']
assert cert['checker_sha256'] == digest('proofs/check-short-positive-2026-12-16.py')
assert audit['sha256'] == digest('proofs/audit-short-positive-2026-12-16.py')
assert weight['checker_sha256'] == digest('proofs/check-weighted-prefix-output-2026-12-16.py')
for report in (cert, weight):
    for path, h in report['source_sha256'].items():
        assert digest(path) == h
P, v, eps, m, Ai, Daa = map(Q, ('.053978375397', '.046', '.00421', '.0113', '.0582', '.021'))
z = 20*P
assert (cert['step'], Q(cert['P']), Q(cert['v']), Q(cert['L'])) == (16, P, v, Q('1.30'))
walk = cert['unweighted']
for origin, peak, moments in [(cert['origin'], cert['maximum'], walk['origpow'][2:]+[walk['remote'], walk['q4']]),
                              (audit['walk_origin'], audit['walk_other'], audit['walk_moments'])]:
    a, b, c3 = map(Q, origin)
    d1, d2, d3 = map(Q, peak)
    qa, a0, a4, remote, c2 = map(Q, moments)
    assert a-P < eps and a < Q('.058184') < Ai and b < Q('.020922') < Daa and c3 < Q('.046403')
    assert qa < Q('.081') and a0 < Q('.0645') and a4 < Q('.422') and c2 < Q('1.145')
    assert z*eps+remote/2 < m and d1 < Q('.007048') and d2 < Q('.016791') and d3 < Q('.030505')
    assert d1+d2 < Q('.024') and d2+d3 < Q('.048')
    assert max(2*Ai+Daa, Q(1,20)+2*d1+d2) < Q('.138')
    assert max(Ai+2*Daa+c3, d1+2*d2+d3) < Q('.148')
assert Q(cert['maximum'][2]) < Q('.030504') < Q(audit['walk_other'][2])
assert max(max(map(Q, cert['seed'].values())), Q(audit['seed'])) < Q('.035')
assert 3*Ai+3*Daa+Q('.046403') < Q('.285')
M, B = 1+m, 2*m+Q('.0645')
A = M+B
g0, gp = z*Q('.024'), z*Q('.072')
alpha = g0+gp
q = alpha*(1+max(B, sqrt_up(m/20)+2*Q('.081')+Q('.0645')))+z*Q('.148')*B
H0 = g0*M + gp*max(2*eps+Daa, 2*v)
phi = max(2*eps+Daa, z*(3*Q('.007048')+Q('.016791')))
assert phi < Q('.041')
Hsmall = g0*M + gp*Q('.041')
local = {k: Q(t) for k, t in cert['local_upper'].items()}
assert H0 <= local['H'] and local['rho'] < Q('.1768459982') and Q(audit['rho']) < Q('.1768459982')
assert max(local['K'], Q(audit['K'])) < Q('.0422059297') and local['H2'] < Q('.0731174714')
wrong = m+A*H0*Q('.177')/(1-Q('.177')**2)
assert wrong > Q('.017988')
lo, R, y = (1-eps)/19, 1/(1-eps), Q('1.29')
l0, l1 = 1/(1-P), 1/(1-P**2)
assert lo == Q('.05241') and y*P*R*l1 < Q('.07013084')
assert Q(cert['beta_lower'])-z*local['cost'] > Q('.95295544')
assert z*(local['psi0']*l0+(1+local['psi0'])*local['c0']) < Q('.07061358')


def handoff(H, rho, H2, K, terminal):
    H, rho, H2, K = map(Q, (H, rho, H2, K))
    assert terminal <= H and q+H <= rho < 1 and rho >= Q('.1768459982')
    assert H2 >= Q('.0731174714') and K >= Q('.0422059297')
    # For each parity, sum the same quadratic majorant before any subtraction.
    def square(a, b, r):
        return a*a/(1-r) + 2*a*b*r/(1-r)**2 + b*b*r*(1+r)/(1-r)**3
    delta, plus = 190*P**2*v, 19*P*v/(1-20*P**2)
    def ordinary(r):
        return (3*delta*H/2+plus*alpha*A)/(1-r) + square(sqrt_up(A*H2), sqrt_up(A*K/rho), r)
    E, O = m+A*H*rho/(1-rho**2), A*H/(1-rho**2)
    SO = (ordinary(rho)+ordinary(-rho))/2
    SE = delta+(ordinary(rho)-ordinary(-rho))/2
    c = M*(eps+Daa)
    a2 = ((eps+Daa)*delta+M*(eps+Ai+plus-Q(1,19)))/4
    masses = [eps*M, eps*A*H/(1-rho), c*H/(1-rho), H/(20*(1-rho))]
    seconds = [eps*delta, eps*ordinary(rho),
               square(sqrt_up(a2*H)+sqrt_up(c*H2), sqrt_up(c*K/rho), rho),
               square(sqrt_up(H)+sqrt_up(H2), sqrt_up(K/rho), rho)/20]
    r0, r1, r2 = sum(masses), sum(sqrt_up(u*w) for u, w in zip(masses, seconds)), sum(seconds)
    pi = [19*P*t for t in (r0, r1, r2)]
    psi = [19*R*t/20 for t in (E+O, sqrt_up((E+O)*(SE+SO)), SE+SO)]
    row = [1+psi[0], *psi[1:]]
    free = [l0, l1, l1]
    k = prod([l0, P*l1, P*l1], pi)
    assert psi[0] < 1 and pi[0] < 1+lo and k[0] == 19*P*r0/(1-P) < Q('.00814')
    G = []
    for i in range(3):
        G.append((free[i]+sum(comb(i, j)*k[j]*G[i-j] for j in range(1, i+1)))/(1-k[0]))
    corr = [a-b for a, b in zip(G, free)]
    Z = [z*t for t in prod(row, G)]
    Nb = 1+E+Z[0]*r0
    upper = Nb+O
    N2 = SE+SO+prod(Z, [r0, r0+r1, r0+2*r1+r2])[2]
    beta = (1+lo-pi[0])/(1-lo**2)
    lower = beta-z*prod(row, corr)[2]
    error = z*(psi[0]*l0+row[0]*corr[0])
    assert Q('.95295544') < lower <= beta < 2 and 2-upper > Q('.9351')
    vals = dict(r0=r0, r1=r1, r2=r2, normalized_row=k[0], E=E, S=SO, Nb=Nb, R=error,
                Nplus=upper, N2=N2, F2=Z[2])
    caps = ('.007505', '.011173', '.034183', '.00814', '.017988', '.14665105', '1.02708110',
            '.07061358', '1.06489928', '.445304', '1.836673')
    assert len(vals) == len(caps) and all(u < Q(t) for u, t in zip(vals.values(), caps))
    return dict(inputs=list(map(str, (H, rho, H2, K))), upper={n: display(t) for n, t in vals.items()},
                B_lower=display(lower, True), N_lower=display(2-upper, True))


original = handoff('.0333534541', '.1768459982', '.0731174714', '.0422059297', H0)
rounded = handoff('.030', '.177', '.073118', '.042207', Hsmall)
unit = Q(interface['rounded_up_units'])
published = {name: unit*int(t) for name, t in interface['contraction']['10'].items()}
assert published['rho'] == Q(original['inputs'][1]) < Q('.177')
assert Q(original['upper']['r0']) <= published['r0'] < Q('.007505')
assert Q(original['upper']['normalized_row']) <= published['normalized_row'] < Q('.00814')
# Use the publication's displayed row and the two affine lines, including endpoints.
h, a, b, nb, e, so, err, nup = map(Q, ('.5', '.07013084', '.95295544', '1.02708110',
                                     '.017988', '.14665105', '.07061358', '1.06489928'))
c = Q(20, 9)
assert a*c <= 1-h-P and 19*a >= h
odd = 19*a*(1-lo)+a*a*c
low = y*b-nb-a*c*e/(1-h-P)-odd*so
high = [y*(1-t*(1-g-lo)-err)-g*nup for t in (z*l1, 20*lo) for g in (h, 2)]
assert low == Q(phase['low']) > Q('.009174') and high == list(map(Q, phase['high']))
assert min(high) > Q('.041304')
assert weight['standalone_sufficient_conditions'] == dict(d=10, p_max=str(P), L='13/10',
      lower_N='91/100', N_second='13/20', F_second='21/10')
assert weight['length'] == 38 and Q(cert['weighted_output']) == Q(weight['upper']) < Q('.044971')
assert (len(weight['near']), len(weight['far'])) == (28, 39)
assert max(Q(item['total']) for item in weight['near']+weight['far']) == Q(weight['upper'])
assert second['certificate'] == files['outputs/weighted-prefix-output-2026-12-16.json']
assert Q(second['far_upper']) < Q('.044971') < Q(second['near_upper']) < Q('.045293') < v
print(json.dumps(dict(critical_claim=False, scope='d=10 rational handoff only',
    naive_E_lower=display(wrong, True), improved_terminal_upper=display(Hsmall),
    archive_caps=original, literal_0177=rounded, weighted_upper=weight['upper'],
    phase_lower=[display(t, True) for t in (low, min(high))],
    sha256=files), indent=2))
