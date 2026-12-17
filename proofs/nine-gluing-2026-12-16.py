"""Nine-dimensional interface check.  Run with python3 -B.  Reads only archives.

Use the unweighted profile throughout, including the fourth convolution.
Check a rational supersolution by six positive inequalities in ordinary moments.
Neither an inverse nor a difference of signed estimates is needed.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('assertions must be enabled')
source = Path(__file__).resolve()
root = source.parents[1]
sha = lambda path: sha256(path.read_bytes()).hexdigest()
manifest = json.loads((root/'triangle-paper/interfaces.json').read_bytes())
files = {}


def archive(name):
    path = root/'outputs'/(name+'-2026-12-16.json')
    key = str(path.relative_to(root))
    files[key] = sha(path)
    assert files[key] == manifest['sha256'][key]
    return json.loads(path.read_bytes())


def rt(x, power=2):
    # Least upper root on a 10^(-18) mesh.  All comparisons below are exact.
    assert x >= 0 and power in (2, 3)
    scale = 10**18
    target = -((-x * scale**power)//1)
    if power == 2:
        k = isqrt(target - 1) + 1 if target else 0
    else:
        lo, k = -1, 1
        while k**3 < target:
            k *= 2
        while k - lo > 1:
            mid = (k+lo)//2
            if mid**3 < target:
                lo = mid
            else:
                k = mid
    assert k**power >= target and (k == 0 or (k-1)**power < target)
    return Q(k, scale)


def units(x, up=True):
    return -((-x*10**15)//1) if up else (x*10**15)//1


def numbers(seq):
    return tuple(map(Q, seq))


walks = archive('nine-space-audit')
assert walks['source'] == sha(root/'proofs/audit-nine-space-2026-12-16.py')
pr = walks['profile']
n, P, p0 = 18, Q(3,50), Q(1,17)
z = n*P
Vg, W1, v2, v, r = constraints = numbers('.139 .138 .06251 .0732 .071'.split())
start01 = (1-p0)**2*(Q(walks['returns']['3'][1])-Q(walks['returns']['2'][0]))/3
startfar = Q(pr['seed'])
assert start01 < min(Vg, W1) and startfar < min(v2, v, r)
# No spatial output, infrared estimate at p0, or bound on p_c enters this part.
d1,d2,d3 = numbers(pr['origin'])
e1,e2,e3 = numbers(pr['nearest'])
r1,r2,r3 = numbers(pr['rest'])
f1,Qa,A0,A4,remote = numbers(pr[k] for k in ('far1','qa','A0','A4','remote'))
b1,b2,b3 = max(e1,r1),max(e2,r2),max(e3,r3)
eps = d1-P
Ai, m = P+(1-P)*eps, z*eps+remote/2
shift = 3*Ai+3*d2+d3
assert 0 < eps < 1 and shift < Q('.365189')
Cs = max(2*Ai+d2, Q(1,n)+2*b1+b2)
Ca = max(Ai+2*d2+d3, b1+2*b2+b3)
Co = max(e1+2*e2+e3, r1+2*r2+r3)
ra, rb = z*r1, z*(r1+r2)
assert ra <= Ai and rb <= d2 and Co <= Ca and 3*Ai <= 1 and v*v < 2*Ai*Ai
assert max(Ai*(eps+d2),ra*(ra+rb)) <= m
M0, B = 1+m, 2*m+A0
A = M0+B
lower = 1-(1-p0)*(1-p0**3)**16
l2 = 2*p0**2-p0**4
dl = 2*lower*(16*l2+p0**2)
Phi = max(2*eps+d2,2*ra+rb)
jmax = max(Ai*(2*eps+d2),ra*(2*ra+rb))
jc = max(m,eps+d2,ra+rb)
g0 = z*max(d2,e1+e2-lower**2,r1+r2)
gp = g0+z*max(d3-n*lower**3,e2+e3-lower*dl-lower**2,r2+r3)
alpha = g0+gp
be = max(B,eps+2*d2+d3,ra+2*rb+z*(r2+r3))
q = alpha*(1+be)+z*(Co*B+(Ca-Co)*m)
H = M0*g0+Phi*gp
rho = q+H
c0 = M0*(eps+d2)
r0 = eps*(M0+A*H/(1-rho))+(c0+Q(1,n))*H/(1-rho)
kappa = 17*P*r0/(1-P)
for x,key in zip((rho,r0,kappa),('rho','r0','normalized_row')):
    assert 0 < x < 1 and -((-x*10**10)//1) == int(manifest['contraction']['9'][key])

# Local second and vector moments, including the whole carry as its own step.
QD = comb(n,2)*P**2*v
QN = W1-lower
Qp = max(QN,v)
Vt = max(QN-dl/4,r,v-2*l2-p0**2,v2-5*p0**2)
X2 = max(v-(l2+lower**2)/2,v2-3*(2*p0**2+lower**2)/4)
Hn = (Vg+(1+Qa)/4+17*X2)/n
hb = max(r+max(2*(W1-r),3*(X2-r),0)/n,Hn-Q(1,4*n))
assert 0 < QN < hb and 0 < Vt < Vg
bp = max(W1-hb,0)+n*max(Hn-hb,0)
H2 = z*(hb*A+bp*jmax)+(g0+z*Cs/2)*QD+gp*Vt
Kr = z*(rt(Vg*A)+rt(2*Cs*QD+Ca*Qp))**2/4
I, J, L3 = Q(1,n)+3*b1+3*b2+b3,1+3*Qa+A0,A0+2*(1-(1-P)**n)*Qa
oD = z**2*(Qp*I*rt(J*L3**2,3)+2*Cs*Ca*QD)/4
oE = z**2*(Vt*Ca**2+(Vg-Vt)*Cs**2*Qa+Cs*Ca*(2*Vt+Qp/4)+3*Cs**2*QD/2)
oE0 = z**2*(Cs*Ca*Qp/4+Cs**2*QD/2)


def bridge(a,b):
    return z*(hb*(a*alpha+b*B*z*(Cs+Ca))*A+bp*(a+b*B)*Ai*H)


K = (bridge(1+be,1)+A*(oD+oE)+Kr*H
     +2*rt(bridge(0,1)*A*oD)+2*rt(bridge(jc,0)*A*oE0))
Tm,Cb = rt(1+Qa),rt(Q(1,n)+2*e1+e2)
bmax = max(Q(1,n)+e1,r1,Ai)
R1,K0 = (1+be+B)*rt(Vg*Qa),(1+be)*Tm+B*rt(Qa)
jg = (q+z*max((1+Ai)*R1,Ai*(Tm+Cb)*K0+(Ai+bmax)*R1))/2
Lb = max(e1,2*r1,7*f1,7*v/36)
jh = z*(M0*(max(Qa/n,d2/6)+Lb)+B*max((1+Qa)/n,(2*Ai+d2)/6)
        +Ai*bmax*A+(Q(3,n)+Lb)*Ai*B)/2
Ct0,Ct1 = Cs+Ca,max(Q(1,n)+3*e1+3*e2+e3,3*r1+3*r2+r3)
assert Ct1 <= Ct0
Fm = 2*rt(m*QD)+rt(Vg*A4)
Fp = max(rt(m*QD),Ai**2+Ai*rt(Qp*d2))
jT = jg+rt(H*Kr)+z*(Ct1*Fm+(Ct0-Ct1)*Fp)/2
X,Y = jT*jh,jT**2*H

# Project the single nonnegative series by j parity using geometric derivatives.
def sums(x):
    return 1/(1-x),x/(1-x)**2,2*x**2/(1-x)**3


def triple(mass,second):
    return mass,rt(mass*second),second


def product(a,b):
    return tuple(sum(comb(k,i)*a[i]*b[k-i] for i in range(k+1)) for k in range(3))


base, direction = [], []
a2 = ((eps+d2)*QD+M0*(eps+QN))/4
for sign in (1,-1):
    s0,s1,sf = [(a-sign*b)/2 for a,b in zip(sums(rho),sums(-rho))]
    assert min(s0,s1,sf) > 0
    def square(a,b):
        return a*a*s0+2*a*b*s1+b*b*(s1+sf)
    zero = int(sign==1)
    bm = zero*m+A*H*s0
    bs = zero*QD+(A*H2+3*QD*H/2+Vt*alpha*A)*s0+A*(K+2*X)*s1/rho+A*Y*sf/rho**2
    dm = eps*(bm+zero)+(c0+Q(1,n))*H*s0
    ds = eps*bs+square(rt(a2*H)+rt(c0*H2),rt(c0*K/rho))+square(rt(H)+rt(H2),rt(K/rho))/n
    base.append(triple(bm,bs))
    direction.append(triple(dm,ds))
assert sum(row[0] for row in direction) == r0
ell = 1/(1-P**2)
rows = [numbers('.030005466 .081466488 .224363381'.split()),
        numbers('.051383691 .110886824 .243939499'.split())]
insert = []
for i in range(2):
    translated = product((1,1,1),direction[i])
    insert.append(tuple(ell*(P*translated[k]+direction[1-i][k]) for k in range(3)))
assert 17*P*sum(row[0] for row in insert) == kappa
residual = []
for i in range(2):
    corrections = [product(rows[j],insert[i^j]) for j in range(2)]
    residual.append([rows[i][k]-base[i][k]-z*insert[i][k]
                     -17*P*sum(t[k] for t in corrections) for k in range(3)])
assert min(map(min,residual)) > 0
# Only now compare against the archived, separately solved fourth-power route.
paired = archive('nine-paired-audit')
assert paired['space_sha'] == files['outputs/nine-space-audit-2026-12-16.json']
assert paired['source'] == sha(root/'proofs/audit-nine-paired-2026-12-16.py')
for k,x in dict(rho=rho,H=H,q=q,H2=H2,K=K,Kr=Kr,jh=jh,bridge=jg).items():
    assert x <= Q(paired['local'][k])
for k,x in [('cross_terminal',X),('cross_middle',Y)]:
    assert x <= Q(paired['original'][k])
assert all(Q(x) <= b for aa,bb in zip(paired['original']['pair'],rows) for x,b in zip(aa,bb))

# Table comparisons use the supersolution itself, not the archived output.
mass,first,N2 = map(sum,zip(*rows))
Nlo = 1-mass
F2 = ell*(z+17*P*(mass+2*first+(1+P)*N2))
muL = p0*(1-eps)
assert Nlo > Q('.90') and N2 < Q('.70') and F2 < Q('2.40') and 17*P*mass < n*muL
# Values are terminating decimals from frequencies.tex.
y,h,mu0,amp,beta,Nb,E,S,R,Nplus = numbers(
    '1.299 .54 .05850511 .07822160 1.06214065 1.03000547 .03000547 .24393950 .08831590 1.08138916'.split())
assert 0 < mu0 <= muL < P and beta <= 1/(1-muL) and h <= 1-muL
assert y*P*ell <= amp and 1+rows[0][0] <= Nb and rows[0][0] <= E
assert rows[1][2] <= S and 17*P*mass/(1-P) <= R and 1+mass <= Nplus
c,delta = Q(n,8),1-h-P
assert 0 < amp*c <= delta and amp*17 >= Q(1,2)
low = y*beta-Nb-amp*c*E/delta-(amp*17*(1-mu0)+amp**2*c)*S
high = min(y*(1-mult*(1-g-mu0)-R)-g*Nplus for mult in (z*ell,n*mu0) for g in (h, Q(2)))
assert low > Q('.027749') and high > Q('.035027')
review = archive('nine-space-review')
assert review['inputs'] == dict(L='13/10', P='3/50', d=9,h=38,m0='9/10',u='7/10',v='12/5')
assert y < Q('1.30')
spatial = numbers(walks['space'])
target = numbers('.138591 .137910 .062506 .073102 .070605'.split())
assert all(a < b < c for a,b,c in zip(spatial,target,constraints))
upper = dict(start01=start01,startfar=startfar,A4=A4,eps=eps,Ai=Ai,m=m,I=I,J=J,L3=L3,
             q=q,H=H,rho=rho,r0=r0,kappa=kappa,H2=H2,Kr=Kr,K=K,jh=jh,jT=jT,X=X,Y=Y,
             M2N=N2,M2F=F2,R=17*P*mass/(1-P),shifted_triangle=shift)
result = dict(critical_claim=False, finite_comparisons_passed=True, source=sha(source),
              scope='d=9. Rational checks given the walk and space bounds. No test of probability events.',
              archive_sha256=files, units='1e-15 except exact_rational_rows',
              exact_rational_rows=[[str(t) for t in row] for row in rows],
              upper={k:units(x) for k,x in upper.items()},
              lower=dict(N=units(Nlo,False),low=units(low,False),high=units(high,False)),
              residual_lower=[[units(t,False) for t in row] for row in residual],
              spatial_upper=[units(t) for t in spatial])
if __name__ == '__main__':
    text = json.dumps(result,indent=2,sort_keys=True)+'\n'
    out = root/'outputs'/(source.stem+'.json')
    if out.exists():
        assert out.read_bytes() == text.encode(), 'existing output differs'
    else:
        with out.open('x',encoding='utf8') as stream:
            stream.write(text)
    print('OK', out.name, sha(out))
