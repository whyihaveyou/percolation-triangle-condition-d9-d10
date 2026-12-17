"""Exact simple-polygon upper bounds and the two-neighbour seed. Python 3 stdlib."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from hashlib import sha256
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent  # 仓库根目录（脚本位于 proofs/）
DATA={7:('1.093906315587847996','1.093906315587847997','1.366786169526220173'),
      8:('1.078647012016925558','1.078647012016925559','1.289002789702235848'),
      9:('1.067746086381','1.067746086382','1.239873031021'),
      10:('1.05954374','1.05954375','1.20560749')}


def dec(x,up=False,digits=12):
    k=10**digits
    y=-((-x*k)//1) if up else x*k//1
    return ('-' if y<0 else '')+str(abs(y)//k)+'.'+str(abs(y)%k).zfill(digits)


def coefficients(d,N):
    n=2*d
    a=[1]+[0]*(N//2)
    for _ in range(d):
        a=[sum(a[k]*comb(j,k)**2 for k in range(j+1)) for j in range(N//2+1)]
    walks=[val*comb(2*j,j) for j,val in enumerate(a)]
    # C(z)=(1-(n-1)z^2)[sum W_{2k} z^{2k}/(1+(n-1)z^2)^{2k+1}-1/(1-z^2)]
    c={}
    for j in range(N//2+1):
        c[2*j]=sum(v*(-(n-1))**(j-k)*(comb(j+k,j-k)+(comb(j+k-1,j-k-1) if j>k else 0))
                   for k,v in enumerate(walks[:j+1]))-(2-n if j else 1)
    assert c[0]==c[2]==0 and c[4]==n*(n-2)
    assert all(c[m]>0 and c[m]%n==0 for m in range(4,N+1,2))
    return c


def totals(n,p,J,Z):
    # A dot means z d/dz at z=p. Z = J + dot J for the SRW variable at 1.
    s=(n-1)*p*p
    c=(1-p*p)/(1+s)
    dc=-2*p*p/(1+s)-2*s*c/(1+s)
    k=(1-s)/(1-p*p)
    dk=(-2*s+2*p*p*k)/(1-p*p)
    g,dg=c*J,dc*J+c*(1-2*s/(1+s))*(Z-J)
    C,dC=k*(g-1),k*dg+dk*(g-1)
    return C,dC-C


def eliminate(n,p,cs,N,w,full):
    r=(n-3)*(n-5)
    dual={};gain=0
    for m in range(N,3,-2):
        price=F((m+4)*r,1+(m==4))*p**4
        dual[m]=F(w(m))-dual.get(m+4,0)*price
        assert 0<=dual[m]<=w(m)
        gain+=(w(m)-dual[m])*p**m*cs[m]
    assert 0<gain<full and sum(w(m)*cs[m]*p**m for m in range(4,N+1,2))<=full
    return full-gain,min(dual[m]/w(m) for m in dual)


def solve(d,N=160):
    n=2*d;p=F(1,n-1)
    src=ROOT/'lean/PercolationIR'/('Walk78.lean' if d<9 else 'WalkCertified.lean')
    assert f"ReturnBounds {d} {' '.join(DATA[d])}" in src.read_text()
    jlo,jhi,zhi=map(F,DATA[d])
    cs=coefficients(d,N)
    # Both expressions affine in J,Z. Maximise over the containing rectangle.
    vals=[totals(n,p,j,z) for j in (jlo,jhi) for z in (F(1),zhi)]
    c0=max(row[0] for row in vals); c1=max(row[1] for row in vals)
    a0,m0=eliminate(n,p,cs,N,lambda m:1,c0)
    a1,m1=eliminate(n,p,cs,N,lambda m:m-1,c1)
    eps=a0/(n*p);v=p+(1-p)*eps;S=a1/p**2
    assert 0<eps<1 and p<v<1
    # Use the exact input values in the recurrence, then check a second time
    # with the rounded-up entry data printed for independent readers.
    def iterate(v,S):
        A=p*p*S/2;t=(v-p)/(1-p);l=F(1)
        rows=[]
        for _ in range(5):
            assert 1-F(2,n)<=l<=1 and p/(1+p)<l
            h=(1-t*l)/(1+p*(1-t));R=1-n*p*h+A*l
            assert R>0
            rows.append(dict(ell_upper=dec(l,True),h_lower=dec(h),inverse_upper=dec(R,True),chi_lower=dec(1/R)))
            l=1-F(2,n)*(1-R-A*l)
        return rows,1/R
    rows,chi=iterate(v,S)
    safe,lo=iterate(F(dec(v,True)),F(dec(S,True)))
    assert lo<=chi
    if d==8: assert lo>F('61.32394') and F(1,lo)<F('.016554577535')
    return dict(n=n,start=str(p),N=N,squares_per_gap=(n-3)*(n-5),J_Z_input=DATA[d],
      source=str(src.relative_to(ROOT)),source_sha256=sha256(src.read_bytes()).hexdigest(),
      C0_upper=dec(c0,True,18),C1_minus_C0_upper=dec(c1,True,18),
      A0_upper=dec(a0,True,18),A1_minus_A0_upper=dec(a1,True,18),
      min_dual_ratio=dec(min(m0,m1)),nu_upper=dec(v,True),length_sum_upper=dec(S,True),
      iteration_exact=rows,iteration_displayed=safe,chi_lower=dec(lo),
      coefficients_sha256=sha256(json.dumps(cs,sort_keys=True).encode()).hexdigest())


if __name__=='__main__':
    rows={d:solve(d) for d in DATA}
    out=dict(critical_claim=False,scope='Exact arithmetic for the polygon argument at p=1/(2d-1) only',
             generator_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),cases=rows)
    HERE.joinpath('polygon-seed.json').write_text(json.dumps(out,indent=2)+'\n')
    for d,r in rows.items(): print(d,r['nu_upper'],r['length_sum_upper'],r['chi_lower'],r['min_dual_ratio'])
