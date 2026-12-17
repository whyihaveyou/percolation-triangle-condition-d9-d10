"""Connect the original exact-moment audits to Tables 1--3. No model assumptions are certified here."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,sys,runpy,io,json,contextlib
from fractions import Fraction as Q
import check
if not __debug__:raise RuntimeError('enable assertions')
folder=Path(__file__).resolve().parent
root=folder.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files={}
def track(f):
    files[str(f.relative_to(root))]=sha(f);return f

def replay(name):
    with TemporaryDirectory() as tmp:
        script=track(root/'proofs'/('audit-'+name+'-2026-12-16.py'))
        saved=track(root/'outputs'/(name+'-audit-2026-12-16.json'))
        temp=Path(tmp)/'output.json';old=sys.argv
        try:
            sys.argv=[str(script),'--output',str(temp)]
            with contextlib.redirect_stdout(io.StringIO()): vals=runpy.run_path(str(script))
        finally:sys.argv=old
        assert saved.read_bytes()==temp.read_bytes()
        return vals,json.loads(saved.read_bytes())

def read(f):return json.loads(track(root/'outputs'/(f+'-2026-12-16.json')).read_text())
def table(label,aa,bb,le=True):
    assert len(aa)==len(bb)
    for i,(x,y) in enumerate(zip(aa,bb)):
        if not (Q(x)<=Q(y) if le else Q(x)>=Q(y)):raise ValueError((label,i,str(x),str(y)))

def verify():
    v,q=replay('nine-paired');original=q['original'];plus,minus=original['pair'];P=v['P']
    rho9=v['rho'];H=v['H'];eps=v['eps']
    r9=eps*(1+v['m']+v['A']*H/(1-rho9))+(v['cc']+Q(1,18))*H/(1-rho9)
    norm9=17*P*r9/(1-P)
    assert rho9<Q('.228') and r9<Q('.009979') and norm9<Q('.01083')
    mass=Q(plus[0])+Q(minus[0]);err=17*P*mass/(1-P)
    table('9 positive lower',[v['mu'],v['beta'],original['N_lower']],['.05850511','1.06214065','.90'],False)
    table('9 upper',[v['ay'],1+Q(plus[0]),plus[0],minus[2],err,1+mass,original['N2'],original['F2']],
          ['.07822160','1.03000547','.03000547','.24393950','.08831590','1.08138916','.70','2.40'])
    s=read('nine-space-review');r=read('nine-space-audit')
    table('9 spatial',r['space'],['.138591','.137910','.062506','.073102','.070605'])
    a=s['fourier']['upper'];x=s['near']['(2,)'];
    fixed=Q(x['head'])+2*Q(a['B_H'])+4*Q(a['A_H'])+Q(a['E_V'])+2*Q(a['M'])
    assert fixed<Q('.0599727') and Q(a['D_H'])<Q('.000233118') and fixed+8*Q(a['D_H'])/9<Q('.060180')
    v,q=replay('short-positive');z=v['z'];err=z*(v['psi'][0]*v['fr'][0]+v['sp'][0]*(v['g'][0]-v['fr'][0]))
    rho10=v['rho'];r10=v['r'][0];norm10=19*v['p']*r10/(1-v['p'])
    assert rho10<Q('.177') and r10<Q('.007505') and norm10==v['mult'][0]<Q('.00814')
    table('10 lower',[v['lo'],v['beta']-v['cost'],q['Nlower']],['.05241','.95295544','.91'],False)
    table('10 upper',[v['a'],v['Nbase'],v['E'],v['SO'],err,v['Nup'],q['N2'],q['F2']],
          ['.07013084','1.02708110','.017988','.14665105','.07061358','1.06489928','.65','2.10'])
    weighted=read('weighted-prefix-output')
    assert Q(weighted['upper'])<Q('.044971')
    assert weighted['standalone_sufficient_conditions']==dict(d=10,L='13/10',lower_N='91/100',N_second='13/20',F_second='21/10',p_max='53978375397/1000000000000')
    assert weighted['checker_sha256']==sha(track(root/'proofs/check-weighted-prefix-output-2026-12-16.py'))
    for filename,digest in weighted['source_sha256'].items():assert sha(track(root/filename))==digest
    for name in ['nine-space-review','common-probability-review']:
        path=track(root/'proofs'/((('check-' if name.startswith('common') else '')+name)+'-2026-12-16.py'))
        q=read(name);assert sha(path)==q.get('source',q.get('sha256'))
    for slug in ['nine-unweighted-review','nine-moment-review','nine-space-review','ten-unweighted-review','ten-moment-review','common-probability-review']:
        track(root/'proofs'/(slug+'-2026-12-16.md'))
    for k in ['check.py','prefix.py','prefix.json','certificates.json','verify_interfaces.py']:track(folder/k)
    for d in [9,10]:
        row=json.load(open(folder/'prefix.json'))[str(d)];u=Q(row['shifted_upper']);m=Q(row['neighbor'])
        assert u==3*m+3*Q(row['raw'][1])+Q(row['raw'][2])
        vals=row['raw']+[row['neighbor'],row['shifted_upper']]
        limits=(['.06541305','.02838761','.08476043','.06508827','.365189'] if d==9
                else ['.05818372','.02092135','.04640206','.05795672','.283037'])
        assert len(vals)==len(limits)==5
        for col,(val,limit) in enumerate(zip(vals,limits)):
            if Q(val)>=Q(limit):raise ValueError(('strict prefix',d,col,val,limit))
        assert json.loads(json.dumps(check.phase(d),default=str))==json.load(open(folder/'certificates.json'))[str(d)]['conditional_phase']
    def up(x):return str(-((-x*10**10)//1))
    result={str(d):{k:up(v) for k,v in zip(['rho','r0','normalized_row'],values)} for d,values in [(9,(rho9,r9,norm9)),(10,(rho10,r10,norm10))]}
    return dict(critical_claim=False,finite_comparisons_passed=True,rounded_up_units='1e-10',contraction=result,sha256=files)
if __name__=='__main__':print(json.dumps(verify(),indent=2))
