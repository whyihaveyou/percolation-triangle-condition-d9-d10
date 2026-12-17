"""Run the five paper checks in a fresh temporary directory, compare every byte.
No network, third-party packages or repository-specific absolute paths are used.
"""
from pathlib import Path
import tempfile, hashlib, json, sys, subprocess
if not __debug__:raise RuntimeError('assertions must be enabled')
ROOT=Path(__file__).resolve().parents[1]
PAPER=ROOT/'triangle-paper'
sha=lambda data:hashlib.sha256(data).hexdigest()
checks={'check':'certificates','prefix':'prefix','verify_interfaces':'interfaces','pair_inputs':'pair_inputs','paired':'paired'}

def run():
    deps=set(json.loads((PAPER/'interfaces.json').read_text())['sha256'])
    deps.update(['proofs/audit-nine-space-2026-12-16.py','outputs/short-positive-2026-12-16.json',
                 'proofs/check-short-positive-2026-12-16.py','triangle-paper/replay.py'])
    deps.update(json.loads((ROOT/'outputs/short-positive-2026-12-16.json').read_text())['source_sha256'])
    deps.update('triangle-paper/'+name+'.py' for name in checks)
    expected={'triangle-paper/'+name+'.json' for name in checks.values()}
    inputs={};outputs={}
    with tempfile.TemporaryDirectory() as td:
        td=Path(td); folder=td/'triangle-paper'
        for rel in sorted(deps-expected):
            assert '..' not in Path(rel).parts and not Path(rel).is_absolute()
            item=td/rel;item.parent.mkdir(exist_ok=True,parents=True)
            data=(ROOT/rel).read_bytes();item.write_bytes(data);inputs[rel]=sha(data)
        for script,target in checks.items():
            print('Checking',script,flush=True,file=sys.stderr)
            data=subprocess.check_output([sys.executable,'-E','-s','-B',str(folder/(script+'.py'))],cwd=td)
            dest=folder/(target+'.json');assert not dest.exists()
            assert data==(PAPER/dest.name).read_bytes(),dest.name
            dest.write_bytes(data);outputs[dest.name]=sha(data)
        for rel,digest in json.loads((folder/'interfaces.json').read_text())['sha256'].items():
            assert sha((td/rel).read_bytes())==digest,rel
    return dict(critical_claim=False,clean_directory=True,byte_identical=True,regenerated=outputs,input_sha256=inputs)
if __name__=='__main__': print(json.dumps(run(),indent=2))
