#!/usr/bin/env python3
"""Fresh complete replay. A partial or failed invocation can never return zero."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time
import traceback

sys.dont_write_bytecode=True
PKG=Path(__file__).resolve().parents[1]
assert not list((PKG/'proof').rglob('*.pyc')), 'remove Python bytecode caches before replay'
sys.path.insert(0,str(PKG/'proof/whole'))
from prepare import prepare
from replay import replay
from variant import variant
from intrinsic_diff import differential
from generate import generate
from spec_unit import generate as generate_spec
from contract_gate import contracts
from build import build


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def package_paths():
    return {str(p.relative_to(PKG))for p in PKG.rglob('*')if p.is_file()and p.name!='ledger.json'
            and '__pycache__'not in p.parts and p.suffix not in {'.pyc','.vo','.vos','.vok','.glob'}}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True)
    a=ap.parse_args();rd=Path(a.run_dir).resolve()
    if a.jobs!=32:ap.error('--jobs 32 is required')
    if rd.exists()and any(rd.iterdir()):ap.error('--run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True);sys.pycache_prefix=str(rd/'python-cache')
    status=dict(argv=[sys.executable]+sys.argv,cwd=str(Path.cwd()),run_dir=str(rd),jobs=32,partial=True,passed=False,rc=1,
        gates=[],started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),check_sha256=sha(__file__),ledger_sha256=sha(PKG/'ledger.json'))
    def save():(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    def gate(name,fn):
        item=dict(name=name,passed=False,started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()));status['gates'].append(item);save();start=time.time()
        try:
            item['result']=fn();assert item['result'].get('passed',True)and not item['result'].get('partial',False),name
            item['passed']=True;print(name+': passed',flush=True)
        finally:item['seconds']=time.time()-start;save()
    save()
    try:
        ledger=json.loads((PKG/'ledger.json').read_text())
        def identity():
            assert sha(sys.executable)==ledger['tools']['python']['sha256'],'Python interpreter differs from pin'
            for obj in list(ledger['tools'].values())+[ledger['library']['manifest']]:assert sha(obj['path'])==obj['sha256'],obj['path']
            for p,h in ledger['external_sources'].items():assert sha(p)==h,p
            assert set(ledger['package_files'])==package_paths(),'package inventory differs'
            for p,h in ledger['package_files'].items():assert sha(PKG/p)==h,p
            lib=Path(ledger['library']['manifest']['path']).parent;count=0
            for line in (lib/'SHA256SUMS').read_text().splitlines():
                h,p=line.split(maxsplit=1);assert sha(lib/p)==h,p;count+=1
            assert ledger['library']['version']=='1.6'
            assert ledger['library']['manifest']['sha256']=='c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
            assert all(x in (PKG/'proof/replay.py').read_text()for x in ledger['compile_requirements'])
            for p in (PKG/'proof').rglob('*.v'):
                s=re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)
                assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Abort)\b',s),p
                assert not re.search(r'\btimeout\s+\d',s),p
                assert 'addr_of_arrow_field_inv'not in s,p
            assert '#include "../spec/compare_outputs.c"'in(PKG/'cex/runner.c').read_text()
            assert 'compare_outputs(output,gold,n)'in(PKG/'cex/runner.c').read_text()
            return dict(passed=True,library_files=count,pinned_package_files=len(ledger['package_files']))
        gate('identity',identity)
        gate('semantic-patch-fuzz-zero',lambda:variant(PKG,rd/'variant',ledger))
        gate('rule-lowering-and-call-closure',lambda:prepare(rd/'lowering',ledger))
        gate('kernel-VC-generation',lambda:generate(PKG,rd/'kernel-vcs',ledger,32))
        gate('spec-VC-generation',lambda:generate_spec(rd/'spec-vcs',ledger,32))
        gate('exact-callee-contracts-and-mutations',lambda:contracts(rd/'kernel-vcs',rd/'spec-vcs',ledger,rd/'contract-audit.json'))
        def b1():
            root=Path(ledger['repo_root']);scanner=root/'build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py'
            files=sorted((rd/'kernel-vcs').glob('*/coq/unit_goal.v'))+sorted((rd/'spec-vcs').glob('*/coq/unit_goal.v'))
            assert len(files)==7
            argv=[ledger['tools']['python']['path'],str(scanner)]+list(map(str,files))
            def limits():resource.setrlimit(resource.RLIMIT_AS,(16*2**30,16*2**30))
            p=subprocess.run(argv,capture_output=True,text=True,timeout=120,preexec_fn=limits)
            (rd/'B1.log').write_text(p.stdout+p.stderr)
            (rd/'B1-command.json').write_text(json.dumps(dict(argv=argv,cwd=str(Path.cwd()),rc=p.returncode),indent=2)+'\n')
            assert p.returncode==0 and re.search(r'TOTAL: [1-9][0-9]* VCs, [1-9][0-9]* LHS atoms examined, 0 VCs with duplicate-address LHS in 7 files',p.stdout)
            return dict(passed=True,scope='approved scanner: points-to and UndefStructPred atoms; not array alias completeness')
        gate('B1',b1)
        gate('native-original-cex-fixed-lowering-copy-and-comparison',lambda:replay(rd/'qemu',ledger,32))
        gate('fresh-intrinsic-differential-and-Coq-data',lambda:differential(rd/'intrinsic-dt',ledger,32))
        gate('fresh-all-models-strategies-fields-typed-kernel-and-spec-modules',lambda:build(rd/'whole-Coq',rd/'kernel-vcs',rd/'spec-vcs',ledger,32))
        status.update(rc=0,partial=False,passed=True,pending=[],result='original-not-equivalent; A versus Bopt_fixed exact-byte equivalence in the documented real-init domain',
                      vlen=[128,256,512],variant='BOPT-004 [VEKTO-V-候选]',scope='C/QCP and the pinned unified intrinsic models; native differential evidence, not ISA refinement')
    except BaseException as e:
        status['error']=str(e);(rd/'failure.log').write_text(traceback.format_exc());print(str(e),file=sys.stderr)
    finally:
        status['command_manifests']=[str(p.relative_to(rd))for p in sorted(rd.rglob('commands.json'))]+[str(p.relative_to(rd))for p in [rd/'qemu/results.json',rd/'B1-command.json']if p.exists()]
        status['finished_utc']=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime());save()
    return status['rc']

if __name__=='__main__':sys.exit(main())
