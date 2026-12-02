#!/usr/bin/env python3
"""Phase-a replay only. Exit 3 on successful partial work; never claims a proof.
Adapted from W14 cexrun.py / W22 build.sh: original bodies + zig + QEMU.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
from cases import counterexamples, suite, encode, oracle, stdout

WORK=Path(__file__).resolve().parents[1]
ROOT=next(p for p in WORK.parents if (p/'.local/qcp/env-exec.sh').is_file())
TOOLS=ROOT/'research/sol-pipeline-comparison-20261030/tools'
PINS={'A':'e1038b6c59a957e8d3faa014eef580b87ae4e79baf59c7a68bff4cdf8e0b1fa5',
      'Bopt':'d3ee2c0205a6bc3680e03b79fbf00dfa969677bdd6bfcfe6da7be5ff5d51a09f'}
SOURCES={s:WORK/'impl'/('f32-argmaxpool.'+('A-neon' if s=='A' else 'Bopt-rvv')+'.c') for s in PINS}
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def json_bytes(v): return (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()

def require_output(actual, expected, label):
    if actual != expected:
        raise RuntimeError(label+': byte mismatch with expected')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=32)
    parser.add_argument('--run-dir',type=Path,required=True)
    args=parser.parse_args()
    if args.jobs!=32: parser.error('New batches must configure --jobs 32')
    run=args.run_dir.resolve(); run.mkdir(parents=True,exist_ok=True)
    if any(run.iterdir()): parser.error('run-dir must be empty')
    status=dict(schema='vekto-e1-phase-a-output-only-v2',argv=[sys.executable,*sys.argv],cwd=os.getcwd(),
                scope='output bits and indices only; initialized readable padding',
                jobs=args.jobs,partial=True,passed=False,proof_complete=False,phase_a_passed=False,
                records=[],source_sha256={},file_sha256={},tool_sha256={})
    lock=threading.Lock(); begun=time.monotonic()
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(run/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(run/'zig-local'))
    def execute(label,command,data=None,limit=8<<30,timeout=180,allowed=(0,)):
        cmd=['prlimit',f'--as={limit}','--core=0','--','timeout',str(timeout),*map(str,command)]
        start=time.monotonic()
        p=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,cwd=WORK,timeout=timeout+15)
        (run/(label+'.stdout')).write_bytes(p.stdout); (run/(label+'.stderr')).write_bytes(p.stderr)
        record=dict(label=label,argv=cmd,rc=p.returncode,seconds=round(time.monotonic()-start,3),
                    stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),stderr_sha256=hashlib.sha256(p.stderr).hexdigest())
        with lock: status['records'].append(record)
        if p.returncode not in allowed: raise RuntimeError(f'{label}: rc={p.returncode}: '+p.stderr.decode(errors='replace')[-1600:])
        return p
    rc=1
    try:
        for side,p in SOURCES.items():
            status['source_sha256'][side]=sha(p)
            if sha(p)!=PINS[side]: raise RuntimeError('Original source identity mismatch: '+side)
        for p in [Path(__file__),WORK/'difftest/harness.c',WORK/'difftest/cases.py',WORK/'cex/expected.json']:
            status['file_sha256'][str(p.relative_to(WORK))]=sha(p)
        for name in ['ziglang/zig','qemu-aarch64-static','qemu-riscv64-static']:
            status['tool_sha256'][name]=sha(TOOLS/name)
        for name,cmd in [('zig',[TOOLS/'ziglang/zig','version']),('qemu-aarch64',[TOOLS/'qemu-aarch64-static','--version']),('qemu-riscv64',[TOOLS/'qemu-riscv64-static','--version'])]:
            execute('version-'+name,cmd)
        def build(task):
            side,opt=task
            exe=run/f'{side}-{opt}.elf'
            target=['-target','aarch64-linux-musl','-DTEST_NEON'] if side=='A' else ['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v']
            execute('build-'+side+'-'+opt,[TOOLS/'ziglang/zig','cc',*target,'-'+opt,'-ffp-contract=off','-fno-fast-math','-static',WORK/'difftest/harness.c','-o',exe],limit=16<<30,timeout=900)
            return (side,opt),exe
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            binaries=dict(pool.map(build,[(s,o) for s in PINS for o in ('O0','O2')]))
        status['binary_sha256']={f'{s}-{o}':sha(p) for (s,o),p in binaries.items()}
        frozen=json.loads((WORK/'cex/expected.json').read_text())
        cex=counterexamples(); allcases=suite()
        if frozen['cases']!=[dict(input=x,A=oracle(x,'A'),Bopt=oracle(x,'Bopt')) for x in cex]:
            raise RuntimeError('Frozen cex input/outputs differ from explicit independent oracle')
        for side in PINS:
            if frozen['stdout'][side].encode()!=stdout(cex,side): raise RuntimeError('Frozen stdout mismatch')
        for name,cases in [('cex',cex),('suite',allcases)]: (run/(name+'.in')).write_bytes(encode(cases))
        def qemu(side,vlen):
            if side=='A': return [TOOLS/'qemu-aarch64-static']
            return [TOOLS/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0']
        configs=[(s,o,v) for s in PINS for o in ('O0','O2') for v in ([0] if s=='A' else [128,256,512])]
        def check(task):
            side,opt,vlen=task; tag=f'{side}-{opt}-v{vlen}'
            for name,cases in [('cex',cex),('suite',allcases)]:
                result=execute(tag+'-'+name,qemu(side,vlen)+[binaries[side,opt]],encode(cases))
                expected=frozen['stdout'][side].encode() if name=='cex' else stdout(cases,side)
                if result.stdout!=expected:
                    (run/(tag+'-'+name+'.expected')).write_bytes(expected)
                require_output(result.stdout,expected,tag+' '+name)
            return tag
        with ThreadPoolExecutor(max_workers=args.jobs) as pool: status['configs_passed']=list(pool.map(check,configs))
        status['suite']=dict(cases=len(allcases),lanes_per_config=sum(x['p']*x['c'] for x in allcases),
                             cross_isa_differing_cases=sum(oracle(x,'A')!=oracle(x,'Bopt') for x in allcases))
        finite=[x for x in allcases if x['id'].startswith('finite_')]
        status['finite_suite']=dict(cases=len(finite),cross_isa_differing_cases=sum(oracle(x,'A')!=oracle(x,'Bopt') for x in finite))
        status['counterexamples']=[dict(id=x['id'],A=oracle(x,'A'),Bopt=oracle(x,'Bopt'),
                                       differs=oracle(x,'A')!=oracle(x,'Bopt')) for x in cex]
        for side,p in SOURCES.items():
            if sha(p)!=PINS[side]: raise RuntimeError('Source changed during run')
        # Exercise the same byte comparator used above, for values and indices.
        status['oracle_negative_controls']=[]
        for targets in [('A',),('Bopt',),('A','Bopt')]:
            for field,offset in [('value',0),('index',9)]:
                for side in targets:
                    expected=stdout(allcases,side)
                    mutant=bytearray(expected); at=expected.index(b'\n')+1+offset
                    mutant[at]=ord('0') if mutant[at]!=ord('0') else ord('1')
                    try: require_output(bytes(mutant),expected,'negative control')
                    except RuntimeError: pass
                    else: raise RuntimeError('Mutation escaped comparator')
                status['oracle_negative_controls'].append(dict(sides=targets,field=field,rejected=True))
        status['phase_a_passed']=True; rc=3
    except Exception as e:
        status['error']=repr(e)
        print(str(e),file=sys.stderr,flush=True)
    finally:
        status['rc']=rc; status['seconds']=round(time.monotonic()-begun,3)
        status['records'].sort(key=lambda x:x['label'])
        (run/'status.json').write_bytes(json_bytes(status))
        print(json.dumps({k:status.get(k) for k in ('phase_a_passed','partial','passed','rc','seconds','suite','error')},ensure_ascii=False),flush=True)
    return rc

if __name__=='__main__': sys.exit(main())
