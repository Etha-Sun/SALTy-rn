#!/usr/bin/env python3
"""Replay the pinned rule tool using package-local headers and installed compilers."""
import argparse, hashlib, json, os, subprocess, sys, time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',required=True,type=int)
    ap.add_argument('--run-dir',required=True,type=Path)
    a=ap.parse_args();assert a.jobs==32
    d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
    root=toolchain_root();tool=PKG/'vendor/rvv_ptr_lower'
    assert sha(tool/'rvv_ptr_lower.py')=='431eba80b86ab16821d5ba05bcbd7babbae20226ba84a02fbeccb8677292c37c'
    status=dict(command=sys.argv,jobs=a.jobs,scope='Pinned rule replay, not proof closure',steps=[],rc=1)
    try:
        for isa,side,cfgname,entry in [('neon','A-neon','config-neon-xc.json','test_neon'),('rvv','Bopt-rvv','config.json','xnn_x32_transposec_ukernel__8xv2_rvv')]:
            original=json.loads((tool/cfgname).read_text())
            # Change paths only. Keep every rule switch/profile/compiler flag.
            def rebase(x):
                if isinstance(x,dict):return {k:rebase(v) for k,v in x.items()}
                if isinstance(x,list):return [rebase(v) for v in x]
                if isinstance(x,str):
                    if x.startswith('research/sol-pipeline-comparison-20261030/'):return str(root/x)
                    if x.startswith('benchmark/XNNPACK'):return str(PKG/'vendor/xnnpack')+x[len('benchmark/XNNPACK'):]
                    if x.startswith('third_party/zephyr/'):return str(tool/'stub-include')
                return x
            config=d/(isa+'.config.json');config.write_text(json.dumps(rebase(original),indent=2)+'\n')
            out=d/isa;out.mkdir();env=os.environ.copy();env['RVV_PTR_LOWER_REPO']=str(PKG)
            env['ZIG_LOCAL_CACHE_DIR']=str(d/'zig-local');env['ZIG_GLOBAL_CACHE_DIR']=str(d/'zig-global')
            cmd=['prlimit','--as=34359738368','--','timeout','600',sys.executable,str(tool/'rvv_ptr_lower.py'),str(PKG/f'impl/x32-transposec.{side}.c'),'--out-dir',str(out),'--isa',isa,'--entry',entry,'--config',str(config)]
            t=time.monotonic();r=subprocess.run(cmd,cwd=PKG,env=env,text=True,capture_output=True)
            (d/(isa+'.log')).write_text(r.stdout+r.stderr)
            record=dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3),comparisons=[]);status['steps'].append(record)
            assert r.returncode==0,(isa,r.stdout[-1000:],r.stderr[-1000:])
            expected=PKG/'proof/lowered'/isa
            for p in sorted(expected.iterdir()):
                if p.suffix not in ['.h','.c']:continue
                q=out/p.name;eq=q.read_bytes()==p.read_bytes()
                record['comparisons'].append(dict(file=p.relative_to(PKG).as_posix(),sha256=sha(q),equal=eq))
                assert eq,'Rule output differs: '+p.name
            generated=json.loads((out/f'x32-transposec.{side}.lowering.json').read_text())
            assert not generated.get('rejections')
            record['rewrites']=len(generated['rewrites'])
        status['rc']=3
    except Exception as e:status['error']=str(e)
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps(status,indent=2));return status['rc']
if __name__=='__main__':raise SystemExit(main())
