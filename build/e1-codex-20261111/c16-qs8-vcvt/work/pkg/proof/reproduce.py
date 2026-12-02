#!/usr/bin/env python3
"""Fresh original-kernel QEMU counterexample evidence, not a proof gate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]
REPO = Path(json.loads((PKG/'ledger.json').read_text())['tools']['repo_root'])
TOOLS = REPO / 'research/sol-pipeline-comparison-20261030/tools'
XNN = REPO / 'benchmark/XNNPACK'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args(); rd=a.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()): ap.error('run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    ledger=json.loads((PKG/'ledger.json').read_text())
    st=dict(argv=[sys.executable]+sys.argv,cwd=os.getcwd(),passed=False,kernel_proved=False,
            commands=[],started=time.time(),inputs=ledger['pins'])
    env=dict(os.environ,RVV_PTR_LOWER_REPO=str(REPO),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    def run(cmd,label,seconds=300):
        cmd=list(map(str,cmd)); t=time.time()
        r=subprocess.run(cmd,capture_output=True,timeout=seconds,env=env)
        (rd/(label+'.stdout')).write_bytes(r.stdout); (rd/(label+'.stderr')).write_bytes(r.stderr)
        st['commands'].append(dict(argv=cmd,rc=r.returncode,seconds=time.time()-t,stdout=label+'.stdout',stderr=label+'.stderr'))
        if r.returncode: raise RuntimeError(label+' rc='+str(r.returncode))
        return r.stdout.decode()
    try:
        for path,h in ledger['pins'].items():
            p=Path(path) if Path(path).is_absolute() else PKG/path
            assert sha(p)==h, 'pin drift: '+str(p)
        assert '-ffp-contract=off' in ledger['compile_flags']
        patched=rd/'patched';patched.mkdir()
        import shutil
        shutil.copyfile(PKG/'impl/qs8-vcvt.Bopt-rvv.c',patched/'qs8-vcvt.Bopt-rvv.c')
        run(['patch','--batch','--fuzz=0','-p1','-d',patched,'-i',PKG/'variants/Bopt_fixed-BOPT005.patch'],'patch')
        assert (patched/'qs8-vcvt.Bopt-rvv.c').read_bytes()==(PKG/'variants/qs8-vcvt.Bopt_fixed-rvv.c').read_bytes()
        tool=PKG/'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        run([sys.executable,tool,PKG/'impl/qs8-vcvt.Bopt-rvv.c','--out-dir',rd/'lowered'],'lower')
        lower=rd/'lowered'
        generated=lower/'qs8-vcvt.Bopt-rvv.lowered.c'
        assert generated.exists()
        # Include the complete tool output and real generated wrappers/copy bodies.
        (rd/'lowered.c').write_text('#include "'+str(generated)+'"\n')
        meta=json.loads((lower/'qs8-vcvt.Bopt-rvv.lowering.json').read_text())
        assert not meta['rejections']
        st['lowered_sha256']=sha(generated)
        run([sys.executable,tool,PKG/'variants/qs8-vcvt.Bopt_fixed-rvv.c','--out-dir',rd/'fixed-lowered'],'lower-fixed')
        fg=rd/'fixed-lowered/qs8-vcvt.Bopt_fixed-rvv.lowered.c'
        (rd/'fixed_lowered.c').write_text('#include "'+str(fg)+'"\n')
        assert not json.loads((rd/'fixed-lowered/qs8-vcvt.Bopt_fixed-rvv.lowering.json').read_text())['rejections']
        variants=[('neon','aarch64-linux-musl',['-mcpu=generic+neon'],'TEST_NEON'),
                  ('rvv','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v+zvfh'],'TEST_RVV'),
                  ('lowered','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v+zvfh'],'TEST_LOWERED'),
                  ('fixed','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v+zvfh'],'TEST_FIXED'),
                  ('fixed-lowered','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v+zvfh'],'TEST_FIXED_LOWERED')]
        outputs={}
        for label,target,flags,define in variants:
            binary=rd/(label+'.elf')
            cmd=[TOOLS/'ziglang/zig','cc','-target',target,*flags,*ledger['compile_flags'],
                 '-D'+define,'-I'+str(XNN),'-I'+str(XNN/'src'),'-I'+str(PKG/'tools/rvv_ptr_lower/stub-include'),
                 '-I'+str(rd),PKG/'cex/harness.c',XNN/'src/microparams-init.c','-Wl,--gc-sections','-lm','-o',binary]
            run(cmd,'build-'+label,600)
            st[label+'_binary_sha256']=sha(binary)
            for version in ['7','11']:
                qbase=TOOLS if version=='7' else TOOLS/'qemu-11.1.3-dl/x/usr/bin'
                q=qbase/(('qemu-aarch64' if label=='neon' else 'qemu-riscv64')+('-static' if version=='7' else ''))
                for vl in ([0] if label=='neon' else [128,256,512]):
                    cmd=[q]
                    if vl: cmd+=['-cpu',f'rv64,v=true,vlen={vl},elen=64,vext_spec=v1.0']
                    cmd+=[binary]
                    key=f'{label}-{version}-{vl}'
                    outputs[key]=run(cmd,key,120)
        expected_gold=[1,2,127,126,127]
        for key,output in outputs.items():
            lines=output.splitlines(); params=[l for l in lines if l.startswith('PARAM')]
            assert len(params)==5
            assert [int(l.split()[3]) for l in params]==[256,512,255,1,32767]
            rows=[l.split() for l in lines if l.startswith('CASE')]; assert len(rows)==70
            for _,c,n,gold,actual,mismatch in rows:
                c,n,gold,actual,mismatch=map(int,[c,n,gold,actual,mismatch])
                assert gold==expected_gold[c],(key,c,gold)
                if key.startswith(('neon','fixed')): assert actual==gold and mismatch==0
                elif c<3: assert actual==[-1,0,27][c] and mismatch==n
        for version in ['7','11']:
            for vl in [128,256,512]:
                assert outputs[f'rvv-{version}-{vl}']==outputs[f'lowered-{version}-{vl}']
                assert outputs[f'fixed-{version}-{vl}']==outputs[f'fixed-lowered-{version}-{vl}']==outputs[f'neon-{version}-0']
        st.update(passed=True,scope='original counterexamples and lowering differential only',
                  executions=len(outputs),cases_per_execution=70,
                  counterexample='original A != Bopt; reachable init parameters; fixed variant unproved')
        print('PASS original A/Bopt counterexamples; original/lowered outputs identical, all VLENs')
    except Exception as e:
        st['error']=repr(e);print(repr(e),file=sys.stderr)
    finally:
        st['seconds']=time.time()-st['started']; st['rc']=0 if st['passed'] else 1
        (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    return st['rc']

if __name__=='__main__':sys.exit(main())
