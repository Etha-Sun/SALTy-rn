#!/usr/bin/env python3
"""Original-body QEMU replay; testing evidence only, not a kernel proof."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[2]
REPO = Path('/srv/home/yuechunsun/tools/lean')
TOOLS = REPO/'research/sol-pipeline-comparison-20261030/tools'
XNN = REPO/'benchmark/XNNPACK'
RULE = PKG/'tools/rvv_ptr_lower'

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def limits(): resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--run-dir',required=True); ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--neon-host',type=Path,default=PKG/'proof/preprocess/neon/host-kernel.c')
    ap.add_argument('--rvv-lowered',type=Path,default=PKG/'proof/lowered/rvv/qu8-vadd-minmax.Bopt-rvv.lowered.c')
    ap.add_argument('--fixed-source',type=Path,default=PKG/'variants/qu8-vadd-minmax.Bopt_fixed-rvv.c')
    ap.add_argument('--fixed-lowered',type=Path,default=PKG/'proof/lowered/rvv-fixed/qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c')
    args=ap.parse_args(); rd=Path(args.run_dir).resolve()
    if rd.exists() and any(rd.iterdir()): ap.error('run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'local-cache'))
    status={'kind':'original-C-QEMU-replay','partial':True,'kernel_proved':False,'jobs':args.jobs,
            'argv':[sys.executable]+sys.argv,'cwd':str(Path.cwd()),'commands':[], 'pins':{},'started':time.time()}
    def run(label,cmd):
        cmd=list(map(str,cmd)); start=time.time()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,timeout=600,env=env,preexec_fn=limits)
            rc=p.returncode; so=p.stdout; se=p.stderr
        except subprocess.TimeoutExpired as e:
            rc=124; so=str(e.stdout or ''); se=str(e.stderr or '')
        (rd/(label+'.out')).write_text(so); (rd/(label+'.err')).write_text(se)
        record={'label':label,'argv':cmd,'rc':rc,'seconds':time.time()-start}
        status['commands'].append(record)
        if rc: raise RuntimeError(f'{label}: rc={rc}, see {rd/(label+".err")}')
        return so
    rc=1
    try:
        sources={'A':PKG/'impl/qu8-vadd-minmax.A-neon.c','Bopt':PKG/'impl/qu8-vadd-minmax.Bopt-rvv.c',
                 'A_lowered':args.neon_host.resolve(),
                 'Bopt_lowered':args.rvv_lowered.resolve(),
                 'A_full':PKG/'impl/qu8-vadd-minmax.A-neon.c',
                 'Bfix':args.fixed_source.resolve(),
                 'Bfix_lowered':args.fixed_lowered.resolve()}
        inc=sources['A_lowered'].read_text().splitlines()[0]
        assert inc.startswith('#include "') and inc.endswith('"')
        neon_header=Path(inc[len('#include "'):-1])
        rvv_header=sources['Bopt_lowered'].parent/'qcp_rvv_ptr_ops.h'
        for p in [*sources.values(),XNN/'src/microparams-init.c',XNN/'src/qu8-vadd/gen/qu8-vadd-minmax-scalar-u1.c',
                  TOOLS/'ziglang/zig',TOOLS/'qemu-aarch64-static',TOOLS/'qemu-riscv64-static',
                  neon_header,rvv_header,
                  PKG/'proof/cex/replay.c',PKG/'proof/cex/replay.py',RULE/'rvv_ptr_lower.py',RULE/'config.json']:
            status['pins'][str(p)]=sha(p)
        def build(item):
            side,source=item; arm=side.startswith('A'); exe=rd/(side+'.elf')
            cmd=[TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl' if arm else 'riscv64-linux-musl']
            if not arm: cmd+=['-mcpu=generic_rv64+m+a+f+d+c+v+zvfh']
            if side=='A_lowered': cmd+=['-DQCP_XC_ALIASCHECK']
            if side in ('A_full','Bfix','Bfix_lowered'): cmd+=['-DFIXED_REGRESSION']
            cmd+=['-O2','-static','-ffp-contract=off','-ffunction-sections','-fdata-sections','-Wl,--gc-sections',
                  '-I'+str(XNN),'-I'+str(XNN/'src'),'-I'+str(RULE/'stub-include'),
                  '-DKERNEL_FILE="'+str(source)+'"','-DKERNEL_ENTRY='+('test_neon' if arm else 'test_rvv'),
                  PKG/'proof/cex/replay.c',XNN/'src/microparams-init.c','-lm','-o',exe]
            run('compile-'+side,cmd)
            return side,exe
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            binaries=dict(pool.map(build,sources.items()))
        aout=run('A', [TOOLS/'qemu-aarch64-static',binaries['A']])
        lowered_a=run('A-lowered', [TOOLS/'qemu-aarch64-static',binaries['A_lowered']])
        assert aout==lowered_a, 'NEON tool-lowered output mismatch'
        witness='witness n=2 readable=9 a=0,0 b=0,0 out=0,0 gold=0,0'
        assert witness in aout
        witness_params='params 0 az=1 bz=0 ma=1048576 mb=1048576 shift=20 bias=-524288 oz=0 lo=0 hi=255'
        assert witness_params in aout
        status['neon_original_equals_lowered_aliascheck']=True
        alines=[l for l in aout.splitlines() if l.startswith('case ')]
        assert len(alines)==60 and all(' bad=0 ' in l for l in alines), 'A differs from original scalar reference'
        afull=run('A-full',[TOOLS/'qemu-aarch64-static',binaries['A_full']])
        fullcases=[l for l in afull.splitlines() if l.startswith('case ')]
        assert len(fullcases)==180 and all(' bad=0 ' in l for l in fullcases)
        outputs=[]
        for vlen in (128,256,512):
            for tail in (False,True):
                cpu=f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0'+(',rvv_ta_all_1s=true,rvv_ma_all_1s=true' if tail else '')
                originals=run(f'Bopt-{vlen}-tail{int(tail)}',[TOOLS/'qemu-riscv64-static','-cpu',cpu,binaries['Bopt']])
                lowered=run(f'Bopt-lowered-{vlen}-tail{int(tail)}',[TOOLS/'qemu-riscv64-static','-cpu',cpu,binaries['Bopt_lowered']])
                assert originals==lowered, 'rule-lowered output mismatch'
                assert 'witness n=2 readable=9 a=0,0 b=0,0 out=255,255 gold=0,0' in originals
                fixed=run(f'Bfix-{vlen}-tail{int(tail)}',[TOOLS/'qemu-riscv64-static','-cpu',cpu,binaries['Bfix']])
                fixedlow=run(f'Bfix-lowered-{vlen}-tail{int(tail)}',[TOOLS/'qemu-riscv64-static','-cpu',cpu,binaries['Bfix_lowered']])
                assert fixed==afull==fixedlow, 'V-003/A or V-003/lowering regression mismatch'
                assert witness in fixed and witness_params in fixed
                lines=originals.splitlines()
                assert any('case 0 n=2 bad=2 first=0 got=255 gold=0 ' in l for l in lines)
                assert any('case 1 n=2 bad=2 first=0 got=255 gold=0 ' in l for l in lines)
                assert any('case 2 n=2 bad=2 first=0 got=254 gold=255 ' in l for l in lines)
                outputs.append({'vlen':vlen,'tail_all_ones':tail,'original_equals_lowered':True,
                                'counterexample_negative_equal':True,'counterexample_negative_fallback':True,
                                'counterexample_positive_truncation':True,'fixed_equals_A':True,
                                'fixed_original_equals_lowered':True})
        status['spec_witness']={'n':2,'readable':9,'a':[0,0],'b':[0,0],'out':[0,0],
           'Az':1,'Bz':0,'Ma':1048576,'Mb':1048576,'Sh':20,'Bias':-524288,'Oz':0,'Lo':0,'Hi':255}
        status['results']=outputs; status['replay_passed']=True; rc=3
    except Exception as e:
        status['error']=str(e); print(e,file=sys.stderr)
    finally:
        status['rc']=rc; status['seconds']=time.time()-status['started']
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    # Partial task success must not be mistaken for complete proof-gate success.
    return rc
if __name__=='__main__': sys.exit(main())
