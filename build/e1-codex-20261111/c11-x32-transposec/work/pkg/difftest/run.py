#!/usr/bin/env python3
"""Rebuild original A/Bopt and tool-lowered Bopt, run QEMU, retain exact commands.

This is a differential-test gate, not the final kernel proof/check.py.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK/'proof/lib'))
from runtime import toolchain_root
ROOT = toolchain_root()
TOOLS = ROOT/'research/sol-pipeline-comparison-20261030/tools'
ZIG = TOOLS/'ziglang/zig'
QEMU_A = TOOLS/'qemu-aarch64-static'
QEMU_R = TOOLS/'qemu-riscv64-static'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', required=True, type=int)
    ap.add_argument('--run-dir', required=True, type=Path)
    ap.add_argument('--lowered-dir', required=True, type=Path)
    ap.add_argument('--neon-lowered-dir', type=Path)
    ap.add_argument('--neon-only', action='store_true', help='development subset; successful exit is 3')
    args = ap.parse_args()
    assert args.jobs == 32
    d = args.run_dir.resolve()
    assert not d.exists() or not any(d.iterdir()), 'run directory must be empty'
    d.mkdir(parents=True, exist_ok=True)
    lower = args.lowered_dir.resolve()
    status = dict(command=sys.argv, scope='QEMU finite differential tests only; not an equivalence proof',
                  jobs=args.jobs, started=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  files={str(p): sha(p) for p in [ZIG, QEMU_A, QEMU_R, WORK/'difftest/kernel.c',
                         *sorted((WORK/'impl').glob('*.c')), lower/'qcp_rvv_ptr_ops.h',
                         lower/'x32-transposec.Bopt-rvv.lowered.c']}, cases=[], rc=1)
    if args.neon_lowered_dir:
        for p in [args.neon_lowered_dir/'qcp_neon_ptr_ops.h', args.neon_lowered_dir/'x32-transposec.A-neon.normalized.c']:
            status['files'][str(p.resolve())]=sha(p)
    # Persist incomplete state before work, so interruption never leaves a success.
    (d/'status.json').write_text(json.dumps(status, indent=2)+'\n')

    def one(isa, variant, opt):
        sub = d/f'{isa}-{variant}-{opt}'
        sub.mkdir()
        env = os.environ.copy()
        env['ZIG_LOCAL_CACHE_DIR'] = str(sub/'zig-cache')
        env['ZIG_GLOBAL_CACHE_DIR'] = str(sub/'zig-global')
        env['TMPDIR'] = str(sub/'tmp')
        (sub/'tmp').mkdir()
        events = []
        def run(cmd, tag, timeout=600):
            t = time.monotonic()
            bounded = ['prlimit', '--as=17179869184', '--', 'timeout', str(timeout), *map(str,cmd)]
            p = subprocess.run(bounded, cwd=WORK, env=env, capture_output=True, text=True)
            (sub/f'{tag}.out').write_text(p.stdout)
            (sub/f'{tag}.err').write_text(p.stderr)
            events.append(dict(command=bounded, rc=p.returncode, seconds=round(time.monotonic()-t,3),
                               stdout=str(sub/f'{tag}.out'), stderr=str(sub/f'{tag}.err')))
            if p.returncode:
                raise RuntimeError(f'{tag} rc={p.returncode}: {p.stderr[-1200:]}')
            return p.stdout
        rec = dict(isa=isa, variant=variant, opt=opt, events=events, pass_=False)
        try:
            arch = ['-target','aarch64-linux-musl','-DNEON'] if isa=='neon' else [
                '-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v+zvfh']
            target_lower = args.neon_lowered_dir.resolve() if isa=='neon' and args.neon_lowered_dir else lower
            defines = ['-DLOWERED', '-I'+str(target_lower)] if variant=='lowered' else []
            if isa=='neon' and variant=='lowered': defines+=['-DQCP_XC_ALIASCHECK']
            cmd = [ZIG,'cc',*arch,'-'+opt,'-static','-ffp-contract=off',*defines,
                   '-I'+str(WORK/'impl'),'-I'+str(WORK/'vendor/xnnpack'),
                   WORK/'difftest/kernel.c','-o',sub/'test.elf']
            run(cmd,'compile')
            outputs = {}
            for v in ([0] if isa=='neon' else [128,256,512]):
                cmd = [QEMU_A,sub/'test.elf'] if isa=='neon' else [QEMU_R,'-cpu',
                    f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',sub/'test.elf']
                out = run(cmd,f'vlen{v}',180)
                assert out.startswith('PASS cases=4388 digest='),out
                expected = 'a1234567' if isa=='neon' else '55ab21de'
                assert f'ZERO_WIDTH h=1 w=0 input0=a1234567 output0={expected}' in out,out
                outputs[str(v)] = out
            rec.update(outputs=outputs, pass_=True)
        except Exception as e:
            rec['error'] = str(e)
        print(f'{isa} {variant} {opt}: {"PASS" if rec["pass_"] else rec.get("error")}',flush=True)
        return rec

    variants = [('neon','original'),('rvv','original'),('rvv','lowered')]
    if args.neon_lowered_dir: variants.append(('neon','lowered'))
    if args.neon_only: variants=[v for v in variants if v[0]=='neon']
    configs = [(isa,var,opt) for isa,var in variants
               for opt in ['O0','O2']]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(one,*x) for x in configs]
        for f in as_completed(futures):
            status['cases'].append(f.result())
            (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    lines = {out.splitlines()[0] for rec in status['cases'] for out in rec.get('outputs',{}).values()}
    status['positive_outputs_identical'] = len(lines)==1
    status['rc'] = 0 if all(r['pass_'] for r in status['cases']) and len(lines)==1 else 1
    if args.neon_only and status['rc']==0: status['rc']=3
    status['partial']=args.neon_only
    status['finished'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    return status['rc']

if __name__=='__main__':
    raise SystemExit(main())
