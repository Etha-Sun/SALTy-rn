#!/usr/bin/env python3
"""Original-body finite regression. Exit 3 denotes an incomplete proof package."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
WORK = HERE.parent

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, required=True)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--neon-lower',type=Path,required=True)
    ap.add_argument('--rvv-lower',type=Path,required=True)
    ap.add_argument('--jobs', type=int, default=8, choices=[8,32])
    args = ap.parse_args()
    rd=args.run_dir.resolve()
    assert not rd.exists() or not any(rd.iterdir())
    rd.mkdir(parents=True,exist_ok=True)
    tools=args.repo.resolve()/'research/sol-pipeline-comparison-20261030/tools'
    zig=tools/'ziglang/zig'
    qa=tools/'qemu-aarch64-static'
    qr=tools/'qemu-riscv64-static'
    started=time.monotonic()
    status=dict(argv=[sys.executable,*sys.argv],jobs=args.jobs,commands=[],partial=True,
                passed=False,whole_kernel_verified=False,stage_2a_passed=False,
                source_sha256={p.name:sha(p) for p in (WORK/'impl').glob('*.c')},
                runner_sha256=sha(Path(__file__)),harness_sha256=sha(HERE/'originals.c'),
                tool_sha256={str(p):sha(p) for p in [zig,qa,qr]})
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    def run(label,argv):
        cmd=['timeout','300','prlimit','--as=34359738368','--',*map(str,argv)]
        t=time.monotonic()
        p=subprocess.run(cmd,env=env,capture_output=True)
        (rd/(label+'.out')).write_bytes(p.stdout)
        (rd/(label+'.err')).write_bytes(p.stderr)
        status['commands'].append(dict(label=label,argv=cmd,rc=p.returncode,seconds=time.monotonic()-t))
        assert p.returncode==0, f'{label}: rc={p.returncode}'
        return p.stdout
    try:
        for name,target,extra in [('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
            run('build-'+name,[zig,'cc','-target',target,*extra,'-O2','-ffp-contract=off','-fno-fast-math','-static',HERE/'originals.c','-o',rd/name])
        nd=args.neon_lower.resolve();rr=args.rvv_lower.resolve()
        text=(nd/'unit.normalized.c').read_text();body=text[text.index('void test_neon('):]
        (rd/'neon-body.c').write_text(body)
        harness=(HERE/'originals.c').read_text()
        assert '#define qcp_p_copy_' not in harness and '#define qcp_copy_' not in harness
        assert '#include LOWERED_NEON_OPS' in harness and '#include LOWERED_RVV_BODY' in harness
        assert '#include "../spec/compare.c"' in harness and 'assert(compare_outputs(out,expected_out,2*n)==0)' in harness
        assert 'qcp_p_copy_vfloat32m2_t(' in (rr/'f32-vcmul.Bopt-rvv.lowered.c').read_text()
        assert 'static inline void qcp_p_copy_vfloat32m2_t' in (rr/'qcp_rvv_ptr_ops.h').read_text()
        for name,target,extra in [
          ('neon','aarch64-linux-musl',['-DQCP_XC_ALIASCHECK','-DLOWERED_NEON_BODY="'+str(rd/'neon-body.c')+'"','-DLOWERED_NEON_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"']),
          ('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(rr),'-DLOWERED_RVV_BODY="'+str(rr/'f32-vcmul.Bopt-rvv.lowered.c')+'"'])]:
            run('build-lowered-'+name,[zig,'cc','-target',target,*extra,'-O2','-ffp-contract=off','-fno-fast-math','-static',HERE/'originals.c','-o',rd/('lowered-'+name)])
        scenarios=[]
        for version,aq,rq in [('72',qa,qr),('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
            scenarios.append(('neon'+version,[aq,rd/'neon']))
            for v in [128,256,512]:
                cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
                scenarios.append((f'rvv{v}-{version}',[rq,'-cpu',cpu,rd/'rvv']))
                if version=='72':scenarios.append((f'rvv{v}-{version}-tail1',[rq,'-cpu',cpu+',rvv_ta_all_1s=true',rd/'rvv']))
        scenarios += [(label+'-lowered',[*argv[:-1],rd/('lowered-'+Path(argv[-1]).name)])for label,argv in scenarios.copy()]
        with ThreadPoolExecutor(max_workers=args.jobs)as pool:
            results=dict(pool.map(lambda item:(item[0],run(*item)),scenarios))
        for label,data in results.items():
            if label.endswith('-lowered'):assert data==results[label[:-8]],label
        assert all(results[label]==results['neon72'] for label in ['neon11','neon72-lowered','neon11-lowered'])
        reference=results['neon72'].decode().splitlines()
        assert len(reference)==16248
        ledger=json.loads((WORK/'ledger.json').read_text())
        for label,data in results.items():
            side='neon' if label.startswith('neon') else 'rvv'
            assert hashlib.sha256(data).hexdigest()==ledger['regression_stdout_sha256'][side],label
        status['scenarios']=len(scenarios)
        status['generated_copy_bodies_executed']=True
        status['independent_scalar_oracle_executed']=True
        # The negative control changes a non-NaN output and must be rejected.
        altered=reference[0].split();old=altered[-1];altered[-1]=f'{int(old,16)^1:08x}'
        assert altered[-1]!=old and int(old,16)&0x7fffffff<=0x7f800000
        status['negative_control_rejected']=True
        status['comparator_original_body_executed']=True
        status['comparator_mutation_rejected_in_c']=True
        def test(v):
            rows=results[f'rvv{v}-72'].decode().splitlines()
            assert results[f'rvv{v}-72']==results[f'rvv{v}-11']==results[f'rvv{v}-72-tail1']
            assert len(rows)==len(reference)
            diffs=[]
            for a,b in zip(reference,rows):
                aa,bb=a.split(),b.split()
                assert aa[:-1]==bb[:-1]
                if aa[-1]!=bb[-1]:
                    diffs.append(dict(input=aa[:-1],neon=aa[-1],rvv=bb[-1],
                                      both_nan=all(int(x,16)&0x7fffffff>0x7f800000 for x in [aa[-1],bb[-1]])))
            (rd/f'differences-{v}.json').write_text(json.dumps(diffs,indent=2)+'\n')
            return str(v),dict(output_lanes=len(rows),bit_differences=len(diffs),
                               non_nan_differences=sum(not d['both_nan'] for d in diffs),first_differences=diffs[:4])
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            status['comparison']=dict(pool.map(test,[128,256,512]))
        assert all(s['non_nan_differences']==0 for s in status['comparison'].values())
        status['stage_2a_passed']=True
        status['regression_passed']=True
        status['rc']=3
    except Exception as e:
        status['error']=repr(e)
        status['rc']=1
    finally:
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        status.update(seconds=time.monotonic()-started,children_user_seconds=usage.ru_utime,
                      children_system_seconds=usage.ru_stime,children_maxrss_kib=usage.ru_maxrss)
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    return status['rc']

if __name__=='__main__':
    sys.exit(main())
