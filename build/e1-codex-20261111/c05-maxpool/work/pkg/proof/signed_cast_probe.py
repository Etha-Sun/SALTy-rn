"""Replay the QCP-017 blocker without altering either kernel.
An observed frontend rejection is diagnostic evidence, never a kernel proof.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,time

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--run-dir',type=Path,required=True);a.add_argument('--jobs',type=int,default=32)
    args=a.parse_args();assert args.jobs==32
    pkg=Path(__file__).resolve().parents[1];rd=args.run_dir.resolve()
    assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    p=__import__('paths').ledger(pkg)['pinned_tools']
    for v in p.values():assert hashlib.sha256(Path(v['path']).read_bytes()).hexdigest()==v['sha256']
    source=pkg/'proof/qcp-regression/C031_signed_cast.c';(rd/'goals').mkdir()
    cmd=[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--','qcp',
         '--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
         '--input-file='+str(source),'--coq-output-dir='+str(rd/'goals'),
         '--coq-logic-path=SignedCastProbe']
    t=time.monotonic()
    with (rd/'qcp.stdout').open('w')as out,(rd/'qcp.stderr').open('w')as err:
        try:r=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120);rc=r.returncode
        except subprocess.TimeoutExpired:rc=124
    log=(rd/'qcp.stderr').read_text()
    observed=rc==1 and 'Constant size is too large' in log and '0x010000000000000000' in log
    s=dict(scope='QCP017_existing_approved_A_fixed_cast_diagnostic_only',partial=True,
           whole_kernel_verified=False,jobs=32,argv=cmd,cwd=str(rd),returncode=rc,
           timeout_seconds=120,seconds=time.monotonic()-t,blocker_reproduced=observed,
           source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),standalone_exit_code=3 if observed else 1)
    (rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
    print(json.dumps(s));return s['standalone_exit_code']
if __name__=='__main__':raise SystemExit(main())
