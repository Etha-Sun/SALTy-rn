#!/usr/bin/env python3
"""Generate the full Bopt_fixed kernel VC interfaces at all requested VLENs.
Generation and proof status are separate. Nonempty goals are mandatory for
generation success; no generated/admitted stub is given proof credit.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

import gen_rvv
PKG=gen_rvv.PKG


def run(rd,jobs=32,timeout=1800,vlens=(128,256,512),stack_bytes=None,source_file=None):
    rd=Path(rd).resolve();rd.mkdir(parents=True,exist_ok=False)
    strategy_dir=rd/'strategies';strategy_dir.mkdir()
    for src in (PKG/'proof/strategies').iterdir():
        if src.suffix in ('.h','.strategies'):shutil.copy2(src,strategy_dir/src.name)
    def one(v):
        out=rd/f'v{v}';source=gen_rvv.generate(v,out,strategy_dir,source_file=source_file)
        limits=['prlimit','--as=34359738368']
        if stack_bytes is not None:limits.append('--stack='+str(stack_bytes))
        cmd=[*limits,str(gen_rvv.ROOT/'.local/qcp/env-exec.sh'),
             'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
             '--input-file='+str(source),'--coq-output-dir='+str(out/'qcp'),
             '--coq-logic-path=C17Rvv'+str(v),'-slp',str(strategy_dir),'C17Packw']
        record=dict(argv=cmd,vlen=v,timeout_seconds=timeout,memory_limit_bytes=32<<30,
                    input_kind='provided-source'if source_file is not None else'approved-fixed',
                    source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                    partial=True,whole_kernel_proved=False,stack_bytes=stack_bytes)
        (out/'status.json').write_text(json.dumps(record,indent=2)+'\n')
        start=time.monotonic()
        with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
            p=subprocess.Popen(cmd,stdout=stdout,stderr=stderr,start_new_session=True)
            peak_rss=peak_vm=0
            with (out/'resources.jsonl').open('w',buffering=1) as monitor:
                while p.poll() is None and time.monotonic()-start<timeout:
                    todo=[p.pid];seen=set();rss=vm=0
                    while todo:
                        pid=todo.pop()
                        if pid in seen:continue
                        seen.add(pid)
                        try:
                            st=Path(f'/proc/{pid}/status').read_text()
                            r=re.search(r'^VmRSS:\s*(\d+)',st,re.M);vms=re.search(r'^VmSize:\s*(\d+)',st,re.M)
                            rss+=int(r[1]) if r else 0;vm+=int(vms[1]) if vms else 0
                            todo.extend(map(int,Path(f'/proc/{pid}/task/{pid}/children').read_text().split()))
                        except (FileNotFoundError,ProcessLookupError,PermissionError):pass
                    peak_rss=max(peak_rss,rss);peak_vm=max(peak_vm,vm)
                    monitor.write(json.dumps(dict(seconds=round(time.monotonic()-start,3),rss_kib=rss,vmsize_kib=vm,pids=sorted(seen)))+'\n')
                    time.sleep(2)
            if p.poll() is None:
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                p.wait();record.update(rc=124,timed_out=True)
            else:record.update(rc=p.returncode,timed_out=False)
            record.update(sampled_peak_rss_kib=peak_rss,sampled_peak_vmsize_kib=peak_vm)
        record['seconds']=round(time.monotonic()-start,3)
        goal=out/'qcp/kernel_goal.v'
        record['goals_generated']=False
        if record['rc']==0:
            assert goal.exists(),'successful QCP command without goal file'
            text=goal.read_text()
            names=re.findall(r'^Definition (test_rvv_\w+)\s*:',text,re.M)
            assert names,'zero-VC output is not kernel verification'
            assert 'pw_program' in text,'missing full post-state in generated goal'
            record.update(goals_generated=True,vc_interface_fields=len(re.findall(r'^Axiom proof_of_test_rvv_\w+\s*:',text,re.M)),vc_count=len(names),goal_sha256=hashlib.sha256(goal.read_bytes()).hexdigest())
        (out/'status.json').write_text(json.dumps(record,indent=2)+'\n')
        print('QCP',v,record['rc'],record.get('vc_count'),record['seconds'],flush=True)
        return record
    with ThreadPoolExecutor(max_workers=jobs) as pool:records=list(pool.map(one,vlens))
    report=dict(jobs=jobs,partial=True,whole_kernel_proved=False,units=records)
    (rd/'status.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__=='__main__':
    result=run(sys.argv[1],jobs=32)
    sys.exit(3 if all(x['goals_generated'] for x in result['units']) else 1)
