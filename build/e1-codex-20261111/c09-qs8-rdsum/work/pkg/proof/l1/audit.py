#!/usr/bin/env python3
import argparse,hashlib,json,subprocess,time
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from environment import repo_root
P=Path(__file__).resolve().parents[2];R=repo_root(P);X=R/'benchmark/XNNPACK'
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
A=(P/'impl/qs8-rdsum.A-neon.c').read_text();A=A[A.index('{',A.index('void test_neon(')):]
f='src/qs8-rdsum/gen/qs8-rdsum-7p7x-minmax-fp32-neon-u16.c';B=(X/f).read_text();B=B[B.index('{',B.index('void xnn_qs8_rdsum')):];assert A==B
cmd=['gcc','-O2','-ffp-contract=off','-I'+str(X),'-I'+str(R/'tools/rvv_ptr_lower/stub-include'),str(P/'proof/l1/check_normalization.c'),str(X/'src/normalization.c'),'-o',str(D/'normalization')]
records=[]
for label,c in [('compile',cmd),('normalization',[str(D/'normalization')])]:
 t=time.monotonic();r=subprocess.run(c,capture_output=True,text=True,timeout=60);(D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=c,rc=r.returncode,stdout=r.stdout,seconds=time.monotonic()-t));assert r.returncode==0,r.stderr
sources=[]
for f,lo,hi in [('src/operators/reduce-nd.c',153,230),('src/operators/reduce-nd.c',284,345),('src/operators/reduce-nd.c',355,383),('src/operator-run.c',1477,1507),('src/configs/reduce-config.c',448,483),('src/configs/reduce-config.c',550,564)]:
 lines=(X/f).read_text().splitlines();sources.append(dict(path=f,sha256=sha(X/f),excerpt='\n'.join(f'{i}: {lines[i-1]}' for i in range(lo,hi+1))))
(D/'status.json').write_text(json.dumps(dict(kind='Source path and actual shape-normalization execution, not a full operator execution',jobs=args.jobs,passed=True,original_A_body_identical_to_XNN_neon_u16=True,body_bytes=len(A),default_dispatch_is_neon_u32_not_frozen_u16=True,records=records,sources=sources),indent=2)+'\n')
print(records[-1]['stdout'].strip());print('Frozen A body == XNNPACK NEON u16:',len(A),'bytes')
