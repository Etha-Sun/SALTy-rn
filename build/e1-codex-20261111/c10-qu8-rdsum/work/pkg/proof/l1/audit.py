import hashlib,json,re,subprocess,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[2];WORK=PKG.parent;REPO=WORK.parents[3];XNN=REPO/'benchmark/XNNPACK';OUT=WORK/'runs/l1-v16'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a=(PKG/'impl/qu8-rdsum.A-neon.c').read_text();b=(XNN/'src/qu8-rdsum/gen/qu8-rdsum-7p7x-neon-u32.c').read_text()
a=a[a.index('{',a.index('void test_neon(')):];b=b[b.index('{',b.index('void xnn_qu8_rdsum')):]
assert a==b
records=[]
for f,lo,hi in [('src/operators/reduce-nd.c',153,230),('src/operators/reduce-nd.c',283,346),('src/operators/reduce-nd.c',355,383),('src/operator-run.c',1476,1501),('src/configs/reduce-config.c',565,587),('test/rdsum.cc',94,108),('src/microparams-init.c',1160,1194)]:
 s=(XNN/f).read_text().splitlines();records.append(dict(path=f,sha256=sha(XNN/f),lines=[lo,hi],excerpt='\n'.join(f'{i}: {s[i-1]}' for i in range(lo,hi+1))))
cmd=['gcc','-O2','-ffp-contract=off','-I'+str(XNN),'-I'+str(PKG/'tools/rvv_ptr_lower/stub-include'),str(PKG/'proof/l1/check_normalization.c'),str(XNN/'src/normalization.c'),'-o',str(OUT/'check-normalization')]
r=subprocess.run(cmd,capture_output=True,text=True,timeout=60);assert r.returncode==0,r.stderr
r2=subprocess.run([str(OUT/'check-normalization')],capture_output=True,text=True,timeout=30);assert r2.returncode==0
j=dict(kind='source-path audit plus actual normalization execution; not full operator execution',a_body_identical_to_xnn_u32=True,body_bytes=len(a.encode()),normalization_source_sha256=sha(XNN/'src/normalization.c'),commands=[dict(command=cmd,rc=r.returncode),dict(command=[str(OUT/'check-normalization')],rc=r2.returncode,stdout=r2.stdout)],sources=records)
(OUT/'status.json').write_text(json.dumps(j,indent=2)+'\n');print('body bytes',len(a.encode()),r2.stdout.strip())
