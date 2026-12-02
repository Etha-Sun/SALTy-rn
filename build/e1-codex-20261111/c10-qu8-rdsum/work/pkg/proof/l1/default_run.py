from pathlib import Path
import os,resource,subprocess,json,hashlib,time
P=Path(__file__).resolve().parents[2];R=P.parents[4];D=P.parent/'runs/l1-default-v16-01';D.mkdir(exist_ok=False);T=R/'research/sol-pipeline-comparison-20261030/tools';os.environ['ZIG_GLOBAL_CACHE_DIR']=str(D/'zig-global');os.environ['ZIG_LOCAL_CACHE_DIR']=str(D/'zig-local')
records=[]
def run(cmd):
 t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(96*1024**3,96*1024**3))
 r=subprocess.run(cmd,capture_output=True,text=True,timeout=240,preexec_fn=limit);records.append(dict(command=cmd,rc=r.returncode,seconds=time.time()-t,stdout=r.stdout,stderr=r.stderr));return r
cmd=[str(T/'ziglang/zig'),'cc','-target','aarch64-linux-musl','-O2','-static','-ffp-contract=off','-I'+str(R/'benchmark/XNNPACK'),'-I'+str(P/'tools/rvv_ptr_lower/stub-include'),str(P/'proof/l1/default_driver.c'),'-o',str(D/'default-u16')];r=run(cmd);assert r.returncode==0,r.stderr
for rows,want in [(8,1),(2147483648,0)]:
 r=run([str(T/'qemu-aarch64-static'),str(D/'default-u16'),str(rows)]);assert r.returncode==0,r.stderr;assert json.loads(r.stdout)['first']==want
(D/'status.json').write_text(json.dumps(dict(kind='actual AArch64 default ukernel; not full operator execution',commands=records,source_sha256=hashlib.sha256((R/'benchmark/XNNPACK/src/qu8-rdsum/gen/qu8-rdsum-7p7x-neon-u16.c').read_bytes()).hexdigest(),pass_test=True),indent=2)+'\n');print([(x['rc'],x['stdout'].strip()) for x in records])
