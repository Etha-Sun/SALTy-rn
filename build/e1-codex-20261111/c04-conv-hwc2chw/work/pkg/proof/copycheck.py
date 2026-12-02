"""Execute the rule-generated NEON copy macro; never redefine the helper."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,os,re,subprocess,time
PKG=Path(__file__).resolve().parents[1]
from paths import ROOT, external
TOOLS=ROOT/'research/sol-pipeline-comparison-20261030/tools'

def run(run_dir,header_dir,jobs=32):
    assert jobs==32
    rd=Path(run_dir).resolve();rd.mkdir(exist_ok=False)
    hd=Path(header_dir).resolve();header=hd/'qcp_neon_ptr_ops.h'
    source=PKG/'difftest/copy.c';text=source.read_text()
    assert '#include "qcp_neon_ptr_ops.h"' in text
    assert 'qcp_copy_float32x4_t(&dst,&src)' in text and text.count('qcp_copy_float32x4_t')==1
    assert not re.search(r'#\s*define\s+qcp_copy_',text)
    assert '#define qcp_copy_float32x4_t' in header.read_text()
    records=[]
    def cmd(args,label,seconds=180,env=None):
        c=['/usr/bin/prlimit','--as=17179869184','--core=0:0','--','/usr/bin/timeout',str(seconds),*map(str,args)]
        t=time.monotonic();p=subprocess.run(c,cwd=rd,capture_output=True,text=True,timeout=seconds+20,env=env)
        (rd/(label+'.stdout')).write_text(p.stdout);(rd/(label+'.stderr')).write_text(p.stderr)
        rec=dict(argv=c,cwd=str(rd),rc=p.returncode,seconds=round(time.monotonic()-t,3))
        assert p.returncode==0,label+': '+p.stderr[-800:]
        return rec,p.stdout
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    def build(opt):
        exe=rd/(opt+'.elf')
        rec,_=cmd([TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl','-'+opt,
            '-static','-ffp-contract=off','-fno-fast-math','-DQCP_XC_ALIASCHECK',
            '-I',hd,source,'-o',exe],'build-'+opt,env=env)
        return opt,exe,rec
    with ThreadPoolExecutor(max_workers=jobs) as pool:built=list(pool.map(build,['O0','O2']))
    records.extend(rec for _,_,rec in built)
    configs=[(o,e,q) for o,e,_ in built for q in ['q7','q11']]
    def execute(item):
        o,e,q=item;qemu=TOOLS/('qemu-aarch64-static' if q=='q7' else 'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64')
        rec,out=cmd([qemu,e],q+'-'+o,60);return rec,out
    with ThreadPoolExecutor(max_workers=jobs) as pool:ran=list(pool.map(execute,configs))
    records.extend(rec for rec,_ in ran)
    assert len({out for _,out in ran})==1
    rng=0x004c04e1;h=1469598103934665603
    for _ in range(4096):
        for j in range(4):
            rng ^= (rng<<13)&0xffffffff;rng ^= rng>>17;rng ^= (rng<<5)&0xffffffff
            rng &= 0xffffffff;h=((h^rng)*1099511628211)&0xffffffffffffffff
    expected='COPY_OK 4096 %016x\n'%h
    assert all(out==expected for _,out in ran)
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    result=dict(passed=True,jobs=jobs,scope='generated copy body differential; no whole kernel proof',
        configurations=4,cases_each=4096,output=expected,header=str(header),header_sha256=sha(header),
        harness_sha256=sha(source),commands=records,helper_redefined=False)
    (rd/'status.json').write_text(json.dumps(result,indent=2)+'\n');return result
