#!/usr/bin/env python3
"""R52 acceptance: fresh runs, finite processes, 32 configured workers; no intrinsic contracts."""
import argparse, concurrent.futures, hashlib, json, os, re, resource, subprocess, sys, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import rvv_ptr_lower as L
W=HERE.parent
REPO=L.REPO
E1=REPO/'build/e1-codex-20261111'
LIB=REPO/'build/e2e3-workers-20261106/w31-intr-neon/work/lib/neon'
ZIG=REPO/'research/sol-pipeline-comparison-20261030/tools/ziglang/zig'
QEMU=ZIG.parent.parent/'qemu-aarch64-static'

def cap(): resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))

def run(cmd,d,tag,timeout=240):
    d.mkdir(parents=True,exist_ok=True)
    t=time.monotonic()
    try:
        p=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,timeout=timeout,env=L.clang_env(),preexec_fn=cap)
        rc,out=p.returncode,p.stdout+p.stderr
    except subprocess.TimeoutExpired as ex:
        rc,out=124,str(ex)
    rec={'command':list(map(str,cmd)),'rc':rc,'seconds':time.monotonic()-t,'timeout':timeout,'memory_gib':16}
    (d/(tag+'.log')).write_text(out)
    (d/(tag+'.status.json')).write_text(json.dumps(rec,indent=2)+'\n')
    return rc,out

def lower(tool,src,d,isa,xc=False,pre=False):
    cmd=[sys.executable,'-I',tool/'rvv_ptr_lower.py',src,'--isa',isa,'--out-dir',d]
    if xc: cmd+=['--config',tool/'config-neon-xc.json']
    if pre:cmd+=['--preprocessed']
    return run(cmd,d,'lower')

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def norm(p):
    b=p.read_bytes().replace(b'rvv_ptr_lower 1.18.0',b'rvv_ptr_lower 1.19.0')
    return b

def regression(out,jobs):
    baseline=REPO/'tools/rvv_ptr_lower'
    inputs=[]
    for isa in ('rvv','neon'):
        inputs += [(isa+'/'+p.stem,p,isa,False,False) for p in sorted((W/'regress'/ (isa+'-src')).glob('*.c'))]
    for side,isa,xc in [('A-neon','neon',True),('Bopt-rvv','rvv',False)]:
        inputs += [('e1/'+p.parents[2].name+'/'+p.stem,p,isa,xc,False) for p in sorted(E1.glob('c*/work/impl/*.'+side+'.c'))]
    # Existing formal preprocessed paths for both newly supported consumers.
    inputs += [('e1/c11-preprocessed',E1/'c11-x32-transposec/work/dev/neon-shim/unit.i','neon',True,True)]
    def one(item):
        key,src,isa,xc,pre=item
        old,new=out/'old'/key,out/'new'/key
        a,_=lower(baseline,src,old,isa,xc,pre);b,_=lower(HERE,src,new,isa,xc,pre)
        files=lambda d:{p.relative_to(d):p for p in d.rglob('*') if p.is_file() and not p.name.startswith('lower.')}
        x,y=files(old),files(new)
        differences=[str(r) for r in sorted(set(x)|set(y)) if r not in x or r not in y or norm(x[r])!=norm(y[r])]
        changed=bool(differences or a!=b)
        allowed= any(n in key for n in ('x32-transposec.A-neon','x32-packw-gemm-goi.A-neon','c11-preprocessed'))
        ok=a in (0,1) and b in (0,1) and ((not changed) or (allowed and b==0))
        return {'key':key,'input':str(src),'input_sha256':digest(src),'old_rc':a,'new_rc':b,'changed':changed,'allowed_r52':allowed,'pass':ok,'different_files':differences}
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex: result=list(ex.map(one,inputs))
    (out/'comparison.json').write_text(json.dumps(result,indent=2)+'\n')
    return {'pass':all(x['pass'] for x in result),'inputs':len(result),'identical':sum(not x['changed'] for x in result),'changed':[x['key'] for x in result if x['changed']],'errors':[x['key'] for x in result if not x['pass']]}

def differential(out,jobs):
    sources=[E1/'c11-x32-transposec/work/impl/x32-transposec.A-neon.c',E1/'c17-x32-packw/work/impl/x32-packw-gemm-goi.A-neon.c']
    result=[]
    for i,src in enumerate(sources):
        d=out/('c11' if i==0 else 'c17')
        rc,_=lower(HERE,src,d,'neon',True)
        if rc:return {'pass':False,'lower_rc':rc,'source':str(src)}
        new=d/(src.stem+'.normalized.c')
        prelude=r'''#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include <arm_neon.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#define test_neon original
#include "ORIGINAL"
#undef test_neon
#include "qcp_neon_ptr_ops.h"
#define test_neon lowered
#include "LOWERED"
#undef test_neon
static uint32_t input[2048], bias[512], a[4096], b[4096];
static int count;
static void reset(void) {
 for (int j=0;j<2048;j++) input[j]=0x7a312f93u*(j+1u) + (unsigned)count;
 for (int j=0;j<512;j++) bias[j]=0x817234u*(j+5u);
 for (int j=0;j<4096;j++) a[j]=b[j]=0xd3a592e7u+(unsigned)j;
}
static int compare(void) {
 for (int j=0;j<4096;j++) if(a[j]!=b[j]) { printf("FAIL %d %d %08x %08x\n",count,j,a[j],b[j]);return 1; }
 count++; return 0;
}
'''.replace('ORIGINAL',str(src)).replace('LOWERED',str(new))
        if i==0:
            main=r'''int main(void) {
 for(size_t w=0;w<=13;w++) for(size_t h=0;h<=13;h++) for(size_t gap=0;gap<3;gap++) {
  reset(); size_t is=(w+2+gap)*4, os=(h+2+gap)*4;
  original(input,a,is,os,w,h); lowered(input,b,is,os,w,h);
  if(compare()) return 1;
 }
 printf("OK %d\n",count); return count!=588;
}
'''
            expected='OK 588\n'
        else:
            main=r'''int main(void) {
 for(size_t g=1;g<=3;g++) for(size_t nc=1;nc<=9;nc++) for(size_t kc=1;kc<=9;kc++)
 for(size_t eb=0;eb<4;eb++) for(int withbias=0;withbias<2;withbias++) {
  reset(); const uint32_t *bp=withbias ? bias : NULL;
  original(g,nc,kc,2,1,1,input,bp,NULL,a,eb*4,NULL);
  lowered(g,nc,kc,2,1,1,input,bp,NULL,b,eb*4,NULL);
  if(compare())return 1;
 }
 printf("OK %d\n",count);return count!=1944;
}
'''
            expected='OK 1944\n'
        harness=d/'difftest.c';harness.write_text(prelude+main)
        # Verify the actual generated header is included, and its operations are not redefined.
        assert '#include "qcp_neon_ptr_ops.h"' in harness.read_text()
        assert '#define qcpo_' not in harness.read_text() and '#define qcp_copy_' not in harness.read_text()
        for opt in ('-O0','-O2'):
            binary=d/('test'+opt+'.elf')
            cc=[ZIG,'cc','-target','aarch64-linux-musl',opt,'-static','-ffp-contract=off','-DQCP_XC_ALIASCHECK',
                '-I'+str(d),'-I'+str(REPO/'benchmark/XNNPACK'),'-I'+str(REPO/'benchmark/XNNPACK/src'),harness,'-lm','-o',binary]
            rc,txt=run(cc,d,'compile'+opt,300)
            if not rc:rc,txt=run([QEMU,binary],d,'qemu'+opt,120)
            result.append({'source':str(src),'source_sha256':digest(src),'opt':opt,'pass':rc==0 and txt==expected,'rc':rc,'stdout':txt[-300:]})
    (out/'differential.json').write_text(json.dumps(result,indent=2)+'\n')
    return {'pass':all(r['pass'] for r in result),'runs':result}

def fixtures(out,jobs):
    import rule_tests as RT
    # Only the three old R48 memory-experiment cases are excluded. The safe
    # R48 loop case and all other legacy cases run, each in an isolated process.
    selected=[i for i,c in enumerate(RT.CASES) if not
              (c[0].startswith("R48 positive") and "conditions with" not in c[0])]
    def one(i):
        name=RT.CASES[i][0];d=out/str(i)
        rc,txt=run([sys.executable,'-u','-I',HERE/'run_fixture_v119.py',str(i),str(d/'cases')],d,'rules',1200)
        m=re.search(r'(\d+)/(\d+) cases as expected',txt)
        return {'index':i,'name':name,'rc':rc,'pass':rc==0 and bool(m) and m[1]==m[2]=="1", 'count':int(m[2]) if m else 0,'failures':[x for x in txt.splitlines() if x.startswith('FAIL')]}
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:res=list(ex.map(one,selected))
    (out/'fixtures.json').write_text(json.dumps(res,indent=2)+'\n')
    return {'pass':all(r['pass'] for r in res),'cases':sum(r['count'] for r in res),'errors':[r for r in res if not r['pass']],'omitted':'three historical R48 memory-experiment positives'}

MUTATIONS=[
 ('disabled', 'if cfg.get("enable_r52", True):','if False:', 'R52 positive preprocessed'),
 ('no index 1','int(idx["value"]) not in (0, 1)','int(idx["value"]) not in (0,)', 'R52 positive preprocessed'),
 ('no macro arguments','elif low.argtoken(loc):','elif False:', 'R52 positive native'),
 ('swap get component','*(d) = (s)->val[k]','*(d) = (s)->val[1-(k)]', 'R52 positive native'),
 ('swap set component','(d)->val[k] = *(s)','(d)->val[1-(k)] = *(s)', 'R52 positive native'),
 ('duplicate set lane','(d)->val[k] = *(s)','(d)->val[0] = *(s)', 'R52 positive native'),
 ('drop get provider','if "get" in tupleops:\n        out.append(\'#define','if False:\n        out.append(\'#define', 'R52 positive native'),
 ('partial spec lost','" /*@ where(partial) */;" if not cands','";" if not cands', 'R52 positive preprocessed'),
 ('allow escape','raise Reject("R52", "tuple escapes, is used whole, or is assigned outside vld2_lane_u32", n)','pass', 'R52 rejected 03'),
 ('ignore switch','if cfg.get("enable_r52", True):','if True:', 'R52 control'),
 ('drop set emission','before += [f"uint32x2_t {tmp} = {newrhs.strip()};",','before += [f"uint32x2_t {tmp} = {newrhs.strip()};",', 'R52 positive preprocessed'),
]
# The last mutation specifically changes the generated index while preserving valid C.
MUTATIONS[-1]=('wrong emitted component','&{tmp}, {p[3]})','&{tmp}, {1-p[3]})','R52 positive native')

def mutations(out,jobs):
    src=(HERE/'rvv_ptr_lower.py').read_text()
    def one(item):
        i,(name,old,new,fixture)=item; d=out/str(i); tool=d/'tool'
        import shutil
        shutil.copytree(HERE,tool,ignore=shutil.ignore_patterns('__pycache__'))
        # Macro-argument handling has other rules too; restrict its mutation to R52.
        start=src.index('def r52(');end=src.index('\ndef r44(',start)
        part=src[start:end] if name=='no macro arguments' else src
        assert part.count(old)==1,(name,part.count(old))
        edited=part.replace(old,new)
        body=src[:start]+edited+src[end:] if name=='no macro arguments' else edited
        (tool/'rvv_ptr_lower.py').write_text(body)
        rc,txt=run([sys.executable,'-u','-I',tool/'rule_tests.py','--only',fixture,'--out',d/'cases'],d,'mutation',1500)
        complete=bool(re.search(r'\d+/\d+ cases as expected',txt))
        failed=[line for line in txt.splitlines() if line.startswith('FAIL')]
        return {'name':name,'fixture':fixture,'rc':rc,'complete':complete,'pass':rc==1 and complete and bool(failed),'failures':failed}
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:res=list(ex.map(one,enumerate(MUTATIONS)))
    (out/'mutations.json').write_text(json.dumps(res,indent=2)+'\n')
    return {'pass':all(r['pass'] for r in res),'count':len(res),'results':res}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--only',choices=['regression','fixtures','mutations','differential'],action='append')
    a=ap.parse_args();assert a.jobs==32,'new batch runs must configure 32 workers'
    out=a.run_dir.resolve();assert not out.exists() or not any(out.iterdir()),'use an empty run directory'
    out.mkdir(parents=True,exist_ok=True)
    status={'command':sys.argv,'jobs':a.jobs,'pass':False,'rc':1,'partial':bool(a.only),'steps':{},'pins':{}}
    for f in [HERE/'rvv_ptr_lower.py',REPO/'tools/rvv_ptr_lower/rvv_ptr_lower.py',LIB/'neon_contracts.h',LIB/'neon_types.h',LIB/'difftest/tuple_helpers.h',ZIG,QEMU]:
        status['pins'][str(f)]=digest(f)
    stages={'regression':regression,'fixtures':fixtures,'mutations':mutations,'differential':differential}
    def save():(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    save()
    for name,func in stages.items():
        if a.only and name not in a.only:continue
        print('START',name,flush=True);d=out/name;d.mkdir()
        try:res=func(d,a.jobs)
        except Exception as ex:res={'pass':False,'error':repr(ex)}
        status['steps'][name]=res;save();print('END',name,res['pass'],flush=True)
    status['pass']=not a.only and len(status['steps'])==4 and all(s['pass'] for s in status['steps'].values())
    status['rc']=0 if status['pass'] else 1;save()
    return status['rc']
if __name__=='__main__':sys.exit(main())
