#!/usr/bin/env python3
"""R53 acceptance: fresh runs, finite processes, 32 configured workers; no intrinsic contracts."""
import argparse, concurrent.futures, hashlib, json, os, re, resource, subprocess, sys, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import rvv_ptr_lower as L
REPO=L.REPO
W=REPO/'build/e2e3-workers-20261106/w05-tool-v15/work'
E1=REPO/'build/e1-codex-20261111'
LIB=REPO/'build/e2e3-workers-20261106/w30-intr-x86/work/lib/common'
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
    b=p.read_bytes().replace(b'rvv_ptr_lower 1.20.0',b'rvv_ptr_lower 1.21.0')
    return b

def regression(out,jobs):
    baseline=W/'rvv_ptr_lower-v120'
    inputs=[]
    for isa in ('rvv','neon'):
        inputs += [(isa+'/'+p.stem,p,isa,False,False) for p in sorted((W/'regress'/ (isa+'-src')).glob('*.c'))]
    for side,isa,xc in [('A-neon','neon',True),('Bopt-rvv','rvv',False)]:
        inputs += [('e1/'+p.parents[2].name+'/'+p.stem,p,isa,xc,False) for p in sorted(E1.glob('c*/work/impl/*.'+side+'.c'))]
    # Existing formal preprocessed paths for both newly supported consumers.
    inputs += [('e1/c11-preprocessed',E1/'c11-x32-transposec/work/dev/neon-shim/unit.i','neon',True,True)]
    assert len(inputs)==114, 'regression inventory changed'
    def one(item):
        key,src,isa,xc,pre=item
        old,new=out/'old'/key,out/'new'/key
        a,_=lower(baseline,src,old,isa,xc,pre);b,_=lower(HERE,src,new,isa,xc,pre)
        files=lambda d:{p.relative_to(d):p for p in d.rglob('*') if p.is_file() and not p.name.startswith('lower.')}
        x,y=files(old),files(new)
        differences=[str(r) for r in sorted(set(x)|set(y)) if r not in x or r not in y or norm(x[r])!=norm(y[r])]
        changed=bool(differences or a!=b)
        allowed=bool(re.search(r'\bfloor\s*\(',src.read_text()))
        ok=a in (0,1) and b in (0,1) and ((not changed) or (allowed and b==0))
        return {'key':key,'input':str(src),'input_sha256':digest(src),'old_rc':a,'new_rc':b,'changed':changed,'allowed_r53':allowed,'pass':ok,'different_files':differences}
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex: result=list(ex.map(one,inputs))
    (out/'comparison.json').write_text(json.dumps(result,indent=2)+'\n')
    return {'pass':all(x['pass'] for x in result),'inputs':len(result),'identical':sum(not x['changed'] for x in result),'changed':[x['key'] for x in result if x['changed']],'errors':[x['key'] for x in result if not x['pass']]}

def differential(out,jobs):
    result=[]
    for label,kind in [('c09-qs8-rdsum','qs8'),('c10-qu8-rdsum','qu8')]:
        src=E1/label/'work/impl'/(kind+'-rdsum.A-neon.c')
        d=out/label
        rc,_=lower(HERE,src,d,'neon',False)
        if rc:return {'pass':False,'lower_rc':rc,'source':str(src)}
        new=d/(src.stem+'.normalized.c')
        log=json.loads((d/(src.stem+'.normalization.json')).read_text())
        sites=[x for x in log['rewrites'] if x['rule']=='R53']
        assert len(sites)==1 and sites[0]['provider']=='qcp_floor_u64'
        assert sites[0]['argument_signedness']=='unsigned'
        assert 'qcp_floor_u64((unsigned long long)((rows + 251) / 252))' in new.read_text()
        assert 'qcp_floor_i64' not in new.read_text()
        harness=d/'difftest.c'
        harness.write_text(r'''#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <assert.h>
#include <arm_neon.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#define test_neon original
#include "ORIGINAL"
#undef test_neon
#include "qcp_floor_u64_host.h"
#define test_neon lowered
#include "LOWERED"
#undef test_neon
static ELEMENT input[2048*256], zero[256];
static OUTPUT a[256],b[256];
int main(void) {
 const size_t rows[] = {1,2,3,4,5,6,7,8,13,14,15,16,249,250,251,252,253,254,255,256,257,502,503,504,505,506,1007,1008,1009};
 const size_t channels[] = {1,2,3,4,5,6,7,8,9,13,14,15,16,17,23,24,25,30,31,32,33,47,48,49,63,64,65};
 struct PARAM params={0}; unsigned count=0;
 for(unsigned ri=0;ri<sizeof(rows)/sizeof(rows[0]);ri++)
 for(unsigned ci=0;ci<sizeof(channels)/sizeof(channels[0]);ci++)
 for(unsigned gap=0;gap<3;gap++) for(unsigned pat=0;pat<3;pat++) {
   size_t stride=channels[ci]+gap*17;
   for(size_t j=0;j<(rows[ri]+7)*stride+256;j++)
     input[j]=(ELEMENT)(pat==0 ? 0 : pat==1 ? 127 : (j*37u+ri*29u+ci*11u));
   for(unsigned j=0;j<256;j++) {zero[j]=0;a[j]=b[j]=(int32_t)(j*191u+pat);}
   original(rows[ri],channels[ci],input,stride,zero,a,&params);
   lowered(rows[ri],channels[ci],input,stride,zero,b,&params);
   for(unsigned j=0;j<256;j++) if(a[j]!=b[j]) {
     printf("FAIL rows=%zu channels=%zu gap=%u pat=%u cell=%u %08x %08x\n",rows[ri],channels[ci],gap,pat,j,(unsigned)a[j],(unsigned)b[j]); return 1;
   }
   count++;
 }
 printf("OK %u\n",count);return count!=7047;
}
'''.replace('ORIGINAL',str(src)).replace('LOWERED',str(new)).replace('ELEMENT','int8_t' if kind=='qs8' else 'uint8_t').replace('PARAM','xnn_qs8_rsum_params').replace('OUTPUT','int32_t' if kind=='qs8' else 'uint32_t'))
        txt=harness.read_text()
        assert '#include "qcp_floor_u64_host.h"' in txt
        assert '#define qcp_floor_' not in txt and '#define qcp_copy_' not in txt and '#define qcpo_' not in txt
        for opt in ('-O0','-O2'):
            binary=d/('test'+opt+'.elf')
            cc=[ZIG,'cc','-target','aarch64-linux-musl',opt,'-static','-ffp-contract=off','-DQCP_XC_ALIASCHECK',
                '-I'+str(d),'-I'+str(HERE/'stub-include'),'-I'+str(REPO/'benchmark/XNNPACK'),'-I'+str(REPO/'benchmark/XNNPACK/src'),harness,'-lm','-o',binary]
            rc,txt=run(cc,d,'compile'+opt,300)
            if not rc:rc,txt=run([QEMU,binary],d,'qemu'+opt,300)
            result.append({'source':str(src),'source_sha256':digest(src),'opt':opt,'pass':rc==0 and txt=='OK 7047\n','rc':rc,'stdout':txt[-300:]})
    (out/'differential.json').write_text(json.dumps(result,indent=2)+'\n')
    return {'pass':all(r['pass'] for r in result),'runs':result}

def frontend(out,jobs):
    # Use the actual lowered calls, the shared contracts, and fresh Coq goal typing.
    import shutil
    src=out/'count.c'
    src.write_text("""typedef unsigned long long qcp_size_t;
int count_size(qcp_size_t rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{ int n = floor((rows + 251) / 252); return n; }
int count_native(unsigned long rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{ int n = floor((rows + 251) / 252); return n; }
int count_signed(long long rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{ int n = floor((rows + 251) / 252); return n; }
""")
    rc,_=lower(HERE,src,out/'lowered','neon')
    if rc:return {'pass':False,'lower_rc':rc}
    normalized=(out/'lowered/count.normalized.c').read_text()
    sites=json.loads((out/'lowered/count.normalization.json').read_text())['rewrites']
    assert [e['provider'] for e in sites if e['rule']=='R53']==['qcp_floor_u64','qcp_floor_u64','qcp_floor_i64']
    common=out/'common';common.mkdir()
    flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    env=REPO/'.local/qcp/env-exec.sh'
    def coq(path,tag):return run([env]+flags+['-Q',common,'CommonLib',path],out,tag,300)
    for name in ('CommonLib','FloorModel','FloorI64','FloorU64'):
        shutil.copyfile(LIB/(name+'.v'),common/(name+'.v'))
        rc,txt=coq(common/(name+'.v'),'compile-'+name)
        if rc:return {'pass':False,'module':name,'rc':rc}
    results=[]
    for kind in ('CHAR','UCHAR'):
        d=out/kind;d.mkdir();unit=d/'count.c'
        unit.write_text('#define VEKTO_COMMON_BYTES_'+kind+'\n#include "'+str(LIB/'common_contracts.h')+'"\n'+normalized)
        rc,txt=run(['cc','-E','-CC','-P',unit,'-o',d/'count.i'],d,'preprocess',120)
        if not rc:
            rc,txt=run([env,'qcp','--arch=64','--endian=little','--no-exec-info',
                        '--input-file='+str(d/'count.i'),'--coq-output-dir='+str(d),'--coq-logic-path=FloorCalls'],d,'qcp',120)
        goals=list(d.glob('*_goal.v'))
        ok=rc==0 and 'Successfully finished symbolic execution' in txt and bool(goals)
        for g in goals:
            assert 'count_size' in g.read_text() and 'count_signed' in g.read_text()
            grc,_=coq(g,'goal-'+kind);ok=ok and grc==0
        results.append({'kind':kind,'qcp_rc':rc,'goals':len(goals),'pass':ok})
    # Negative control is the precise v1.20 mistake in the unsigned64 call.
    d=out/'legacy-cast';d.mkdir();unit=d/'count.c'
    broken=normalized.replace('qcp_floor_u64((unsigned long long)', 'qcp_floor_i64((long long)')
    assert broken!=normalized
    unit.write_text('#include "'+str(LIB/'common_contracts.h')+'"\n'+broken)
    rc,txt=run(['cc','-E','-CC','-P',unit,'-o',d/'count.i'],d,'preprocess',120)
    assert rc==0
    rc,txt=run([env,'qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(d/'count.i'),
                '--coq-output-dir='+str(d),'--coq-logic-path=LegacyCast'],d,'qcp',120)
    negative=rc!=0 and 'Constant size is too large' in txt
    if rc==0:
        for g in d.glob('*_goal.v'):
            grc,gtxt=coq(g,'legacy-goal')
            negative=negative or (grc!=0 and ('Constant size is too large' in gtxt or 'expected to have type' in gtxt))
    return {'pass':all(r['pass'] for r in results) and negative,'profiles':results,
            'legacy_unsigned_to_signed_rejected':negative,'legacy_qcp_rc':rc,
            'whole_kernel_verified':False,'purpose':'frontend and generated-goal type regression only',
            'common_contract_sha256':digest(LIB/'common_contracts.h')}

def fixtures(out,jobs):
    import rule_tests as RT
    # Only the three old R48 memory-experiment cases are excluded. The safe
    # R48 loop case and all other legacy cases run, each in an isolated process.
    selected=[i for i,c in enumerate(RT.CASES) if not
              (c[0].startswith("R48 positive") and "conditions with" not in c[0])]
    def one(i):
        name=RT.CASES[i][0];d=out/str(i)
        rc,txt=run([sys.executable,'-u','-I',HERE/'run_fixture_v121.py',str(i),str(d/'cases')],d,'rules',1200)
        m=re.search(r'(\d+)/(\d+) cases as expected',txt)
        return {'index':i,'name':name,'rc':rc,'pass':rc==0 and bool(m) and m[1]==m[2]=="1", 'count':int(m[2]) if m else 0,'failures':[x for x in txt.splitlines() if x.startswith('FAIL')]}
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:res=list(ex.map(one,selected))
    (out/'fixtures.json').write_text(json.dumps(res,indent=2)+'\n')
    return {'pass':all(r['pass'] for r in res),'cases':sum(r['count'] for r in res),'errors':[r for r in res if not r['pass']],'omitted':'three historical R48 memory-experiment positives'}

MUTATIONS=[
 ('disabled', 'if cfg.get("enable_r53", True):','if False:', 'R53 positive neon'),
 ('trust user floor','or user_floor:', 'or False:', 'R53 rejected 17'),
 ('trust all declarations', 'rd.get("id") not in safe or user_floor', 'False', 'R53 rejected 01'),
 ('allow floating argument', 'len(args) != 1 or not integer(arg)', 'len(args) != 1', 'R53 rejected 04'),
 ('strip explicit argument cast', 'arg = kids(arg)[0]\n                if len(args)', 'arg = strip(arg)\n                if arg.get("kind") == "CStyleCastExpr": arg = kids(arg)[0]\n                if len(args)', 'R53 rejected 05'),
 ('allow double result', 'if parent.get("kind") not in ("ImplicitCastExpr", "CStyleCastExpr") or not integer(parent) or parent.get("castKind") not in ("FloatingToIntegral", "FloatingToBoolean"):', 'if False:', 'R53 rejected 07'),
 ('skip macro detection','ex.get("_file") == main_file and re.match', 'False and re.match', 'R53 rejected 11'),
 ('drop collision check','if reserved or any(name in c_tokens(text) for name in ("qcp_floor_i64", "qcp_floor_u64")):','if False:', 'R53 rejected 15'),
 ('change source value','+ text[x:y] + "))"', '+ "0" + "))"', 'R53 positive neon'),
 ('wrong host body','(({t})floor((double)(x)))','(({t})floor((double)(x))+1)', 'R53 positive neon'),
 ('evaluate twice','(({t})floor((double)(x)))','(({t})floor((double)((x)+(x))))', 'R53 positive neon'),
 ('unsigned routed to signed', 'kind = "u64" if unsigned else "i64"', 'kind = "i64"', 'R53 signedness neon'),
 ('signed routed to unsigned', 'kind = "u64" if unsigned else "i64"', 'kind = "u64"', 'R53 signedness neon'),
 ('char forced signed', 'return selected[0] == "unsigned long long"', 'return False', 'R53 char signedness -funsigned-char'),
 ('char forced unsigned', 'return selected[0] == "unsigned long long"', 'return True', 'R53 char signedness -fsigned-char'),
 ('ignore switch','if cfg.get("enable_r53", True):','if True:', 'R53 control'),
]

def mutations(out,jobs):
    src=(HERE/'rvv_ptr_lower.py').read_text()
    def one(item):
        i,(name,old,new,fixture)=item; d=out/str(i); tool=d/'tool'
        import shutil
        shutil.copytree(HERE,tool,ignore=shutil.ignore_patterns('__pycache__'))
        assert src.count(old)==1,(name,src.count(old))
        body=src.replace(old,new)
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
    ap.add_argument('--only',choices=['regression','fixtures','mutations','differential','frontend'],action='append')
    a=ap.parse_args();assert a.jobs==32,'new batch runs must configure 32 workers'
    out=a.run_dir.resolve();assert not out.exists() or not any(out.iterdir()),'use an empty run directory'
    out.mkdir(parents=True,exist_ok=True)
    status={'command':sys.argv,'jobs':a.jobs,'pass':False,'rc':1,'partial':bool(a.only),'steps':{},'pins':{},'environment':{'RVV_PTR_LOWER_REPO':os.environ.get('RVV_PTR_LOWER_REPO')},'repo_root':str(REPO)}
    def save():(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    save()
    pins=json.loads((HERE/'acceptance-pins.json').read_text())
    for name,expected in pins.items():
        f=Path('/'+name[8:]) if name.startswith('@system/') else (REPO/name[6:] if name.startswith('@repo/') else HERE/name)
        actual=digest(f)
        status['pins'][name]=actual
        if actual!=expected:
            status['pin_error']={'name':name,'expected':expected,'actual':actual};save();return 1
    stages={'regression':regression,'fixtures':fixtures,'mutations':mutations,'differential':differential,'frontend':frontend}
    save()
    for name,func in stages.items():
        if a.only and name not in a.only:continue
        print('START',name,flush=True);d=out/name;d.mkdir()
        try:res=func(d,a.jobs)
        except Exception as ex:res={'pass':False,'error':repr(ex)}
        status['steps'][name]=res;save();print('END',name,res['pass'],flush=True)
    status['pass']=not a.only and len(status['steps'])==5 and all(s['pass'] for s in status['steps'].values())
    status['rc']=0 if status['pass'] else 1;save()
    return status['rc']
if __name__=='__main__':sys.exit(main())
