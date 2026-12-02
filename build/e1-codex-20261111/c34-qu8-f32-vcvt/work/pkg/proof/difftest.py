#!/usr/bin/env python3
"""Replay relevant published intrinsic differential tests and regenerate Coq data."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time
import types

sys.dont_write_bytecode = True
from paths import PKG, LIB, QCP, TOOLS

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8);ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args();assert a.jobs in (8,32);rd=a.run_dir.resolve()
    assert not rd.exists() or not any(rd.iterdir()),'empty run directory required'
    rd.mkdir(parents=True,exist_ok=True)
    ledger=json.loads((PKG/'ledger.json').read_text());lib=LIB
    tools=TOOLS
    st=dict(argv=[sys.executable]+sys.argv,jobs=32,commands=[],passed=False,counts={});t0=time.time()
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',VEKTO_QCP_HOME=str(QCP),VEKTO_ISA_TOOLS=str(TOOLS),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    def run(cmd,label,seconds=600,inp=None):
        cmd=list(map(str,cmd));t=time.time()
        with open(rd/(label+'.out'),'wb') as fo,open(rd/(label+'.err'),'wb') as fe:
            fi=open(inp,'rb') if inp else None
            try:r=subprocess.run(cmd,stdin=fi,stdout=fo,stderr=fe,timeout=seconds,env=env)
            finally:
                if fi:fi.close()
        st['commands'].append(dict(argv=cmd,rc=r.returncode,seconds=time.time()-t,output=label+'.out'))
        assert r.returncode==(3 if label=='v175-additive' else 0),label+' failed'
        return rd/(label+'.out')
    def load(name,path):
        spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m);return m
    def calls(path):
        src=re.sub(r'/\*.*?\*/|//[^\n]*','',path.read_text(),flags=re.S)
        return set(re.findall(r'\b(__riscv_\w+|v\w+)\s*\(',src))
    checks=[];libraries=[]
    try:
        # The NEON native harness is the byte-identical released library harness.
        for opt in ['0','2']:
            binary=rd/('neon-O'+opt)
            run([tools/'ziglang/zig','cc','-target','aarch64-linux-musl','-O'+opt,'-static','-ffp-contract=off','-fno-fast-math',lib/'neon/difftest/neon_dt.c','-o',binary],'build-neon'+opt)
            run([tools/'qemu-aarch64-static',binary,'700'],'neon'+opt,180)
        sys.path.insert(0,str(PKG/'proof/difftest_gen/neon'))
        table=load('neon_table',PKG/'proof/difftest_gen/neon/neon_table.py')
        chk=types.ModuleType('neon_checker');chk.__file__=str(PKG/'proof/difftest_gen/neon/gen_chk.py')
        src=Path(chk.__file__).read_text();src=src[:src.rindex('\nmain(*sys.argv')]
        exec(compile(src,chk.__file__,'exec'),chk.__dict__)
        wanted=calls(PKG/'impl/qu8-f32-vcvt.A-neon.c')-{'vreinterpretq_u16_s16'};chk.OPS=[o for o in chk.OPS if o['name'] in wanted]
        assert {o['name'] for o in chk.OPS}==wanted
        nd=rd/'neon-coq';chk.main(str(rd/'neon0.out'),str(rd/'neon2.out'),str(nd))
        shutil.copyfile(lib/'neon/NeonLib.v',nd/'NeonLib.v');libraries.append((nd,'NeonLib',['NeonLib.v']))
        checks += [(f,'NeonLib',nd) for f in sorted(nd.glob('Chk_*.v'))]
        st['counts']['neon']=[l.split() for l in (nd/'manifest.txt').read_text().splitlines()]
        # Copy test executes the actual approved generator output, with no private copy implementation.
        # Parser-free copy generation uses the pinned tool module.
        api=runpy.run_path(str(PKG/'tools-vendor/rvv_ptr_lower.py'),run_name='approved_copy_generator')
        copies=['float32x4_t']
        header=api['gen_xc_header']([],copies,isa='neon');(rd/'native_copy.h').write_text(header)
        code='''#include <arm_neon.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include "native_copy.h"
static uint64_t seed=0x20261112;
static uint8_t byte(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return (uint8_t)seed;}
int main(void){
'''
        for ty in copies:
            code+='for(int k=0;k<1024;k++){'+ty+' s,d; unsigned char e[sizeof s]; for(size_t j=0;j<sizeof s;j++) e[j]=byte(); memcpy(&s,e,sizeof s); memset(&d,0x55,sizeof d); qcp_copy_'+ty+'(&d,&s); if(memcmp(&s,e,sizeof s)||memcmp(&d,e,sizeof d)) return 1;}\n'
        code+='puts("COPY_OK");return 0;}\n';(rd/'copy.c').write_text(code)
        assert '#define qcp_copy_' not in code and '#include "native_copy.h"' in code
        for opt in ['0','2']:
            binary=rd/('copy-O'+opt)
            run([tools/'ziglang/zig','cc','-target','aarch64-linux-musl','-O'+opt,'-static','-ffp-contract=off','-fno-fast-math','-DQCP_XC_ALIASCHECK',rd/'copy.c','-o',binary],'build-copy'+opt)
            assert run([tools/'qemu-aarch64-static',binary],'copy'+opt,120).read_text().strip()=='COPY_OK'
        st['counts']['neon_copy']=dict(types=copies,cases_per_type_per_opt=1024,header_sha256=hashlib.sha256(header.encode()).hexdigest())
        rvheader=api['gen_header']([],['vfloat32m8_t'],'rvv')
        (rd/'native_rvv_copy.h').write_text(rvheader)
        rvcode='#include <riscv_vector.h>\n#include <stdint.h>\n#include <string.h>\n#include <stdio.h>\n#include "native_rvv_copy.h"\nint main(void) {\n size_t n=__riscv_vsetvlmax_e32m8(); uint32_t x[128],y[128],z[128];\n for(unsigned k=0;k<1024;k++) {\n  for(size_t j=0;j<n;j++) x[j]=0x9e3779b9u*(k+1)+0x4523fedcu*j;\n  vfloat32m8_t a=__riscv_vreinterpret_v_u32m8_f32m8(__riscv_vle32_v_u32m8(x,n));\n  vfloat32m8_t b; qcp_p_copy_vfloat32m8_t(&b,&a);\n  __riscv_vse32_v_u32m8(y,__riscv_vreinterpret_v_f32m8_u32m8(b),n);\n  __riscv_vse32_v_u32m8(z,__riscv_vreinterpret_v_f32m8_u32m8(a),n);\n  if(memcmp(x,y,n*4)||memcmp(x,z,n*4)) return 1;\n }\n puts("COPY_OK"); return 0;\n}\n'
        (rd/'rvv-copy.c').write_text(rvcode)
        assert '#define qcp_p_copy' not in rvcode and '#include "native_rvv_copy.h"' in rvcode
        rb=rd/'rvv-copy'
        run([tools/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=baseline+v','-O2','-static','-ffp-contract=off','-fno-fast-math',rd/'rvv-copy.c','-o',rb],'build-rvv-copy')
        for v in [128,256,512]:
            for tag,q in [('72',tools/'qemu-riscv64-static'),('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
                assert run([q,'-cpu',f'rv64,v=true,vlen={v},vext_spec=v1.0',rb],f'rvv-copy{v}-{tag}').read_text().strip()=='COPY_OK'
        st['counts']['rvv_copy']=dict(types=['vfloat32m8_t'],cases_per_profile=1024,header_sha256=hashlib.sha256(rvheader.encode()).hexdigest())
        # Mirror the release layout; synthesize only signature inventory from the released operation table.
        mirror=rd/'rvv-library';(mirror/'lib').mkdir(parents=True)
        shutil.copytree(lib/'rvv',mirror/'lib/rvv')
        opdata=json.loads((lib/'rvv/rvv_ops.json').read_text())['ops']
        opdata.update(json.loads((lib/'rvv/rvv_ops_v174.json').read_text())['ops'])
        inv={'functions':{n:dict(isa='rvv',function=n,entries=[dict(signature=e['signature'])]) for n,e in opdata.items()}}
        (mirror/'inventory.json').write_text(json.dumps(inv,indent=2)+'\n')
        G=load('gen_difftest',mirror/'lib/rvv/difftest/gen_difftest.py')
        C=load('gen_coq',mirror/'lib/rvv/difftest/gen_coq.py')
        rv=calls(PKG/'impl/qu8-f32-vcvt.Bopt-rvv.c')-{'volatile'}
        rv={n if n.startswith('__riscv_vsetvl') else 'qcp_p_'+n.removeprefix('__riscv_') for n in rv}
        # The generated RVV copy is tested separately with every lane initialized.
        G.OPS={n:e['spec'] for n,e in opdata.items()}
        assert rv<=set(G.OPS),rv-set(G.OPS)
        G.OPS={n:e for n,e in G.OPS.items() if n in rv};C.OPS=G.OPS
        cfile=rd/'rvv-dt.c';cfile.write_text(G.gen_c());binary=rd/'rvv-dt'
        run([tools/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=baseline+v+zvfh','-O2','-static','-ffp-contract=off','-fno-fast-math',cfile,'-o',binary],'build-rvv')
        vd=rd/'rvv-coq';vd.mkdir()
        for f in ['RvvModel.v','DiffLib.v']:shutil.copyfile(lib/'rvv'/f,vd/f)
        libraries.append((vd,'VektoRvv',['RvvModel.v','DiffLib.v']))
        for v in [128,256,512]:
            cases=G.make_cases(v,20261112);inp=rd/f'cases{v}.txt';inp.write_text('\n'.join(G.case_line(c) for c in cases)+'\n')
            outs=[]
            for suffix,q,cpu_extra in [('72',tools/'qemu-riscv64-static',''),('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',''),('ta',tools/'qemu-riscv64-static',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
                o=run([q,'-cpu',f'rv64,v=true,vlen={v},vext_spec=v1.0'+cpu_extra,binary],f'rvv{v}-{suffix}',180,inp)
                outs.append([line.split() for line in o.read_text().splitlines()])
            assert len(cases)==len(outs[0])==len(outs[1])==len(outs[2])
            assert outs[0]==outs[1],f'QEMU versions disagree at {v}'
            groups={}
            for c,row,tail in zip(cases,outs[0],outs[2]):
                n=c['op'];assert row[0]==n==tail[0];x=list(map(int,row[1:]));y=list(map(int,tail[1:]));sh=G.OPS[n]['shape']
                defined=len(x) if sh in ['copy','store','vsetvl','vsetvlmax','whole','reinterpret'] else c['vl']
                assert x[:defined]==y[:defined],(n,v,'tail policy')
                groups.setdefault(n,[]).append((c,([x[1]] if sh=='vsetvl' else x)))
            assert set(groups)==rv
            for n,rows in sorted(groups.items()):
                text,count=C.op_file(n,v,[r[0] for r in rows],[r[1] for r in rows])
                f=vd/(f'Dt{v}_'+n.replace('__riscv_','rv_')+'.v');f.write_text(text+'\nPrint Assumptions ok.\n');checks.append((f,'VektoRvv',vd))
                st['counts'][f'{v}:{n}']=count
        flags=json.loads((QCP/'runtime/coq-flags.json').read_text())['flags']
        def coq(task):
            f,ns,d=task;cmd=list(map(str,['timeout','600','prlimit','--as=34359738368',QCP/'env-exec.sh',*flags,'-Q',d,ns,f]))
            t=time.time();r=subprocess.run(cmd,capture_output=True,timeout=610,cwd=rd)
            (f.with_suffix('.log')).write_bytes(r.stdout+r.stderr)
            return dict(argv=cmd,rc=r.returncode,seconds=time.time()-t)
        for d,ns,files in libraries:
            for f in files:
                r=coq((d/f,ns,d));st['commands'].append(r);assert r['rc']==0,f+' failed'
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:records=list(pool.map(coq,checks))
        st['commands']+=records;assert all(r['rc']==0 for r in records),'Coq differential check failed'
        run([sys.executable,lib/'check.py','--jobs',a.jobs,'--stage','additive','--run-dir',rd/'v175-additive'],'v175-additive',1800)
        st['passed']=True;print('PASS intrinsic differential replay',len(checks),'fresh Coq data checks')
    except Exception as e:
        import traceback
        st['error']=repr(e);traceback.print_exc()
    finally:
        st['seconds']=time.time()-t0;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    return 0 if st['passed'] else 1

if __name__=='__main__':sys.exit(main())
