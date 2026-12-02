"""Preprocess unchanged authorized variants and lower their complete call graphs.
Parse-only ABI declarations follow the existing W22 shim workflow. No private
intrinsic semantics are declared; verification units use the unified library.
"""
from pathlib import Path
import json
import hashlib
import re
import shutil
import subprocess
import time
import os


NEON_DECLS = '''
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
float32x4_t vdupq_n_f32(float);
float32x4_t vld1q_f32(const float*);
float32x4_t vmaxq_f32(float32x4_t,float32x4_t);
float32x4_t vminq_f32(float32x4_t,float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1q_f32(float*,float32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
'''
RVV_DECLS = '''
size_t __riscv_vsetvl_e32m8(size_t);
vfloat32m8_t __riscv_vle32_v_f32m8(const float*,size_t);
vfloat32m8_t __riscv_vfmax_vv_f32m8(vfloat32m8_t,vfloat32m8_t,size_t);
vfloat32m8_t __riscv_vfmax_vf_f32m8(vfloat32m8_t,float,size_t);
vfloat32m8_t __riscv_vfmin_vf_f32m8(vfloat32m8_t,float,size_t);
void __riscv_vse32_v_f32m8(float*,vfloat32m8_t,size_t);
vuint32m8_t __riscv_vreinterpret_v_f32m8_u32m8(vfloat32m8_t);
vfloat32m8_t __riscv_vreinterpret_v_u32m8_f32m8(vuint32m8_t);
vfloat32m8_t __riscv_vfmv_v_f_f32m8(float,size_t);
vuint32m8_t __riscv_vle32_v_u32m8(const uint32_t*,size_t);
void __riscv_vse32_v_u32m8(uint32_t*,vuint32m8_t,size_t);
'''


def run(pkg, rd, ledger):
    pkg, rd = Path(pkg), Path(rd)
    assert not rd.exists() or not any(rd.iterdir()); rd.mkdir(parents=True, exist_ok=True)
    p=ledger['pinned_tools']; lib=Path(ledger['library']['path'])
    # The frozen tool supports this explicit root; copied pkg need not be inside the repository.
    tool_root=str(Path(p['env_exec']['path']).parents[2])
    tool_env=dict(os.environ,RVV_PTR_LOWER_REPO=tool_root)
    s=dict(scope='complete_kernel_call_graph_rule_lowering_only',jobs=32,partial=True,
           whole_kernel_verified=False,lowering_passed=False,commands=[])
    def execute(label,cmd):
        cmd=list(map(str,cmd));t=time.monotonic()
        with (rd/(label+'.stdout')).open('w')as out,(rd/(label+'.stderr')).open('w')as err:
            try:q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120,env=tool_env);rc=q.returncode
            except subprocess.TimeoutExpired:rc=124
        s['commands'].append(dict(label=label,argv=cmd,cwd=str(rd),returncode=rc,
            timeout_seconds=120,seconds=time.monotonic()-t,environment_override={'RVV_PTR_LOWER_REPO':tool_root}))
        assert rc==0,label+': '+(rd/(label+'.stderr')).read_text()[-1500:]
    try:
        for item in p.values():
            assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
        inc=rd/'include'; inc.mkdir()
        for n in ['stdint.h','stddef.h','riscv_vector.h']:
            (inc/n).write_text('/* Parse-only types and declarations are in the forced prelude. */\n')
        # The approved W22 standard-assert abstraction, not an ordinary helper body.
        (inc/'assert.h').write_text('''#ifndef VEKTO_SHIM_ASSERT_H
#define VEKTO_SHIM_ASSERT_H
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
#define assert(x) qcp_assert(x)
#endif
''')
        for isa,stem in [('neon','A_fixed-neon'),('rvv','Bopt-rvv')]:
            if isa=='rvv':
                out=rd/'rvv';out.mkdir()
                execute('rvv-lower',[p['python']['path'],'-I',p['rule_tool']['path'],
                    pkg/'impl/f32-maxpool.Bopt-rvv.c','--isa','rvv','--out-dir',out])
                continue
            if isa=='neon':
                types=(lib/'neon/neon_types.h').read_text(); decls=NEON_DECLS
            else:
                types='\n'.join(re.findall(r'^typedef[^\n]+',
                    (lib/'rvv/rvv_contracts_vlen128.h').read_text(),re.M))+'\n';decls=RVV_DECLS
            prefix=types+'\ntypedef unsigned long long uintptr_t;\ntypedef long long ptrdiff_t;\n#define XNN_OOB_READS\n#include "assert.h"\n'+decls
            prelude=rd/(isa+'-parse.h');prelude.write_text(prefix)
            source=pkg/'variants'/('f32-maxpool.'+stem+'.c');cpp=rd/(isa+'.i.c')
            execute(isa+'-cpp',[p['gcc']['path'],'-E','-P','-CC','-nostdinc',
                '-I',inc,'-I',pkg/'variants','-include',prelude,source,'-o',cpp])
            cmd=[p['python']['path'],'-I',p['rule_tool']['path'],cpp,'--isa',isa,
                '--preprocessed','--out-dir',rd/isa]
            if isa=='neon':cmd+=['--config',p['rule_neon_xc_config']['path']]
            execute(isa+'-lower',cmd)
        s['lowering_passed']=True
        return s
    finally:(rd/'status.json').write_text(json.dumps(s,ensure_ascii=False,indent=2)+'\n')


if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--run-dir',type=Path,required=True);a.add_argument('--jobs',type=int,default=32)
    args=a.parse_args();assert args.jobs==32
    pkg=Path(__file__).resolve().parents[1]
    result=run(pkg,args.run_dir.resolve(),__import__('paths').ledger(pkg))
    print(json.dumps({k:v for k,v in result.items()if k!='commands'},ensure_ascii=False))
    raise SystemExit(3)
