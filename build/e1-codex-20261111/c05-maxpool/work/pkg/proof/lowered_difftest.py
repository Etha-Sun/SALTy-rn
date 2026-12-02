"""Run actual rule-lowered kernel/helper bodies, including generated copies.
Compare every configuration with the unchanged-source native gate. The final
entrypoint supplies a reference freshly rerun in that same empty run directory.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import time
import kernel_lower
import variant_difftest


def body(text,name):
    start=text.index('void '+name+'(');brace=text.index('{',start);end=brace+1;depth=1
    while depth: depth+=(text[end]=='{')-(text[end]=='}');end+=1
    return text[start:end]+'\n'


def run(pkg,rd,ledger,reference,jobs=32):
    pkg,rd,reference=Path(pkg),Path(rd),Path(reference)
    assert jobs==32 and (not rd.exists()or not any(rd.iterdir()));rd.mkdir(parents=True,exist_ok=True)
    s=dict(scope='actual_rule_output_and_generated_copy_body_native_difftest',jobs=32,
        partial=True,whole_kernel_verified=False,lowered_difftest_passed=False,
        started=time.time(),reference=str(reference))
    def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
    try:
        ref=json.loads((reference/'status.json').read_text());assert ref['difftest_passed']
        low=rd/'lowering';s['lowering']=kernel_lower.run(pkg,low,ledger)
        abody=body((low/'neon/neon.i.normalized.c').read_text(),'test_neon')
        bbody=body((low/'rvv/f32-maxpool.Bopt-rvv.lowered.c').read_text(),'test_rvv')
        a=rd/'A.c';b=rd/'B.c'
        a.write_text('#include "'+str(low/'neon/qcp_neon_ptr_ops.h')+'"\n#define qcp_assert(x) assert(x)\n'+abody)
        b.write_text('#include <riscv_vector.h>\nstruct xnn_f32_minmax_params { struct { float min; float max; } scalar; };\n#define XNN_OOB_READS\n#include "'+str(low/'rvv/qcp_rvv_ptr_ops.h')+'"\n'+bbody)
        harness=(pkg/'proof/native_harness.c').read_text()
        for rel,dst in [('../variants/f32-maxpool.A_fixed-neon.c',a),('../impl/f32-maxpool.Bopt-rvv.c',b)]:
            assert harness.count('"'+rel+'"')==1;harness=harness.replace('"'+rel+'"','"'+str(dst)+'"')
        h=rd/'native_harness.c';h.write_text(harness)
        copies=sorted(set(re.findall(r'\b(qcp_(?:p_copy_|copy_)\w+)\s*\(',abody+bbody)))
        assert copies==['qcp_copy_float32x4_t','qcp_p_copy_vfloat32m8_t']
        # The fixture only includes the exact generated headers; it must not
        # substitute its own copy function or macro implementations.
        for name in copies:
            assert not re.search(r'(?:#\s*define\s+|\bvoid\s+)'+re.escape(name)+r'\b',a.read_text()+b.read_text()+harness)
        s['copy_body_gate']=dict(copies=copies,headers_included_exact=True,no_redefinitions=True)
        s['native']=variant_difftest.run_gate(rd/'native',jobs,h,
            scope='C017_lowered_A_fixed_vs_original_Bopt_with_generated_copy_bodies')
        assert s['native']['cases_sha256']==ref['cases_sha256']
        reference_hashes={}
        for cmd in ref['commands']:
            name=cmd['label']
            if name.startswith(('A-','B-')):
                left=reference/(name+'.stdout');right=rd/'native'/(name+'.stdout')
                assert left.read_bytes()==right.read_bytes(),name
                reference_hashes[name]=sha(left)
        assert len(reference_hashes)==28
        s.update(lowered_difftest_passed=True,configurations=28,case_count=ref['case_count'],
            unchanged_source_output_sha256=reference_hashes,
            fixture_sha256={str(p):sha(p)for p in [a,b,h]},
            generated_header_sha256={str(p):sha(p)for p in [low/'neon/qcp_neon_ptr_ops.h',
                low/'rvv/qcp_rvv_ptr_ops.h']},
            standalone_exit_code=3)
        return s
    finally:
        s['finished']=time.time();(rd/'status.json').write_text(json.dumps(s,ensure_ascii=False,indent=2)+'\n')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--run-dir',type=Path,required=True);a.add_argument('--reference',type=Path,required=True)
    a.add_argument('--jobs',type=int,default=32);args=a.parse_args();pkg=Path(__file__).resolve().parents[1]
    s=run(pkg,args.run_dir.resolve(),__import__('paths').ledger(pkg),args.reference.resolve(),args.jobs)
    print('Lowered/copy body native gate:',s['case_count'],'cases x',s['configurations'],'configurations; rc=3')
    raise SystemExit(3)
