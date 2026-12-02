#!/usr/bin/env python3
"""QCP goal-level RV64 stride ABI checks. Symbolic windows only; native code is compile-only."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
WORK = HERE.parent.parent
REPO = Path('/srv/home/yuechunsun/tools/lean')
ENV = REPO / '.local/qcp/env-exec.sh'
VALUES = (2147483648, 4294967296, 9223372036854775807, -2147483649, -4294967296, -9223372036854775808)
OPS = [('qcp_p_vlse32_v_u32m2', 1)] + [('qcp_p_vlsseg%de32_v_u32m2x%d' % (n,n),n) for n in (2,3,4)]


def probe(header, vlen, op, nf):
    N = vlen // 16
    ty = 'vuint32m2_t' if nf == 1 else 'vuint32m2x%d_t' % nf
    # A symbolic stride and window: no large array is ever evaluated or allocated.
    source = header + '\n'
    for i, value in enumerate(VALUES):
        expression = 'rv_strided_tuple(%d, %d, 2, (size_t)in@pre - b, stride@pre, L, nil)' % (nf,N)
        if nf != 1:
            expression = 'rv_vget_list(%d, %d, %s)' % (N,nf-1,expression)
        source += '''
void stride_%d(const uint32_t *in, uint32_t *out, long long stride)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require stride == %d && b <= (size_t)in &&
      (size_t)in + rv_stride_width(%d, 2) <= b + 4*n &&
      b <= (size_t)in + rv_stride_last(2, stride) &&
      (size_t)in + rv_stride_last(2, stride) + rv_stride_width(%d, 2) <= b + 4*n &&
      UIntArray::full(b, n, L) * UIntArray::undef_full(out, 2)
    Ensure UIntArray::full(b, n, L) * UIntArray::full(out@pre, 2, rv_vse_u32_list(2, %s)) */
{
  %s result;
  %s(&result, in, stride, 2) /*@ where b=b, n=n, L=L */;
  %s
}
''' % (i, value, nf, nf, expression, ty, op,
        'qcp_p_vse32_v_u32m2(out, &result, 2);' if nf == 1 else
        'vuint32m2_t component; qcp_p_vget_v_u32m2x%d_u32m2(&component, &result, %d); qcp_p_vse32_v_u32m2(out, &component, 2);' % (nf,nf-1))
    return source


def equality_term(goal):
    start = goal.index('(stride_pre = ') + 1
    depth = 1
    for end in range(start,len(goal)):
        if goal[end]=='(': depth+=1
        elif goal[end]==')':
            depth-=1
            if depth==0: return goal[start:end].split(' = ',1)[1]
    raise ValueError('unclosed stride equality')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lib-dir', type=Path, required=True)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, required=True)
    a = ap.parse_args()
    assert a.jobs == 32
    d = a.run_dir.resolve()
    assert not d.exists() or not any(d.iterdir()), 'run directory must be empty'
    d.mkdir(parents=True, exist_ok=True)
    lib = a.lib_dir.resolve()
    status = dict(command_line=[sys.executable]+sys.argv, jobs=a.jobs, scope='symbolic ABI checks; no large-memory execution', rc=1, steps=[], checks={})
    t0 = time.monotonic()
    def save():
        (d/'status.json').write_text(json.dumps(status, indent=1)+'\n')
    save()
    def run(task):
        tag, cmd = task
        command = ['prlimit', '--as=17179869184', '--', 'timeout', '600', *map(str,cmd)]
        start = time.monotonic()
        r = subprocess.run(command, cwd=d, capture_output=True, text=True, env=env)
        (d/(tag+'.log')).write_text(r.stdout+r.stderr)
        return dict(tag=tag, command_line=command, rc=r.returncode, seconds=round(time.monotonic()-start,3))
    flags = ['--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info']
    env = dict(os.environ, ZIG_LOCAL_CACHE_DIR=str(d/'zig-cache'), ZIG_GLOBAL_CACHE_DIR=str(d/'zig-global'))
    tasks = []
    for v in (128,256,512):
        header = (lib/f'rvv_contracts_vlen{v}.h').read_text()
        for op, nf in OPS:
            tag = 'v%d_nf%d' % (v,nf)
            src = d/(tag+'.c')
            src.write_text(probe(header, v, op, nf))
            tasks.append((tag,[ENV,'qcp',*flags,'--input-file='+str(src),'--coq-output-dir='+str(d/tag),'--coq-logic-path=StrideAbi'+tag]))
    width = d/'width.c'
    width.write_text('''typedef unsigned long long size_t;
long long signed_identity(long long x)
/*@ Require emp Ensure __return == x@pre && emp */;
size_t signed_size(void)
/*@ Require emp Ensure __return == 8 && emp */
{ return sizeof(long long); }
long long preserve_stride(long long stride)
/*@ Require stride == 4294967296 && emp Ensure __return == 4294967296 && emp */
{ return signed_identity(stride); }
''')
    tasks.append(('width',[ENV,'qcp',*flags,'--input-file='+str(width),'--coq-output-dir='+str(d/'width'),'--coq-logic-path=StrideWidth']))
    # A reverted declaration must recreate the observed 32-bit goal conversion.
    header=(lib/'rvv_contracts_vlen128.h').read_text()
    reverted=header.replace('long long qcp_a1','long qcp_a1')
    bad=d/'reverted32.c';bad.write_text(probe(reverted,128,OPS[0][0],1))
    tasks.append(('reverted32',[ENV,'qcp',*flags,'--input-file='+str(bad),'--coq-output-dir='+str(d/'reverted32'),'--coq-logic-path=StrideReverted32']))

    native = d/'native.c'
    native.write_text('''#include <stddef.h>
#include <stdint.h>
_Static_assert(sizeof(long)==8 && sizeof(ptrdiff_t)==8 && sizeof(long long)==8,"RV64 LP64 widths");
_Static_assert((long long)4294967296ULL==4294967296LL,"wide positive stride");
_Static_assert((long long)2147483648ULL==2147483648LL,"INT32 boundary");
_Static_assert((long long)(ptrdiff_t)0x8000000000000000ULL==(-9223372036854775807LL-1),"signed64 minimum");
_Static_assert((long long)(ptrdiff_t)0xffffffffffffffffULL==-1LL,"signed64 negative stride");
''')
    tasks.append(('native',[REPO/'research/sol-pipeline-comparison-20261030/tools/ziglang/zig','cc','-target','riscv64-linux-musl','-c',native,'-o',d/'native.o']))
    with ThreadPoolExecutor(a.jobs) as pool:
        status['steps'] = list(pool.map(run,tasks))
    checks = status['checks']
    checks['commands_succeeded'] = all(e['rc']==0 for e in status['steps'])
    value_facts=[]
    for v in (128,256,512):
        for op,nf in OPS:
            tag = 'v%d_nf%d' % (v,nf)
            path = d/tag/(tag+'_goal.v')
            goal = path.read_text() if path.exists() else ''
            calls = re.findall(r'\(rv_strided_tuple\s+\(%d\)\s+\(%d\)\s+\(2\)\s+\(.*?\)\s+\(stride_pre\)' % (nf,v//16), goal)
            checks[tag] = bool(goal and len(calls)>=len(VALUES) and
                               not re.search(r'signed_last_nbits[^\n]*\(32\)',goal) and
                               '# Int64' in goal and
                               all('Function stride_%d'%i in goal for i in range(len(VALUES))))
            if goal:
                for i,value in enumerate(VALUES):
                    block=goal.split('Function stride_%d'%i)[1].split('(*----- Function')[0]
                    term=equality_term(block)
                    value_facts.append('Lemma literal_%d_%d_%d : %s = %d. Proof. reflexivity. Qed.\nPrint Assumptions literal_%d_%d_%d.\n' % (v,nf,i,term,value,v,nf,i))
    raw = (d/'width/width_goal.v').read_text() if (d/'width/width_goal.v').exists() else ''
    checks['sizeof_long_long_is_INT64'] = 'sizeof(INT64) = 8' in raw
    checks['identity_preserves_2pow32'] = 'retval = stride_pre' in raw and 'stride_pre = 4294967296' in raw and 'signed_last_nbits' not in raw
    bad_goal=d/'reverted32/reverted32_goal.v'
    checks['reverted_long_negative_control'] = bad_goal.exists() and bool(re.search(r'signed_last_nbits \(stride_pre\) \(32\)',bad_goal.read_text()))
    # Compile exactly the observed sizeof expression, plus finite signed64 conversion facts.
    expr = re.search(r'\(sizeof\(INT64\) = 8\)',raw)
    proof = d/'StrideWidthFacts.v'
    proof.write_text('''From Coq Require Import ZArith List Bool.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma observed_qcp_size : %s. Proof. reflexivity. Qed.
Definition strides : list Z := [%s].
Lemma signed64_preserves : forallb (fun z => signed_last_nbits z 64 =? z) strides = true.
Proof. vm_compute. reflexivity. Qed.
Lemma old32_truncates : signed_last_nbits 4294967296 32 = 0. Proof. reflexivity. Qed.
Print Assumptions observed_qcp_size.
Print Assumptions signed64_preserves.
Print Assumptions old32_truncates.
''' % (expr[0] if expr else 'False', '; '.join(map(str,VALUES))))
    proof.write_text(proof.read_text()+''.join(value_facts))
    result=run(('coq_facts',['python3','-I',WORK/'tools/coqc.py',proof]));status['steps'].append(result)
    out=(d/'coq_facts.log').read_text()
    checks['coq_facts_closed'] = result['rc']==0 and out.count('Closed under the global context')==3+len(value_facts) and 'Axioms:' not in out
    # Record the independent QCP-017 caller limitation without treating it as repaired.
    unsigned = d/'unsigned_to_signed.c'
    unsigned.write_text(width.read_text().replace('preserve_stride(long long stride)','preserve_stride(size_t stride)'))
    result=run(('qcp017',[ENV,'qcp',*flags,'--input-file='+str(unsigned),'--coq-output-dir='+str(d/'qcp017'),'--coq-logic-path=Qcp017']))
    status['steps'].append(result)
    status['qcp017'] = dict(rc=result['rc'], still_reproduced=result['rc']!=0 and 'Constant size is too large' in (d/'qcp017.log').read_text())
    status['sha256'] = {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),*lib.glob('rvv_contracts_vlen*.h'),*d.glob('*.c'),*d.glob('*.v'),*d.glob('*/*_goal.v')]}
    status['rc'] = 0 if all(checks.values()) else 1
    status['seconds'] = round(time.monotonic()-t0,3)
    save()
    print(json.dumps(dict(rc=status['rc'],checks=checks,qcp017=status['qcp017'],seconds=status['seconds'])))
    return status['rc']


if __name__ == '__main__':
    sys.exit(main())
