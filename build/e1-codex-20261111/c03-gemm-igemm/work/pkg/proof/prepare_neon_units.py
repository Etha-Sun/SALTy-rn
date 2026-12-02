#!/usr/bin/env python3
"""Attach audited annotation templates to freshly lowered, signed A bodies."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

P = Path(__file__).resolve().parents[1]


def tokens(s):
    s = re.sub(r'/\*.*?\*/|//[^\n]*', '', s, flags=re.S)
    return re.findall(r'\w+|[^\s\w]', s)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lowering-dir', type=Path, required=True)
    ap.add_argument('--kernel', choices=['gemm', 'igemm'], required=True)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--seconds', type=int, default=120)
    ap.add_argument('--execute', action='store_true')
    ap.add_argument('--functional', action='store_true', help='Use IGEMM functional annotation candidate')
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--memory-gib', type=int, choices=[32,64,128], default=32)
    a = ap.parse_args()
    assert a.jobs == 32 and 0<a.seconds<=7200
    assert not a.functional or a.kernel=='igemm'
    d = a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    (d/'prepared-status.json').write_text(json.dumps(dict(argv=[sys.executable,*sys.argv],
        rc=1,partial=True,formal_complete=False,manual_patch_unsigned=False,
        qcp_executed=False,stage='preparation'))+'\n')
    lowering=a.lowering_dir.resolve()
    entry=json.loads((lowering/'status.json').read_text())['kernels']['f32-'+a.kernel+'-minmax.A-neon']
    assert entry['signed_patch'] and not entry['signed_patch']['manual_patch_unsigned']
    base=lowering/entry['qcp_output'];raw=base.read_text()
    assert hashlib.sha256(base.read_bytes()).hexdigest()==entry['signed_patch']['patched_sha256']
    template=P/'proof/templates'/('gemm-neon.c' if a.kernel=='gemm' else 'igemm-neon-memory.c')
    if a.functional:template=P/'proof/templates/igemm-neon-functional.c'
    tail=template.read_text()
    if a.kernel=='igemm':
        tail=tail.replace('#include "neon_contracts.h"',
            '#include "neon_contracts.h"\n#include "memory_array_def.h"',1)
    # The C body comes only from the rule tool plus the exact signed patch.
    assert tokens(tail[tail.index('void test_neon('):])==tokens(raw[raw.index('void test_neon('):])
    count=0
    def mixed(m):
        nonlocal count
        call,reg,fields=m[1],m[2],m[3]
        values=dict(x.split('=',1) for x in re.split(r', (?=\w+=)',fields))
        assert set(values)=={'base','n','m','u','idx','L'},values
        n,idx,L,u,M=(values[x] for x in ['n','idx','L','u','m'])
        S='some_pre('+L+','+u+')'
        where=', '.join(k+'='+v for k,v in [('base',values['base']),('n',n),('idx',idx),('S',S)])
        count+=1
        result=call+' /*@ where '+where+' */;'
        if a.kernel=='gemm' or a.functional:
            relation='n_vld1q_f32_mix_rel('+idx+','+S+',R)'
            part='n_vld1q_f32_part_rel('+idx+','+M+','+L+',R)'
            array='UIntArray::full('+reg+'.s,4,R)'
            # Keep the returned prefix resource so its checked length fact is
            # available when converting the mixed-load relation to a prefix.
            prefix='FloatArray::full('+values['base']+','+M+','+L+')'
            prefix+=' * FloatArray::undef_full('+values['base']+'+4*'+M+','+u+')'
            result+='\n/*@ exists (R:list Z), '+relation+' && '+prefix+' * '+array+' which implies exists (R:list Z), '+part+' && '+prefix+' * '+array+' */'
        return result
    tail=re.sub(r'(qcpo_vld1q_f32\(&([A-Za-z0-9_]+), [^;]+?\))\s+/\*@ where (.*?) \*/;',mixed,tail)
    assert count>0
    prefix=raw[:raw.index('void test_neon(')]
    prefix=prefix.replace('void qcp_assert(int c);','void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;')
    source=prefix+tail
    assert tokens(source[source.index('void test_neon('):])==tokens(raw[raw.index('void test_neon('):]),'C function tokens changed'
    (d/'annotated.c').write_text(source)
    lib=P/'vendor/intrinsics-v1.6.6/neon'
    local_strategies=d/'strategies';local_strategies.mkdir()
    for f in (P/'proof/strategies').iterdir():
        if f.suffix in ['.h','.strategies']:shutil.copyfile(f,local_strategies/f.name)
    neon_strategies=d/'neon-strategies';neon_strategies.mkdir()
    for f in (lib/'strategies').iterdir():
        if f.suffix in ['.h','.strategies']:shutil.copyfile(f,neon_strategies/f.name)
    cpp=['gcc','-E','-P','-CC','-nostdinc','-I'+str(lib),'-I'+str(local_strategies),str(d/'annotated.c'),'-o',str(d/'unit.c')]
    r=subprocess.run(cpp,capture_output=True,text=True,timeout=30)
    (d/'cpp.log').write_text(r.stdout+r.stderr);assert r.returncode==0
    e=json.loads((P/'environment.json').read_text())
    cmd=['/usr/bin/time','-v','/usr/bin/prlimit','--as='+str(a.memory_gib*1024**3),'--',
         '/usr/bin/timeout','--kill-after=10',str(a.seconds),e['env_exec'],'qcp',
         '--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096',
         '--input-file='+str(d/'unit.c'),'--coq-output-dir='+str(d/'goal'),
         '--coq-logic-path=C03'+a.kernel.title()+'Current',
         '-slp',str(local_strategies),'C03Memory',
         '-slp',str(neon_strategies),'neon_array']
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,formal_complete=False,
        manual_patch_unsigned=False,signed_patch=entry['signed_patch'],kernel=a.kernel,
        scope='GEMM full internal functionality' if a.kernel=='gemm' else ('IGEMM functional annotation candidate; all C VCs remain required' if a.functional else 'IGEMM memory-stage only; not final functionality'),
        C_tokens_unchanged_except_signed_patch=True,migrated_mixed_load_sites=count,
        unit_sha256=hashlib.sha256((d/'unit.c').read_bytes()).hexdigest(),cpp_argv=cpp,
        qcp_argv=cmd,qcp_memory_gib=a.memory_gib,qcp_executed=False,rc=3)
    (d/'prepared-status.json').write_text(json.dumps(st,indent=2)+'\n')
    if not a.execute:return 3
    start=time.monotonic();st['qcp_executed']=True
    (d/'execution-status.json').write_text(json.dumps(dict(st,running=True),indent=2)+'\n')
    try:
        with (d/'qcp.stdout').open('w') as out,(d/'qcp.stderr').open('w') as err:
            r=subprocess.run(cmd,stdout=out,stderr=err,timeout=a.seconds+30)
        st['qcp_rc']=r.returncode
    except subprocess.TimeoutExpired:
        st['qcp_rc']=124
    finally:
        st.update(seconds=time.monotonic()-start,rc=3 if st.get('qcp_rc')==0 else 1)
        st['running']=False
        (d/'generation-status.json').write_text(json.dumps(st,indent=2)+'\n')
    print('qcp_rc',st.get('qcp_rc'),'seconds',st['seconds']);return st['rc']


if __name__=='__main__':sys.exit(main())
