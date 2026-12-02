#!/usr/bin/env python3
"""Generate compiler input declarations, then invoke the pinned rule tool.

No kernel body token is edited here. The NEON input consists of library types,
declaration-only native signatures derived from the library, parameter type,
frontend macros, and the byte-for-byte frozen source as its suffix.
"""
import json
from pathlib import Path
import re
import resource
import subprocess
import sys

PKG=Path(__file__).resolve().parents[1]


def prepare(out, ledger):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=False)
    root=Path(ledger['repo_root'])
    lib=Path(ledger['library']['manifest']['path']).parent
    tool=ledger['tools']['rule_tool']['path']
    types=(lib/'neon/neon_types.h').read_text()
    vector=set(re.findall(r'typedef struct \w+ \{[^}]+\}\s*(\w+)',types))
    header=(lib/'neon/neon_contracts.h').read_text()
    a=(PKG/'impl/qs8-vlrelu.A-neon.c').read_text()
    names=sorted(set(re.findall(r'\b(v[A-Za-z0-9_]+)\s*\(',a)))
    proto=[]
    for name in names:
        match=re.search(r'^(\w+(?:\s*\*)?)\s+qcpo_'+name+r'\(([^\n]*?)\)\s*/\*@',header,re.M)
        if not match:
            raise RuntimeError('No unified declaration: '+name)
        rt,args=match.groups()
        args=args.split(',')
        if 'qcp_r' in args[0]:
            rt=re.search(r'(\w+)\s*\*qcp_r',args.pop(0))[1]
        for k,arg in enumerate(args):
            m=re.fullmatch(r'\s*const\s+(\w+)\s*\*(\w+)\s*',arg)
            if m and m[1] in vector:
                args[k]=m[1]+' '+m[2]
        proto.append(rt+' '+name+'('+','.join(args)+');')
    b=(PKG/'impl/qs8-vlrelu.Bopt-rvv.c').read_text()
    st=re.search(r'struct xnn_qs8_lrelu_params \{.*?\n\};',b,re.S)[0]
    prefix=types+'\n'+'\n'.join(proto)+'\n'+st+'''\n#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define NULL ((void*)0)
void qcp_assert(int c);
#define assert(x) qcp_assert(x)
'''
    (out/'neon-shim-input.c').write_text(prefix+a)
    assert (out/'neon-shim-input.c').read_text().endswith(a)
    records=[]
    def run(name,argv):
        def limits():
            resource.setrlimit(resource.RLIMIT_AS,(16*2**30,16*2**30))
        rec=dict(argv=list(map(str,argv)),cwd=str(PKG),rc=None,timeout_seconds=180,memory_limit_bytes=16*2**30);records.append(rec)
        try:
            r=subprocess.run(list(map(str,argv)),capture_output=True,text=True,cwd=PKG,timeout=180,preexec_fn=limits)
            rec['rc']=r.returncode
        except subprocess.TimeoutExpired:
            rec['rc']=124
            raise
        (out/(name+'.log')).write_text(r.stdout+r.stderr)
        if r.returncode:
            raise RuntimeError(f'{name} failed: {r.returncode}')
    try:
        run('preprocess',[ledger['tools']['gcc']['path'],'-E','-P','-CC','-nostdinc',
                          out/'neon-shim-input.c','-o',out/'neon-shim-input.i'])
        run('neon-lower',[sys.executable,tool,out/'neon-shim-input.i','--isa','neon',
            '--preprocessed','--entry','test_neon','--config',root/'tools/rvv_ptr_lower/config-neon-xc.json',
            '--out-dir',out/'neon'])
        run('rvv-lower',[sys.executable,tool,PKG/'impl/qs8-vlrelu.Bopt-rvv.c',
            '--out-dir',out/'rvv'])
        run('rvv-fixed-lower',[sys.executable,tool,PKG/'variants/qs8-vlrelu.Bopt_fixed-rvv.c',
            '--out-dir',out/'rvv-fixed'])
        for generated,frozen in [('neon','neon-lowered'),('rvv','lowered'),('rvv-fixed','fixed-lowered')]:
            for file in (PKG/'proof'/frozen).iterdir():
                if file.suffix=='.json':
                    continue  # JSON records include invocation-specific absolute paths.
                assert file.read_bytes()==(out/generated/file.name).read_bytes(), file.name
        for source in (out/'neon/neon-shim-input.normalized.c',
                       out/'rvv/qs8-vlrelu.Bopt-rvv.lowered.c',
                       out/'rvv-fixed/qs8-vlrelu.Bopt_fixed-rvv.lowered.c'):
            h=header if source==out/'neon/neon-shim-input.normalized.c' else (
                lib/'rvv/rvv_contracts_vlen128.h').read_text()
            for callee in set(re.findall(r'\b((?:qcpo_|qcp_copy_|qcp_p_)\w+)\s*\(',source.read_text())):
                assert re.search(r'\b'+callee+r'\s*\(',h), 'closure gap: '+callee
        return dict(passed=True,original_bodies_preserved_as_inputs=True,
                    unified_declaration_closure=True,generated_C_and_headers_identical=True,
                    scope='structural lowering audit only; not VC closure')
    finally:
        (out/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
