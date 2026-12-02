"""Re-run the published library harnesses and regenerate selected Coq data.

Only operations in the actual lowered call closure are selected. No intrinsic
contract or numerical model is defined here. Native-only mode is partial.
"""
import ast
import concurrent.futures
import importlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
sys.dont_write_bytecode=True


def differential(out, ledger, jobs=32, native_only=False):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=False)
    root=Path(ledger['repo_root']);lib=Path(ledger['library']['manifest']['path']).parent
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-cache'),PYTHONDONTWRITEBYTECODE='1')
    commands=[];coq_files=[];counts={}
    def execute(label,argv,stdin=None,timeout=600,cwd=None):
        argv=list(map(str,argv));start=time.time()
        def limits():resource.setrlimit(resource.RLIMIT_AS,(16*2**30,16*2**30))
        rec=dict(label=label,argv=argv,cwd=str(cwd or out),rc=None,timeout_seconds=timeout,memory_limit_bytes=16*2**30)
        commands.append(rec)
        try:
            with (out/(label+'.out')).open('w')as so,(out/(label+'.err')).open('w')as se:
                fi=open(stdin)if stdin else None
                try:
                    p=subprocess.run(argv,cwd=cwd or out,env=env,stdin=fi,stdout=so,stderr=se,
                                     timeout=timeout,preexec_fn=limits)
                    rec['rc']=p.returncode
                finally:
                    if fi:fi.close()
        except subprocess.TimeoutExpired:
            rec['rc']=124
            raise
        finally:rec['seconds']=time.time()-start
        assert rec['rc']==0,label
        return out/(label+'.out')
    try:
        # Reuse the reviewed data encoder. Its command-line main is omitted;
        # the unmodified functions are used below on the selected operations.
        hp=PKG/'proof/difftest-helpers'
        sys.path.insert(0,str(hp))
        script=hp/'gen_chk.py';tree=ast.parse(script.read_text())
        tree.body=[n for n in tree.body if not(isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)
            and isinstance(n.value.func,ast.Name)and n.value.func.id=='main')]
        NG={'__file__':str(script)}
        exec(compile(tree,str(script),'exec'),NG)
        required=sorted(set(re.findall(r'\b(v[A-Za-z0-9_]+)\s*\(',
            (PKG/'impl/qs8-vlrelu.A-neon.c').read_text())))
        manifest={n:int(k)for n,k in (line.split()for line in (hp/'neon-cases-v16.txt').read_text().splitlines())}
        for opt in ('O0','O2'):
            execute('neon-build-'+opt,[ledger['tools']['zig']['path'],'cc','-target','aarch64-linux-musl',
                '-'+opt,'-static','-ffp-contract=off',lib/'neon/difftest/neon_dt.c','-o',out/('neon-'+opt)])
        obs=[execute('neon-'+opt,[ledger['tools']['qemu_aarch64']['path'],out/('neon-'+opt),'700'],timeout=300)
             for opt in ('O0','O2')]
        d0,d2=map(NG['read'],obs)
        nc=out/'neon-coq';nc.mkdir()
        table={o['name']:o for o in NG['OPS']}
        for name in required:
            o=table[name];assert o['coq']=='n_'+name
            aa,bb=d0[name],d2[name]
            assert len(aa)==len(bb)==manifest[name],name
            rows=[]
            for x,y in zip(aa,bb):
                assert x[:2]==y[:2],name
                rows.append('(%d,%s,%s,%s)'%(x[0],NG['Z'](x[1]),NG['Z'](x[2]),NG['Z'](y[2])))
            text='''From Coq Require Import ZArith List Bool.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Import ListNotations. Local Open Scope Z_scope.
'''+NG['model_ok'](o)+'\nDefinition dt : list(Z*list Z*list Z*list Z):=['+';\n'.join(rows)+'''].
Definition chk(t:Z*list Z*list Z*list Z):bool:=let '(imm,i,o0,o2):=t in ok imm i o0 && ok imm i o2.
Lemma all_ok:forallb chk dt=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions all_ok.
'''
            file=nc/('Chk_'+name+'.v');file.write_text(text);coq_files.append(file);counts['neon:'+name]=len(rows)
        # Stage unmodified RVV generator dependencies in the fresh directory;
        # its historical inventory supplies signatures, not contracts in QCP.
        stage=out/'vendor';rv=stage/'lib/rvv'
        shutil.copytree(lib/'rvv',rv,ignore=shutil.ignore_patterns('*.vo','*.glob','__pycache__'))
        shutil.copyfile(root/'build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/inventory.json',stage/'inventory.json')
        sys.path.insert(0,str(rv/'difftest'))
        G=importlib.import_module('gen_difftest')
        calls=set(re.findall(r'\b((?:qcp_p_|__riscv_)\w+)\s*\(',
            (PKG/'proof/fixed-lowered/qs8-vlrelu.Bopt_fixed-rvv.lowered.c').read_text()))
        assert calls<=G.OPS.keys(),sorted(calls-G.OPS.keys())
        G.OPS={k:v for k,v in G.OPS.items()if k in calls}
        C=importlib.import_module('gen_coq')
        cfile=out/'rvv_dt.c';cfile.write_text(G.gen_c())
        execute('rvv-build',[ledger['tools']['zig']['path'],'cc','-target','riscv64-linux-musl',
            '-mcpu=baseline+v+zvfh','-O2','-static','-ffp-contract=off',cfile,'-o',out/'rvv-dt'])
        rc=out/'rvv-coq';rc.mkdir()
        for vlen in (128,256,512):
            cases=G.make_cases(vlen,20261112)
            inp=out/f'cases{vlen}.txt';inp.write_text('\n'.join(G.case_line(c)for c in cases)+'\n')
            (out/f'cases{vlen}.json').write_text(json.dumps(cases)+'\n')
            for tail in (False,True):
                cpu=f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0'
                if tail:cpu+=',rvv_ta_all_1s=true,rvv_ma_all_1s=true'
                raw=execute(f'rvv-{vlen}-ta{int(tail)}',
                    [ledger['tools']['qemu_riscv64']['path'],'-cpu',cpu,out/'rvv-dt'],inp,300)
                lines=[l.split()for l in raw.read_text().splitlines()]
                assert len(lines)==len(cases)
                grouped={}
                for case,row in zip(cases,lines):
                    assert row[0]==case['op']
                    observed=list(map(int,row[1:]))
                    if G.OPS[case['op']]['shape']=='vsetvl':
                        assert observed[0]==case['avl'] and len(observed)==2
                        observed=observed[1:]
                    grouped.setdefault(case['op'],[]).append((case,observed))
                assert set(grouped)==calls
                for name,items in grouped.items():
                    text,n=C.op_file(name,vlen,[c for c,o in items],[o for c,o in items])
                    text+='\nPrint Assumptions ok.\n'
                    file=rc/f'Dt{vlen}_ta{int(tail)}_{name}.v';file.write_text(text);coq_files.append(file)
                    counts[f'rvv{vlen}-ta{int(tail)}:'+name]=n
        if native_only:return dict(partial=True,passed=False,coq_data_files=len(coq_files),cases=counts)
        # Fresh library compilation; no shared .vo is reused.
        mods=out/'models';(mods/'neon').mkdir(parents=True);(mods/'rvv').mkdir()
        for sub,files in [('neon',['NeonLib.v']),('rvv',['RvvModel.v','DiffLib.v'])]:
            for file in files:shutil.copyfile(lib/sub/file,mods/sub/file)
        flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
        coqc=[str(root/'.local/qcp/env-exec.sh')]+flags+['-Q',str(mods/'neon'),'NeonLib','-Q',str(mods/'rvv'),'VektoRvv']
        for file in [mods/'neon/NeonLib.v',mods/'rvv/RvvModel.v',mods/'rvv/DiffLib.v']:
            execute('model-'+file.stem,coqc+[str(file)])
        def check(file):
            log=execute('coq-'+file.stem,coqc+[str(file)],timeout=600)
            assert 'Closed under the global context' in log.read_text(),file
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
            fs=[pool.submit(check,f)for f in coq_files]
            for f in fs:f.result()
        return dict(passed=True,partial=False,coq_data_files=len(coq_files),cases=counts)
    finally:
        (out/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
        (out/'coverage.json').write_text(json.dumps(counts,indent=2)+'\n')


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--out',required=True);ap.add_argument('--native-only',action='store_true');ap.add_argument('--jobs',type=int,default=32)
    a=ap.parse_args();r=differential(a.out,json.loads((PKG/'ledger.json').read_text()),a.jobs,a.native_only)
    print({k:v for k,v in r.items()if k!='cases'});sys.exit(3 if a.native_only else 0)
