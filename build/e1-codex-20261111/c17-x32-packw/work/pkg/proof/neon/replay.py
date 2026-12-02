#!/usr/bin/env python3
"""Portable original-A source proof replay; component-only success keeps rc=3."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,hashlib,json,os,re,shutil,signal,subprocess,sys,time,fcntl
HERE=Path(__file__).resolve().parent;PKG=HERE.parents[1]
sys.path.insert(0,str(PKG/'proof'));import coq_models,audit_contracts,gen_rvv,b1_audit
ROOT=coq_models.dt.ROOT

def acquire_pool():
    pool=Path(os.environ.get('C17_PROOF_POOL','/tmp/vekto-c17-msg08b-coq-pool-32'));pool.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    while time.monotonic()-start<600:
        for index in range(32):
            handle=(pool/str(index)).open('a+')
            try:fcntl.flock(handle,fcntl.LOCK_EX|fcntl.LOCK_NB);return handle,time.monotonic()-start
            except BlockingIOError:handle.close()
        time.sleep(0.1)
    raise TimeoutError('32-slot compiler pool queue exceeded 600 seconds')

def execute(cmd,rd,name,timeout=600,env=None,stdout=None):
    assert stdout is None
    argv=['prlimit','--as='+str(16<<30),*map(str,cmd)]
    rec=dict(argv=argv,cwd=str(ROOT),timeout_seconds=timeout,memory_limit_bytes=16<<30)
    lease,queued=acquire_pool();rec['pool_wait_seconds']=round(queued,3);rec['pool_slots']=32
    start=time.monotonic();p=subprocess.Popen(argv,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
    try:out,err=p.communicate(timeout=timeout);rec.update(rc=p.returncode,timed_out=False)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL);out,err=p.communicate();rec.update(rc=124,timed_out=True)
    rec['seconds']=round(time.monotonic()-start,3);lease.close()
    (rd/(name+'.stdout')).write_bytes(out);(rd/(name+'.stderr')).write_bytes(err);(rd/(name+'.command.json')).write_text(json.dumps(rec,indent=2)+'\n')
    if rec['rc']:raise RuntimeError(name+': '+str(rec['rc'])+' '+err[-700:].decode(errors='replace'))
    return rec

def audit_outputs(rd):
    allow={x.split('#',1)[0].strip()for x in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines()if x.split('#',1)[0].strip()}
    observed=set()
    for p in rd.rglob('*.stdout'):
        for block in p.read_text(errors='replace').split('Axioms:')[1:]:
            for x in re.findall(r'^([A-Za-z_][\w.]*)\s*:',block.split('Closed under the global context')[0],re.M):
                assert x.split('.')[-1]!='addr_of_arrow_field_inv'
                assert x in allow or('.'not in x and any(a.split('.')[-1]==x for a in allow)),(p,x)
                observed.add(x)
    return sorted(observed)

def run(rd,jobs=32):
    assert jobs==32;rd=Path(rd).resolve();rd.mkdir(parents=True,exist_ok=False)
    status=dict(argv=[sys.executable,*sys.argv],jobs=jobs,rc=1,partial=True,whole_kernel_proved=False,neon_source_VC_Correct=False,fields=228)
    try:
        manifest=json.loads((HERE/'manifest.json').read_text())
        for rel,h in manifest['files'].items():assert hashlib.sha256((HERE/rel).read_bytes()).hexdigest()==h,rel
        # Actual declarations, including named alternatives, must match the reviewed library.
        unit=(HERE/'kernel.c').read_text();native=PKG/'proof/lowered-neon/x32-packw-gemm-goi.A-neon.normalized.c'
        normalized=native.read_text().split('void test_neon(',1)[1]
        # Audit the existing frontend preprocessing of assertions, null and branch hints.
        normalized=re.sub(r'\bassert\b','qcp_assert',normalized)
        normalized=re.sub(r'\bNULL\b','((void*)0)',normalized)
        normalized=re.sub(r'\bXNN_(?:UN)?LIKELY\b','',normalized)
        assert gen_rvv.tokens(unit.split('void test_neon(',1)[1])==gen_rvv.tokens(normalized),'function C tokens differ'
        status['lowered_function_tokens_match']=True
        names=sorted(set(audit_contracts.calls(unit,'test_neon')+audit_contracts.calls(native.read_text(),'test_neon')))
        mutations=0
        for name in names:
            lib=audit_contracts.LIB/('rvv/rvv_contracts_vlen128.h'if name=='qcp_assert'else'neon/neon_contracts.h')
            expected=audit_contracts.declarations(lib.read_text(),name);got=audit_contracts.declarations(unit,name)
            assert expected and len(expected)==len(got),(name,'missing contract')
            for e,g in zip(expected,got):
                assert audit_contracts.canonical(e)==audit_contracts.canonical(g),(name,'contract differs')
                for k in ['Require','Ensure',name]:
                    m=e.replace(k,k+'_MUT'if k==name else k+' 0==1 &&',1)
                    assert m!=e and audit_contracts.canonical(m)!=audit_contracts.canonical(g);mutations+=1
        status['contract_mutation_rejections']=mutations
        # Use a thread-safe external resource limiter for every fresh compiler.
        coq_models.dt.execute=execute
        coq_models.dt.execute=execute;coq_models.run(rd/'models',jobs=jobs)
        model=rd/'models';flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
        flags=[ROOT/'.local/qcp/env-exec.sh',*flags]
        for sub,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('X32Packw','X32Packw'),('C17Packw','C17Packw')]:flags+=['-Q',model/sub,logical]
        modules={}
        for d in (HERE/'support').iterdir():
            dest=rd/d.name;shutil.copytree(d,dest);flags+=['-Q',dest,d.name]
            for p in dest.glob('*.v'):modules[d.name+'.'+p.stem]=p
        def compile_source(name,p):
            text=re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)
            assert not re.search(r'\b(?:Admitted|Axiom|Parameter)\b|\btimeout\s+\d+',text),name
            return execute([*flags,p],rd,name)
        for n in ['StructLayout','NeonMatchFacts']:compile_source('support-'+n,rd/'C17Neon'/(n+'.v'));modules.pop('C17Neon.'+n)
        flags+=['-require-import','C17Neon.StructLayout']
        # Replace the base model's 12-rule proof by the exact 18-rule NEON strategy proof.
        strategy=rd/'strategies';shutil.copytree(HERE/'strategies',strategy)
        execute([ROOT/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(strategy/'packw.strategies'),'--coq-output-dir='+str(model/'C17Packw'),'--coq-logic-path=C17Packw'],rd,'neon-StrategyCheck')
        shutil.copy2(strategy/'packw_strategy_proof.v',model/'C17Packw')
        execute([*flags,model/'C17Packw/packw_strategy_goal.v'],rd,'neon-strategy-goal')
        compile_source('neon-strategy-proof',model/'C17Packw/packw_strategy_proof.v')
        done={'C17Neon.StructLayout','C17Neon.NeonMatchFacts'}
        while modules:
            ready=[]
            for n,p in modules.items():
                deps=set()
                for m in re.finditer(r'From (\w+) Require (?:Import|Export)\s+([\w\s]+)\.',p.read_text()):deps|={m[1]+'.'+x for x in m[2].split()}
                if not(deps&modules.keys()):ready.append((n,p))
            assert ready,'support dependency cycle'
            with ThreadPoolExecutor(max_workers=jobs)as pool:
                for r in [pool.submit(compile_source,n,p)for n,p in ready]:r.result()
            for n,p in ready:done.add(n);del modules[n]
        qout=rd/'qcp';qout.mkdir()
        execute([ROOT/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(HERE/'kernel.c'),'--coq-output-dir='+str(qout),'--coq-logic-path=C17Neon','-slp',strategy,'C17Packw'],rd,'qcp',timeout=600)
        status['b1']=b1_audit.run([qout/'kernel_goal.v'],rd/'b1.json')
        shutil.copy2(qout/'kernel_goal.v',rd/'C17Neon')
        execute([*flags,rd/'C17Neon/kernel_goal.v'],rd,'kernel-goal')
        fields=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(qout/'kernel_goal.v').read_text(),re.M)
        assert len(fields)==228
        fd=rd/'C17NeonFields';shutil.copytree(HERE/'fields',fd);flags+=['-Q',fd,'C17NeonFields']
        records=[]
        with ThreadPoolExecutor(max_workers=jobs)as pool:
            tasks={pool.submit(compile_source,n,fd/(n+'.v')):n for n,g in fields}
            for f in as_completed(tasks):
                rec=f.result();records.append(rec);print('FIELD',tasks[f],flush=True)
        final=rd/'C17Neon/Closed.v'
        text='From C17Neon Require Import kernel_goal.\nFrom C17Packw Require Import packw_strategy_proof.\n'
        text+='From C17NeonFields Require Import '+' '.join(n for n,g in fields)+'.\nModule CheckedNeon : VC_Correct.\nInclude CheckedStrategies.\n'
        text+=''.join('Definition '+n+' := '+n+'.'+n+'.\n'for n,g in fields)+'End CheckedNeon.\n'
        text+=''.join('Print Assumptions CheckedNeon.'+n+'.\n'for n,g in fields)
        final.write_text(text);compile_source('ClosedNeon',final)
        status.update(neon_source_VC_Correct=True,compiled_fields=len(records),strategies_checked=18,assumptions=audit_outputs(rd),rc=3)
    except Exception as e:status['error']=str(e)
    status['commands']={str(p.relative_to(rd)):json.loads(p.read_text())for p in rd.rglob('*.command.json')}
    (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n');return status

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);a=ap.parse_args()
    s=run(a.run_dir,a.jobs);print(json.dumps(s,indent=2));raise SystemExit(s['rc'])
