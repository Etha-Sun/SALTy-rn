#!/usr/bin/env python3
"""Shard exact native GEMM definitions and check every raw-body binding in Coq."""
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def generate(raw,layout,ns):
    starts=list(re.finditer(r'^Definition (\w+)\s*:=\s*',raw,re.M));assert starts
    end=re.search(r'^Module Type VC_Correct\.',raw,re.M).start()
    names=[m[1]for m in starts];assert len(names)==len(set(names))
    blocks={m[1]:raw[m.start():(starts[i+1].start()if i+1<len(starts)else end)]for i,m in enumerate(starts)}
    bodies={m[1]:raw[m.end():(starts[i+1].start()if i+1<len(starts)else end)].strip()for i,m in enumerate(starts)}
    assert all(t.endswith('.')for t in bodies.values())
    bodies={n:t[:-1]for n,t in bodies.items()}
    head=raw[:starts[0].start()];tail=raw[end:]
    assert head+''.join(blocks[n]for n in names)+tail==raw
    fields=re.findall(r'^Axiom proof_of_(test_rvv_\w+) :',tail,re.M);assert len(fields)==len(set(fields)) and fields
    deps={n:(set(re.findall(r'\b\w+\b',bodies[n]))&blocks.keys())-{n}for n in names}
    def closure(selected):
        out=set(selected)
        while True:
            more=set().union(*(deps[n]for n in out))
            if more<=out:return out
            out|=more
    groups=[closure(fields[i:i+32])for i in range(0,len(fields),32)]
    covered=set().union(*groups)
    unused=[n for n in names if n not in covered]
    groups += [closure(unused[i:i+32])for i in range(0,len(unused),32)]
    assignment={};files={'Layouts.v':layout};modules={ns+'.Layouts':dict(source='Layouts.v',dependencies=[])}
    prefix='From '+ns+' Require Import Layouts.\n'+head
    for i,group in enumerate(groups):
        mod='Native'+str(i).zfill(3);files[mod+'.v']=prefix+''.join(blocks[n]for n in names if n in group)
        modules[ns+'.'+mod]=dict(source=mod+'.v',dependencies=[ns+'.Layouts'])
        for n in names:
            if n in group and n not in assignment:assignment[n]=ns+'.'+mod
    assert set(assignment)==set(names)
    roots=sorted(set(assignment.values()))
    aliases=''.join('Definition '+n+' := '+assignment[n]+'.'+n+'.\n'for n in names)
    files['unit_goal.v']=prefix+''.join('Require '+m+'.\n'for m in roots)+aliases+tail
    assert files['unit_goal.v'].endswith(tail)
    modules[ns+'.unit_goal']=dict(source='unit_goal.v',dependencies=roots+[ns+'.Layouts'])
    for i in range(0,len(names),32):
        batch=names[i:i+32];mod='Binding'+str(i//32).zfill(3)
        # The RHS is the literal original native body, interpreted through the
        # exported native-name aliases. eq_refl checks conversion, not an axiom.
        files[mod+'.v']=prefix+'Require Import '+ns+'.unit_goal.\n'+''.join(
            'Definition binding_'+n+' : '+ns+'.unit_goal.'+n+' = (\n'+bodies[n]+'\n) := eq_refl.\n'for n in batch)
        modules[ns+'.'+mod]=dict(source=mod+'.v',dependencies=[ns+'.unit_goal'])
    info=dict(fields=fields,field_modules={f:assignment[f]for f in fields},definition_modules=assignment,
              native_definition_sha256={n:hashlib.sha256(blocks[n].encode()).hexdigest()for n in names},
              native_signature_sha256=hashlib.sha256(tail.encode()).hexdigest(),native_definitions=len(names),
              raw_reconstruction_identical=True,vc_signature_copied_verbatim=True,
              goal_module=ns+'.unit_goal',binding_modules=[m for m in modules if '.Binding'in m])
    return files,modules,info
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--helpers-dir',type=Path);ap.add_argument('--vlen',type=int,choices=[128,256,512]);ap.add_argument('--execute',action='store_true');a=ap.parse_args();assert a.jobs==32
    D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed']
    assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values())
    L=json.loads((P/'ledger.json').read_text());assert all(sha(Path(f))==h for f,h in L['external_tools'].items())
    B=P/'proof/reuse-rvv-gemm/vl-context-192';M=json.loads((B/'manifest.json').read_text());env=json.loads((P/'environment.json').read_text())
    base=['/usr/bin/prlimit','--as='+str(32*1024**3),'--','/usr/bin/timeout','--kill-after=10','450',env['env_exec'],*env['coq_flags']]
    for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(group or'Root')),group]
    for group in ['C03Memory','neon_array']:base+=['-Q',str(models/group),group]
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=1,partial=True,formal_complete=False,scope='exact native definition transport only; no kernel field proof validity claimed',
            models_state_sha256=sha(models/'status.json'),generations={},modules={},commands=[],compiled=[],failed=[],pending=[],source_transport_checked=False)
    if a.helpers_dir:
        H=a.helpers_dir.resolve();hs=json.loads((H/'status.json').read_text());assert hs['rc']==3 and not hs['failed']and not hs['pending']
        assert set(hs['compiled'])==set(hs['modules'])
        assert all(sha(H/e['source'])==e['sha256']for e in hs['modules'].values())
        for group in sorted({n.rsplit('.',1)[0]for n in hs['modules']}):base+=['-Q',str(H/'coq'/group),group]
        st['helpers_state_sha256']=sha(H/'status.json')
    start=time.monotonic()
    for v,g in M['generations'].items():
        if a.vlen and v!=str(a.vlen):continue
        assert sha(B/g['goal_source'])==g['goal_sha256']and sha(B/g['unit_source'])==g['unit_sha256']
        raw=(B/g['goal_source']).read_text();unit=(B/g['unit_source']).read_text();required=set(re.findall(r'\bUndefStructPred(\w+)',raw));found=set()
        layout='From Coq Require Import ZArith String List.\nFrom SimpleC.SL Require Export Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n'
        for n,k,w in re.findall(r'typedef struct (\w+)\s*\{\s*unsigned (char|short|int|long long) s\[(\d+)\];\s*\}\s*\1;',unit):
            if n not in required:continue
            found.add(n);arr={'char':'UCharArray','short':'UShortArray','int':'UIntArray','long long':'UInt64Array'}[k]
            layout+=f'Definition UndefStructPred{n} (p:Z) : Assertion := {arr}.undef_full &(p # "{n}" ->ₛ "s") {w}.\n'
        assert found==required
        ns='C03Msg42Shard'+v;files,mods,info=generate(raw,layout,ns);assert info['fields']==g['fields'];folder=D/'coq'/ns;folder.mkdir(parents=True)
        for name,text in files.items():(folder/name).write_text(text)
        for n,e in mods.items():
            e['source']='coq/'+ns+'/'+e['source'];e['sha256']=sha(D/e['source']);st['modules'][n]=e
        st['generations'][v]=dict(info,unit_sha256=g['unit_sha256'],goal_sha256=g['goal_sha256'],qcp_memory_gib=192)
        base+=['-Q',str(folder),ns]
    assert st['generations']
    st['base_argv']=base
    def save(force=False):
        if not force and len(st['commands'])%16:return
        st['seconds']=time.monotonic()-start;t=D/'status.tmp';t.write_text(json.dumps(st,indent=2)+'\n');t.replace(D/'status.json')
    left=set(st['modules']);done=set();failed=set();active={};st['pending']=sorted(left);save(True)
    if not a.execute:st.update(rc=3,prepared=True);save(True);return 3
    def run(n):
        e=st['modules'][n];file=D/e['source'];limit=900 if n.endswith('.unit_goal')or'.Binding'in n else 450
        cmd=base[:];cmd[5]=str(limit)
        assert cmd[1]=='--as='+str(32*1024**3)
        cmd+=[str(file)];t=time.monotonic()
        try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit+25);rc,log=r.returncode,r.stdout+r.stderr
        except subprocess.TimeoutExpired as ex:rc=124;log=((ex.stdout or b'')+(ex.stderr or b'')).decode(errors='replace')
        file.with_suffix('.log').write_text(log);return dict(module=n,argv=cmd,rc=rc,seconds=time.monotonic()-t,source=e['source'],sha256=sha(file))
    with cf.ThreadPoolExecutor(max_workers=32)as pool:
        while left or active:
            blocked={n for n in left if set(st['modules'][n]['dependencies'])&failed};left-=blocked;failed|=blocked
            ready=sorted(n for n in left if set(st['modules'][n]['dependencies'])<=done)
            for n in ready[:32-len(active)]:left.remove(n);active[pool.submit(run,n)]=n
            if not active:assert not left,('cycle',left);break
            finished,_=cf.wait(active,timeout=20,return_when=cf.FIRST_COMPLETED)
            for future in finished:
                n=active.pop(future);r=future.result();st['commands'].append(r);(done if r['rc']==0 else failed).add(n)
            st.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left));save()
    st.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left),source_transport_checked=not failed and not left,attempt_finished=True,rc=3 if not failed and not left else 1)
    save(True);print('native transport',st['source_transport_checked'],'modules',len(done),'failed',len(failed),flush=True);return st['rc']
if __name__=='__main__':sys.exit(main())
