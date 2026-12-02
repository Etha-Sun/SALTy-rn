"""Finite independent compilation of written NEON kernel obligations.
Development only: no stubs are compiled, and no helper verification is claimed.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,hashlib,json,re,shutil,subprocess,time
from model_identity import compiled_model,check_cached_model
from bridge.kernel_types import neon as neon_types

def main():
    a=argparse.ArgumentParser(description=__doc__)
    for n in ['run-dir','prepare-run','model-run']:a.add_argument('--'+n,type=Path,required=True)
    a.add_argument('--jobs',type=int,default=32);a.add_argument('--only',default='.*')
    a.add_argument('--close-interface',action='store_true')
    a.add_argument('--bootstrap-run',type=Path);a.add_argument('--foundation-run',type=Path);a.add_argument('--vlen',type=int,default=128)
    args=a.parse_args();assert args.jobs==32
    pkg=Path(__file__).resolve().parents[1];rd=args.run_dir.resolve()
    assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    p=__import__('paths').ledger(pkg)['pinned_tools']
    for item in p.values():assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
    pre=args.prepare_run.resolve();model=args.model_run.resolve()
    assert any(x['VLEN']==args.vlen and x['isa']=='neon' for x in json.loads((pre/'status.json').read_text())['units'])
    d=rd/'KernelNeon';d.mkdir();st=rd/'strategy_coq';st.mkdir()
    for name in ['c05_kernel_strategy_goal.v','c05_kernel_strategy_proof.v']:
        shutil.copyfile(pre/'strategy_coq'/name,st/name)
    assert (st/'c05_kernel_strategy_proof.v').read_bytes()==(pkg/'proof/strategies/c05_kernel_strategy_proof.v').read_bytes()
    shutil.copyfile(pre/('neon'+str(args.vlen))/'goals/kernel_goal.v',d/'kernel_goal.v')
    original_types=(pre/('neon'+str(args.vlen))/'goals/Types.v').read_text()
    canonical_types=neon_types()
    assert original_types.split('Definition ',1)[1]==canonical_types.split('Definition ',1)[1]
    (d/'Types.v').write_text(canonical_types)
    for src in (pkg/'proof/KernelNeon').glob('*.v'):shutil.copyfile(src,d/src.name)
    paths=[s for s in sorted((pkg/'proof/KernelNeon/Obligations').glob('*.v')) if re.search(args.only,s.stem)]
    for src in paths:
        source=src.read_text()
        assert not re.search(r'\b(?:Admitted|admit|Axiom|Abort)\b',source),src
        ds=re.findall(r'Lemma (proof_of_\w+) : (\w+)\.',source)
        assert len(ds)==1 and ds[0][0]=='proof_of_'+ds[0][1],src
        assert 'Print Assumptions '+ds[0][0]+'.' in source,src
        shutil.copyfile(src,d/src.name)
    flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']+['-time']
    for n in ['NeonLib','VektoRvv','MaxPool']:flags+=['-Q',str(model/n),n]
    model_hashes=compiled_model(model)
    foundation=args.foundation_run.resolve()if args.foundation_run else None
    if foundation:
        fs=json.loads((foundation/'status.json').read_text());check_cached_model(fs,model_hashes)
        assert fs.get('foundation_compilation_verified') or (len(fs['commands'])>=7 and all(x['returncode']==0 for x in fs['commands'][:7]))
        for name in ['Tactics.v','Types.v','kernel_goal.v','TableFacts.v','VectorFacts.v']:
            assert (d/name).read_bytes()==(foundation/'KernelNeon'/name).read_bytes()
        for name in ['c05_kernel_strategy_goal.v','c05_kernel_strategy_proof.v']:
            assert (st/name).read_bytes()==(foundation/'strategy_coq'/name).read_bytes()
        flags+=['-R',str(foundation/'strategy_coq'),'c05_kernel','-Q',str(foundation/'KernelNeon'),'KernelNeon',
            '-Q',str(d),'KernelNeonDev']
    else:flags+=['-R',str(st),'c05_kernel','-Q',str(d),'KernelNeon']
    def coq(src):
        cmd=[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,str(src)]
        t=time.monotonic()
        with (rd/(src.stem+'.stdout')).open('w')as out,(rd/(src.stem+'.stderr')).open('w')as err:
            try:q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120);rc=q.returncode
            except subprocess.TimeoutExpired:rc=124
        return dict(label=src.stem,argv=cmd,cwd=str(rd),returncode=rc,timeout_seconds=120,seconds=time.monotonic()-t)
    s=dict(scope='NEON kernel independent obligation development only',partial=True,helper_verified=False,
        whole_kernel_verified=False,jobs=32,commands=[],compiled_model_sha256=model_hashes)
    try:
        if not foundation:
            core=[st/'c05_kernel_strategy_goal.v',st/'c05_kernel_strategy_proof.v',d/'Types.v',d/'kernel_goal.v',d/'Tactics.v',d/'TableFacts.v',d/'VectorFacts.v']
            start=0
            if args.bootstrap_run:
                boot=args.bootstrap_run.resolve();bs=json.loads((boot/'status.json').read_text());check_cached_model(bs,model_hashes)
                assert len(bs['commands'])>=5 and all(x['returncode']==0 for x in bs['commands'][:5])
                for dst in core[:5]:
                    src=boot/('strategy_coq'if dst.parent==st else'KernelNeon')/dst.name
                    assert dst.read_bytes()==src.read_bytes()
                    assert src.with_suffix('.vo').exists()
                    shutil.copyfile(src.with_suffix('.vo'),dst.with_suffix('.vo'))
                start=5;s['bootstrap_compiled_foundation_reused_development_only']=str(boot)
            for src in core[start:]:
                rec=coq(src);s['commands'].append(rec);assert rec['returncode']==0,rec['label']
            s['foundation_compilation_verified']=True
        else:s['foundation_reused_development_only']=str(foundation)
        prefix_count=len(s['commands'])
        with ThreadPoolExecutor(max_workers=32)as pool:
            for f in as_completed([pool.submit(coq,d/src.name)for src in paths]):
                rec=f.result();s['commands'].append(rec)
                print(rec['label'],rec['returncode'],flush=True)
        s['proved']=[r['label']for r in s['commands'][prefix_count:]if r['returncode']==0]
        s['failed']=[r['label']for r in s['commands'][prefix_count:]if r['returncode']!=0]
        allow=[x.split('#')[0].strip()for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        audit_names=s['proved']+[r['label']for r in s['commands'][:prefix_count]if (d/(r['label']+'.v')).exists()and 'Print Assumptions' in (d/(r['label']+'.v')).read_text()]
        if not foundation:audit_names += ['c05_kernel_strategy_proof']
        for n in audit_names:
            log=(rd/(n+'.stdout')).read_text();assert 'addr_of_arrow_field_inv' not in log
            axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
            assert not [n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
        if args.close_interface:
            assert args.only=='.*' and not foundation and not args.bootstrap_run and not s['failed']
            fields=re.findall(r'Axiom (proof_of_\w+) : (\w+)\.',(d/'kernel_goal.v').read_text().split('Module Type VC_Correct.',1)[1])
            written=[re.findall(r'Lemma (proof_of_\w+) : (\w+)\.',src.read_text())[0]for src in paths]
            assert len(fields)==len(paths) and set(fields)==set(written)
            checked='From KernelNeon Require Import kernel_goal.\nFrom c05_kernel Require Import c05_kernel_strategy_proof.\n'
            checked+='From KernelNeon Require Import '+' '.join(src.stem for src in paths)+'.\n'
            checked+='Module Checked : kernel_goal.VC_Correct.\nInclude c05_kernel_strategy_proof.\n'
            checked+=''.join('Include '+src.stem+'.\n'for src in paths)+'End Checked.\n'
            checked+='Print Assumptions Checked.c05_kernel_strategy1_correctness.\n'
            (d/'Checked.v').write_text(checked);rec=coq(d/'Checked.v');s['commands'].append(rec);assert rec['returncode']==0,rec['label']
            log=(rd/'Checked.stdout').read_text();assert 'addr_of_arrow_field_inv'not in log
            axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
            assert not[n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
            # Bound each assumptions audit independently; no tactic-level timeouts.
            chunks=[]
            for k in range(0,len(fields),8):
                ap=d/('Assumptions'+str(k//8)+'.v')
                ap.write_text('From KernelNeon Require Import Checked.\n'+''.join('Print Assumptions KernelNeon.Checked.Checked.'+name+'.\n'for name,_ in fields[k:k+8]))
                chunks.append(ap)
            with ThreadPoolExecutor(max_workers=32)as pool:
                for f in as_completed([pool.submit(coq,p)for p in chunks]):
                    rec=f.result();s['commands'].append(rec);assert rec['returncode']==0,rec['label']
                    log=(rd/(rec['label']+'.stdout')).read_text();assert 'addr_of_arrow_field_inv'not in log
                    axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
                    assert not[n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
            s['complete_VC_Correct_instantiated']=True;s['kernel_body_vc_verified']=True;s['VC_fields']=len(fields)
        s['written_proof_assumptions_checked']=True
        s['core_proof_assumptions_checked']=True
        print(json.dumps({k:v for k,v in s.items()if k not in ['commands','compiled_model_sha256']}))
        return 3
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
if __name__=='__main__':raise SystemExit(main())
