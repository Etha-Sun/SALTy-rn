"""Fresh compilation of the checked read/write resource strategies. No C-body credit."""
from pathlib import Path
import hashlib,json,re,shutil,subprocess,time
PKG=Path(__file__).resolve().parents[1]
from paths import ROOT, external

def run(run_dir,model_dir,jobs=32):
    assert jobs==32
    rd=Path(run_dir).resolve();rd.mkdir(exist_ok=False)
    md=Path(model_dir).resolve();src=PKG/'proof/strategies/readonly'
    for name in ['memory.strategies','memory_decl.h']:
        shutil.copyfile(src/name,rd/name)
    shutil.copyfile(PKG/'spec/DomainFacts.v',md/'spec/DomainFacts.v')
    g=rd/'goals';g.mkdir();records=[]
    joins=rd/'joins';joins.mkdir()
    helper_names=['JoinModel.v','OutputMemory.v','OutputWindows.v','OutputBridge.v','OutputWindowsAll.v','OutputBounds.v']
    for name in helper_names:shutil.copyfile(PKG/'proof/joins'/name,joins/name)
    flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    extra=['-R',str(md/'neon'),'NeonLib','-R',str(md/'rvv'),'VektoRvv',
           '-R',str(md/'spec'),'C04Spec','-R',str(g),'C04WeightStrategy','-R',str(joins),'C04Join']
    def command(args,label):
        cmd=['/usr/bin/prlimit','--as=17179869184','--core=0:0','--',
             '/usr/bin/timeout','180',str(ROOT/'.local/qcp/env-exec.sh'),*map(str,args)]
        t=time.monotonic();p=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=200)
        (rd/(label+'.stdout')).write_text(p.stdout);(rd/(label+'.stderr')).write_text(p.stderr)
        records.append(dict(argv=cmd,cwd=str(rd),rc=p.returncode,seconds=round(time.monotonic()-t,3)))
        (rd/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
        assert p.returncode==0,label+': '+'\n'.join((p.stdout+p.stderr).splitlines()[-30:])
        return p.stdout
    facts=command([*flags,*extra,md/'spec/DomainFacts.v'],'DomainFacts')
    helper_logs={}
    for name in helper_names:helper_logs[name]=command([*flags,*extra,joins/name],name)
    command(['StrategyCheck','--arch=64','--endian=little','--no-exec-info',
        '--input-file='+str(rd/'memory.strategies'),'--coq-output-dir='+str(g),
        '--coq-logic-path=C04WeightStrategy'],'StrategyCheck')
    shutil.copyfile(src/'memory_strategy_proof.v',g/'memory_strategy_proof.v')
    command([*flags,*extra,g/'memory_strategy_goal.v'],'memory_strategy_goal')
    proof=command([*flags,*extra,g/'memory_strategy_proof.v'],'memory_strategy_proof')
    allow={s.split('#')[0].strip().split()[0] for s in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines()
           if s.split('#')[0].strip()}
    names=(md/'spec-AssumptionsNames.v.stdout').read_text()
    short={'sizeof_struct_type','sizeof_union_type','sizeof_enum_type','sizeof_alias_type'}
    for x in short:assert 'Constant SimpleC.SL.CNotation.'+x in names
    audit={}
    for label,log,count in [('domain_row_window',facts,1),('read_write_strategies',proof,8),*[(name,helper_logs[name],(joins/name).read_text().count('Print Assumptions ')) for name in helper_names]]:
        blocks=log.count('Axioms:')+log.count('Closed under the global context')
        seen={x for x in re.findall(r'^(\S+)\s*:',log,re.M) if x!='Axioms'}
        seen={'CNotation.'+x if x in short else x for x in seen}
        assert blocks==count and seen<=allow,(label,blocks,seen-allow)
        assert not any('addr_of_arrow_field_inv' in x for x in seen)
        audit[label]=dict(blocks=blocks,axioms=sorted(seen))
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    result=dict(scope='read/write strategy and helper lemma reliability only; all C-body refinements pending',jobs=jobs,
                commands=records,assumptions=audit,source_sha256={str(p):sha(p) for p in
                [rd/'memory.strategies',rd/'memory_decl.h',g/'memory_strategy_goal.v',g/'memory_strategy_proof.v',md/'spec/DomainFacts.v',*[joins/name for name in helper_names]]})
    (rd/'status.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
