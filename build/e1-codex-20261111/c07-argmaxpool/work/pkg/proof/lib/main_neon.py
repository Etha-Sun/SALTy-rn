"""Replay the full approved NEON C body and its complete checked VC provider."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,re,shutil,sys
MODELS=['NeonPoolEnv','NeonScan','NeonPrefix','NeonFrame','NeonDataFrame','NeonRows','TableCursor',
        'NeonVCSupport','NeonLookup','NeonAddresses','NeonSeed','NeonStores','NeonMemory',
        'NeonAlignment','NeonIndex','NeonTail','NeonScanTactic','NeonLoop']
def replay(pkg,run,root,flags,apcoq,neon,rvvlib,ptrstrat,neonstrat,source,execute,audit):
    forget=run/'main-array-forget';support=run/'main-neon-strategy';support.mkdir()
    for f in(pkg/'proof/strategies/a_v8').iterdir():shutil.copy2(f,support/f.name)
    ff=[*flags,'-Q',neon,'NeonLib','-Q',rvvlib,'VektoRvv','-Q',apcoq,'ArgmaxPool',
        '-Q',ptrstrat,'PtrStrategy','-Q',neonstrat,'neon_array','-Q',forget,'ArrayForget','-Q',support,'NeonV8']
    def coq(tag,f,extra=(),timeout=300):
        out=execute(tag,[root/'.local/qcp/env-exec.sh','coqc',*ff,*extra,f],timeout=timeout).decode()
        if 'Print Assumptions 'in f.read_text():audit(tag,out,f)
    for name in MODELS:
        f=apcoq/(name+'.v');shutil.copy2(pkg/'spec'/f.name,f);coq('main-neon-model-'+name,f)
    execute('main-neon-strategy-generate',[root/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
        '--arch=64','--endian=little','--no-exec-info','--input-file='+str(support/'a_v8.strategies'),
        '--coq-output-dir='+str(support),'--coq-logic-path=NeonV8'],timeout=120)
    for name in['a_v8_strategy_goal.v','a_v8_strategy_proof.v']:coq('main-neon-strategy-'+name,support/name)
    out=run/'main-neon';out.mkdir()
    execute('main-neon-generate',[sys.executable,pkg/'proof/main/neon/generate.py',
        '--source',source,'--out-dir',out,'--forget-strategy',forget,'--pointer-strategy',ptrstrat,
        '--neon-strategy',neonstrat,'--v8-strategy',support],timeout=650)
    goal=out/'neon-out/neon_goal.v';expected=json.loads((pkg/'proof/main/neon/fields.json').read_text())
    found=sorted(re.findall(r'^Axiom (proof_of_\w+) :',goal.read_text(),re.M))
    if found!=expected:raise RuntimeError('Complete NEON VC inventory changed')
    scan=execute('main-neon-b1',[sys.executable,pkg/'proof/lib/scan_goal.py',goal]).decode()
    if '0 VCs with duplicate-address LHS'not in scan:raise RuntimeError('NEON B1 failed')
    proved=out/'proved';proved.mkdir();extra=['-Q',out,'NeonMainProvider','-Q',goal.parent,'MainNeon']
    coq('main-neon-goal',goal,extra,timeout=600)
    files=[]
    for field in expected:
        f=proved/(field+'.v');shutil.copy2(pkg/'proof/main/neon/fields'/f.name,f);files.append(f)
    with ThreadPoolExecutor(max_workers=32)as pool:
        list(pool.map(lambda f:coq('main-neon-field-'+f.stem,f,extra),files))
    mods=[('ArrayForget','array_forget_strategy_proof'),('PtrStrategy','ptr_array_strategy_proof'),
          ('neon_array','neon_array_strategy_proof'),('NeonV8','a_v8_strategy_proof')]
    provider=out/'Provider.v';text='From MainNeon Require Import neon_goal.\n'
    for ns,mod in mods:text+='From '+ns+' Require Import '+mod+'.\n'
    text+='From NeonMainProvider.proved Require Import '+' '.join(expected)+'.\nModule Checked <: VC_Correct.\n'
    for ns,mod in mods:text+='Include '+mod+'.\n'
    text+=''.join('Definition '+f+' := '+f+'.checked.\n'for f in expected)+'End Checked.\n';provider.write_text(text)
    coq('main-neon-provider',provider,extra,timeout=600)
    strategies=[]
    for f in[forget/'array_forget_strategy_goal.v',ptrstrat/'ptr_array_strategy_goal.v',neonstrat/'neon_array_strategy_goal.v',support/'a_v8_strategy_goal.v']:
        strategies+=re.findall(r'^\s*Axiom (\w+_correctness) :',f.read_text(),re.M)
    final=out/'Final.v';text='From MainNeon Require Import neon_goal.\nFrom NeonMainProvider Require Import Provider.\nFrom ArgmaxPool Require Import HeapWitness.\nModule Actual : VC_Correct := Provider.Checked.\n'
    text+=''.join('Print Assumptions Actual.'+f+'.\n'for f in expected+strategies)+'Print Assumptions contract_pre_nonempty.\n';final.write_text(text)
    coq('main-neon-final',final,extra,timeout=600)
    return dict(fields=len(expected),strategies=len(strategies),typed_provider=True,standard_assumptions=True,scope='Complete A_fixed C body')
