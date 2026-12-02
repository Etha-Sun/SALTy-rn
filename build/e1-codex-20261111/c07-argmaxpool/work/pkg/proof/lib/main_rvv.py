"""Replay actual RVV C bodies, complete VC providers, and isolated assumption audits."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,re,shutil,sys
MODELS=['PoolEnv','PoolFacts','CursorFacts','ScanFacts','PrefixFacts','OutputFacts','InitFacts',
        'RvvStructs128','RvvStructs256','RvvStructs512','Witness','MemoryConstruction',
        'HeapWitness','VlenWitness','FastFrame','AddressNorm','AuxConversion','CursorSupport',
        'FrameSupport','AlignArrays','VCSupport','ScanSupport']
def replay(pkg,run,root,flags,apcoq,neon,rvvlib,ptrstrat,neonstrat,source,execute,audit):
    support=run/'main-array-forget';support.mkdir()
    for f in (pkg/'proof/strategies/array_forget').iterdir():shutil.copy2(f,support/f.name)
    execute('main-forget-generate',[root/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
        '--arch=64','--endian=little','--no-exec-info','--input-file='+str(support/'array_forget.strategies'),
        '--coq-output-dir='+str(support),'--coq-logic-path=ArrayForget'],timeout=120)
    ff=[*flags,'-Q',neon,'NeonLib','-Q',rvvlib,'VektoRvv','-Q',apcoq,'ArgmaxPool',
        '-Q',ptrstrat,'PtrStrategy','-Q',neonstrat,'neon_array','-Q',support,'ArrayForget']
    def coq(tag,f,extra=(),timeout=300):
        out=execute(tag,[root/'.local/qcp/env-exec.sh','coqc',*ff,*extra,f],timeout=timeout).decode()
        if 'Print Assumptions 'in f.read_text():audit(tag,out,f)
    for n in ('array_forget_strategy_goal.v','array_forget_strategy_proof.v'):
        coq('main-forget-'+n,support/n)
    for name in MODELS:
        f=apcoq/(name+'.v');shutil.copy2(pkg/'spec'/f.name,f);coq('main-model-'+name,f)
    expected=json.loads((pkg/'proof/main/rvv/fields.json').read_text())
    result=[]
    for vlen in (128,256,512):
        out=run/('main-rvv'+str(vlen));out.mkdir();stem='rvv'+str(vlen)
        logic='MainRvv'if vlen==128 else 'MainRvv'+str(vlen);prooflogic='MainProvider'+str(vlen)+'.proved'
        execute('main-generate-'+str(vlen),[sys.executable,pkg/'proof/main/rvv/generate.py','--vlen',str(vlen),
            '--source',source,'--out-dir',out,'--forget-strategy',support,
            '--pointer-strategy',ptrstrat,'--neon-strategy',neonstrat],timeout=300)
        goal=out/(stem+'-out')/(stem+'_goal.v')
        found=sorted(re.findall(r'^Axiom (proof_of_\w+) :',goal.read_text(),re.M))
        if found!=expected:raise RuntimeError('Complete RVV VC inventory changed: '+str(vlen))
        scan=execute('main-b1-'+str(vlen),[sys.executable,pkg/'proof/lib/scan_goal.py',goal]).decode()
        if '0 VCs with duplicate-address LHS'not in scan:raise RuntimeError('RVV B1 failed')
        proved=out/'proved';proved.mkdir();extra=['-Q',out,'MainProvider'+str(vlen),'-Q',goal.parent,logic]
        coq('main-goal-'+str(vlen),goal,extra)
        files=[]
        for field in expected:
            text=(pkg/'proof/main/rvv/fields'/(field+'.v')).read_text()
            text=text.replace('From MainRvv Require Import rvv128_goal.','From '+logic+' Require Import '+stem+'_goal.')
            text=text.replace('RvvStructs128','RvvStructs'+str(vlen))
            f=proved/(field+'.v');f.write_text(text);files.append(f)
        with ThreadPoolExecutor(max_workers=32)as pool:
            list(pool.map(lambda f:coq('main-field-'+str(vlen)+'-'+f.stem,f,extra),files))
        provider=out/'Provider.v'
        text='From '+logic+' Require Import '+stem+'_goal.\n'
        for ns,mod in [('ArrayForget','array_forget_strategy_proof'),('PtrStrategy','ptr_array_strategy_proof'),('neon_array','neon_array_strategy_proof')]:text+='From '+ns+' Require Import '+mod+'.\n'
        text+='From '+prooflogic+' Require Import '+' '.join(expected)+'.\nModule Checked <: VC_Correct.\n'
        for mod in ['array_forget_strategy_proof','ptr_array_strategy_proof','neon_array_strategy_proof']:text+='Include '+mod+'.\n'
        text+=''.join('Definition '+f+' := '+f+'.checked.\n'for f in expected)+'End Checked.\n';provider.write_text(text)
        coq('main-provider-'+str(vlen),provider,extra)
        strategies=[]
        for f in [support/'array_forget_strategy_goal.v',ptrstrat/'ptr_array_strategy_goal.v',neonstrat/'neon_array_strategy_goal.v']:
            strategies+=re.findall(r'^\s*Axiom (\w+_correctness) :',f.read_text(),re.M)
        final=out/'Final.v';text='From '+logic+' Require Import '+stem+'_goal.\nFrom MainProvider'+str(vlen)+' Require Import Provider.\nFrom ArgmaxPool Require Import VlenWitness.\nModule Actual : VC_Correct := Provider.Checked.\n'
        text+=''.join('Print Assumptions Actual.'+f+'.\n'for f in expected+strategies)+'Print Assumptions contract_pre_nonempty_vlen.\n';final.write_text(text)
        coq('main-final-'+str(vlen),final,extra)
        result.append(dict(vlen=vlen,fields=len(expected),strategies=len(strategies),typed_provider=True,standard_assumptions=True,scope='Complete Bopt_fixed C body'))
    return result
