#!/usr/bin/env python3
"""Generate StrategyCheck goals and compile actual reliable strategy proofs."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--support-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args();sup=a.support_dir.resolve();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
    root=Path(json.loads((PKG/'ledger.json').read_text())['tools']['repo_root'])
    tool=root/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck'
    cmd=[root/'.local/qcp/env-exec.sh',tool,'--arch=64','--endian=little','--input-file='+str(PKG/'proof/strategies/qs8_array.strategies'),
         '--coq-output-dir='+str(rd),'--coq-logic-path=qs8_array']
    r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=60)
    (rd/'generate.log').write_bytes(r.stdout+r.stderr);assert r.returncode==0
    old=(PKG/'proof/strategies/qs8_array_strategy_proof.v').read_text()
    bodies={int(n):b for n,b in re.findall(r'Lemma qs8_array_strategy(\d+)_correctness : .*?\.\nProof\.(.*?)Qed\.',old,re.S)}
    for n in [21,22,25]:bodies[n]=bodies[n].replace('subst q.','')
    common='pre_process_default. '
    for n in [51,52]:bodies[n]=common+'Intros_p H1. subst. rewrite <- byte_array_undef_cast. cancel.'
    bodies[53]=common+'Intros_p H1. Intros_p H2. subst. unfold signed_bytes. sep_apply (byte_array_unsigned_signed p m v). cancel.'
    for n in [54,55,60]:bodies[n]=common+'Intros_p H1. Intros_p H2. subst. cancel.'
    bodies[61]=common+'Intros_p H1. Intros_p H2. subst. rewrite <- byte_array_undef_cast. cancel.'
    bodies[56]=common+'Intros_p H1. Intros_p H2. subst. rewrite CharArray.full_empty. entailer!.'
    for n in [29,57,58,59]:
        cast=''
        if n in [58,59]:cast+='sep_apply (byte_array_unsigned_signed p n1 l1). '
        if n in [57,58]:cast+='sep_apply (byte_array_unsigned_signed (p+n1*sizeof(CHAR)) n2 l2). '
        l1='(signed_bytes l1)' if n in [58,59] else 'l1'
        l2='(signed_bytes l2)' if n in [57,58] else 'l2'
        bodies[n]=common+'subst q. '+cast+('rewrite logic_equiv_sepcon_comm at 1. ' if n==58 else '')+'pose proof (CharArray.full_merge_to_full p n1 (n1+n2) '+l1+' '+l2+') as HM. replace (n1+n2-n1) with n2 in HM by lia. unfold signed_bytes in *. sep_apply_l_atomic HM. - dump_pre_spatial. lia. - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.'
    generated=(rd/'qs8_array_strategy_goal.v').read_text()
    ids=[int(x) for x in re.findall(r'^Definition qs8_array_strategy(\d+) :=',generated,re.M)]
    head=old[:old.index('Lemma ')].replace('From Qs8Strategy','From qs8_array')+'\nRequire Import ByteBridge.\n'
    proof=head+'\n'.join('Lemma qs8_array_strategy%d_correctness : qs8_array_strategy%d.\nProof. %s Qed.\n'%(i,i,bodies[i]) for i in ids)
    proof+='\n'+'\n'.join('Print Assumptions qs8_array_strategy%d_correctness.'%i for i in ids)+'\n'
    (rd/'qs8_array_strategy_proof.v').write_text(proof)
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    records=[dict(argv=list(map(str,cmd)),rc=r.returncode)]
    for name in ['qs8_array_strategy_goal','qs8_array_strategy_proof']:
        cmd=[*map(str,['timeout','300','prlimit','--as=34359738368',root/'.local/qcp/env-exec.sh',*flags,'-Q',sup,'','-Q',sup/'neon','NeonLib','-Q',sup/'rvv','VektoRvv','-Q',rd,'qs8_array',rd/(name+'.v')])]
        r=subprocess.run(cmd,capture_output=True,timeout=310)
        (rd/(name+'.log')).write_bytes(r.stdout+r.stderr);records.append(dict(argv=cmd,rc=r.returncode))
        if r.returncode:break
    st=dict(commands=records,passed=len(records)==3 and all(x['rc']==0 for x in records),strategies=ids)
    (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n');print(st['passed'])
    return 0 if st['passed'] else 1

if __name__=='__main__':sys.exit(main())
