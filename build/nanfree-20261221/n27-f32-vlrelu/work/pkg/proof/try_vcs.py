#!/usr/bin/env python3
"""Compile generated goals and attempt obligations separately; partial runs return 3."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser(description=__doc__)
for k in ['qcp-home','base','strategies','unit','out']:ap.add_argument('--'+k,type=Path,required=True)
ap.add_argument('--finalize',action='store_true');
ap.add_argument('--only', default='.*'); ap.add_argument('--seconds',type=int,default=300);
ap.add_argument('--namespace',required=True);ap.add_argument('--jobs',type=int,default=8)
a=ap.parse_args();qh=a.qcp_home.resolve();base=a.base.resolve();sd=a.strategies.resolve();u=a.unit.resolve();out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
flags=json.loads((qh/'runtime/coq-flags.json').read_text())['flags']
extra=[x for p,ns in [(base/'VektoRvv','VektoRvv'),(base/'NeonLib','NeonLib'),(base/'C27','C27'),
        (sd,'C14Strategies'),(u,'C27Layout'),(u/'qcp',a.namespace),(out,'C27VC'),(out/'neonstrat','neon_array')] for x in ['-Q',str(p),ns]]
st={'partial':True,'whole_kernel_verified':False,'jobs':a.jobs,'commands':[]}
def run(label,argv):
    argv=['timeout',str(a.seconds),'prlimit','--as=34359738368','--',str(qh/'env-exec.sh'),*map(str,argv)]
    start=time.monotonic();p=subprocess.run(argv,cwd=out,capture_output=True,text=True)
    (out/(label+'.log')).write_text(p.stdout+p.stderr)
    item={'label':label,'argv':argv,'rc':p.returncode,'seconds':time.monotonic()-start,
          'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN))}
    st['commands'].append(item)
    return p
def coqc(label,path):return run(label,[*flags,*extra,path])
try:
    if 'Neon' in a.namespace:
        ns=out/'neonstrat';ns.mkdir()
        p=run('neon-strategy-gen',['StrategyCheck','--arch=64','--endian=little','--no-exec-info',
            '--input-file='+str(PKG/'contracts/neon/strategies/neon_array.strategies'),
            '--coq-output-dir='+str(ns),'--coq-logic-path=neon_array'])
        assert p.returncode==0
        shutil.copyfile(PKG/'contracts/neon/strategies/neon_array_strategy_proof.v',ns/'neon_array_strategy_proof.v')
        for name in ['neon_array_strategy_goal','neon_array_strategy_proof']:
            assert coqc(name,ns/(name+'.v')).returncode==0
    if (u/'Layout.v').exists(): assert coqc('layout',u/'Layout.v').returncode==0
    assert coqc('goal',u/'qcp/kernel_goal.v').returncode==0
    goal=(u/'qcp/kernel_goal.v').read_text();stub=(u/'qcp/kernel_proof_auto.v').read_text()
    preamble=stub[:stub.index('Lemma ')]
    names=[n for n in re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M) if re.fullmatch(a.only,n)]
    def one(pair):
        i,name=pair;setup=f'unfold {name}; '
        if name.endswith('_pure'):setup+='try left; '
        if name in ['test_rvv_entail_wit_1','test_neon_entail_wit_1']: setup+='right; '
        if f'Definition {name}_aux' in goal:setup+=f'intro Hpure; clear Hpure; unfold {name}_aux; '
        body='Proof. '+setup+'''pre_process;
 try unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t,
 UndefStructPredint32x4_t, UndefStructPreduint32x4_t,
 UndefStructPredvfloat32m8_t, UndefStructPredvint32m8_t, UndefStructPredvbool4_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 c27_fields; c27_offsets;
 try pose proof (Z.quot_rem batch 4 ltac:(lia)) as Hbatchqr;
 try pose proof (Z.rem_bound_pos batch 4 ltac:(lia) ltac:(lia)) as Hbatchrem;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as Hpreqr;
 try pose proof (Z.rem_bound_pos batch_pre 4 ltac:(lia) ltac:(lia)) as Hprerem;
 entailer!; rewrite ?Z.sub_diag in *;
 rewrite ?Z.rem_0_l, ?Z.quot_0_l in *;
 try change (4 <> 0)%Z; try lia;
 try (apply Z.quot_pos; lia);
 try (apply FloatArray.undef_full_split_to_undef_full; lia);
 try (apply split_undef_at; lia);
 try apply UIntArray.full_to_undef_full;
 try (apply forget_overlap_tail_v; lia).
Qed.
'''
        body=body.replace('try unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t,\n UndefStructPredint32x4_t, UndefStructPreduint32x4_t,\n UndefStructPredvfloat32m8_t, UndefStructPredvint32m8_t, UndefStructPredvbool4_t;', ('; '.join('try unfold '+n for n in re.findall(r'Definition (UndefStructPred\w+)', (u/'Layout.v').read_text() if (u/'Layout.v').exists() else '')) or 'idtac')+';')
        if 'Neon' in a.namespace:
            body=body.replace(' entailer!;', ''' try assert (Htailtwo : 2 <= batch ÷ 4) by (apply tail_bit8_count; lia || assumption);
 try assert (Htailthree : 1 <= batch ÷ 4-2) by (apply tail_both_count; lia || assumption);
 entailer!;''')
        manual=PKG/'proof/manual'/(name+'.v.inc')
        if manual.exists():body=manual.read_text().replace('@N@',str(int(re.search(r'[0-9]+$',a.namespace)[0])//4) if re.search(r'[0-9]+$',a.namespace) else '0')
        path=out/f'VC{i:03}.v'
        path.write_text(preamble+'\nFrom C27 Require Import Numeric Memory Tactics Observation CompareMemory.\n'+('From C27 Require Import Neon NeonMemory.\n' if ('Neon' in a.namespace or 'Spec' in a.namespace) else '')+f'Lemma proof_of_{name} : {name}.\n'+body)
        p=coqc(f'VC{i:03}',path)
        return {'name':name,'module':path.stem,'rc':p.returncode}
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:st['obligations']=list(pool.map(one,enumerate(names)))
    st['proved']=sum(t['rc']==0 for t in st['obligations']);st['total']=len(names)
    if a.finalize and a.only=='.*' and st['proved']==st['total']:
        imports='From '+a.namespace+' Require Import kernel_goal.\n'
        imports+='From C27VC Require Import '+' '.join(r['module'] for r in st['obligations'])+'.\n'
        imports+='From C14Strategies Require Import c14_array_strategy_proof.\n'
        if 'Spec' in a.namespace: imports+='From C14Strategies Require Import c27_compare_array_strategy_proof.\n'
        if 'Neon' in a.namespace: imports+='From neon_array Require Import neon_array_strategy_proof.\n'
        text=imports+'Module Checked : VC_Correct.\nInclude c14_array_strategy_proof.\n'
        if 'Spec' in a.namespace:text+='Include c27_compare_array_strategy_proof.\n'
        if 'Neon' in a.namespace:text+='Include neon_array_strategy_proof.\n'
        text+='\n'.join('Include '+r['module']+'.' for r in st['obligations'])+'\nEnd Checked.\n'
        (out/'Final.v').write_text(text)
        assert coqc('final',out/'Final.v').returncode==0
        checks=['Require C27VC.Final.']
        checks+=['Print Assumptions C27VC.Final.Checked.proof_of_'+r['name']+'.' for r in st['obligations']]
        checks+=[f'Print Assumptions C27VC.Final.Checked.c14_array_strategy{i}_correctness.' for i in range(1,15)]
        if 'Spec' in a.namespace:checks+=[f'Print Assumptions C27VC.Final.Checked.c27_compare_array_strategy{i}_correctness.' for i in range(1,5)]
        if 'Neon' in a.namespace:checks+=[f'Print Assumptions C27VC.Final.Checked.neon_array_strategy{i}_correctness.' for i in range(1,11)]
        (out/'Assumptions.v').write_text('\n'.join(checks)+'\n')
        audit=coqc('assumptions',out/'Assumptions.v');assert audit.returncode==0
        allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
        found=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',audit.stdout,re.M))-{'Axioms'}
        st['unknown_assumptions']=sorted(found-allowed)
        assert not st['unknown_assumptions'], st['unknown_assumptions']
        assert 'addr_of_arrow_field_inv' not in audit.stdout+audit.stderr
        st['body_verified']=True
    print(st['proved'],'/',st['total'],'compiled; body_verified='+str(st.get('body_verified',False)))
finally:
    (out/'status.json').write_text(json.dumps(st,indent=2)+'\n')
sys.exit(3)
