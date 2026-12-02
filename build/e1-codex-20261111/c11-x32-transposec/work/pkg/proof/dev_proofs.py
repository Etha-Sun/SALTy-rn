#!/usr/bin/env python3
"""Check real NEON VC fields with bounded Coq processes; no admitted proofs.
This development pass reports every selected result and is not the final gate.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',required=True,type=int)
    ap.add_argument('--run-dir',required=True,type=Path)
    ap.add_argument('--goals',required=True,type=Path)
    ap.add_argument('--limit',type=int)
    ap.add_argument('--coqc-timeout',type=int,default=180)
    ap.add_argument('--coqc-memory-gib',type=int,choices=[16,32],default=32)
    ap.add_argument('--split',action='store_true',help='development split goals; no closure credit')
    ap.add_argument('--select',default='')
    ap.add_argument('--exclude',default='')
    a=ap.parse_args();assert a.jobs==32
    d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
    for n in ['NeonLib','XtRvv','Neon','Vc','ProofSources']:(d/n).mkdir()
    for p in (PKG/'proof/neon-proofs').glob('*.vpart'):shutil.copyfile(p,d/'ProofSources'/p.name)
    shutil.copyfile(PKG/'contracts/unified/neon/NeonLib.v',d/'NeonLib/NeonLib.v')
    for p in (PKG/'proof/coq/XtRvv').glob('*.v'):shutil.copyfile(p,d/'XtRvv'/p.name)
    shutil.copyfile(a.goals/'neon_goal.v',d/'Neon/neon_goal.v')
    root=toolchain_root();flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
    for n in ['NeonLib','XtRvv','Neon','Vc']:flags+=['-Q',str(d/n),n]
    env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env.get('PATH','')
    status=dict(command=sys.argv,jobs=a.jobs,coqc_timeout=a.coqc_timeout,coqc_memory_gib=a.coqc_memory_gib,rc=1,partial=True,scope='Development VC attempts; not kernel closure',dependencies=[],proofs=[])
    def compile(p,seconds=None):
        seconds=a.coqc_timeout if seconds is None else seconds
        cmd=['prlimit','--as='+str(a.coqc_memory_gib*1024**3),'--','timeout',str(seconds),*flags,str(p)]
        t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True)
        log=d/(p.stem+'.log');log.write_text(r.stdout+r.stderr)
        return dict(name=p.stem,command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3),log=str(log))
    deps=[d/'NeonLib/NeonLib.v',*[d/f'XtRvv/{n}.v' for n in ['NeonModel','ObjectWindow','HelperFacts','Bits','Arith','Geometry','Memory','Phases','StoreTactics','EntryTactics','WordValues','GridPhase','TileValues','RowTactics','ByteBridge','TailValues','TailTactics','TailPhaseTactics','ColumnArithmetic']],d/'Neon/neon_goal.v']
    for p in deps:
        r=compile(p,600);status['dependencies'].append(r)
        if r['rc']:
            (d/'status.json').write_text(json.dumps(status,indent=2)+'\n');print('dependency failed:',p);return 1
    text=(d/'Neon/neon_goal.v').read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',text)
    names=([n for n in re.findall(r'Definition (test_neon_\w+) :=',text) if 'split_goal' in n] if a.split else [n for n,_ in fields if n.startswith('test_neon_')])
    if a.select:names=[n for n in names if re.search(a.select,n)]
    if a.exclude:names=[n for n in names if not re.search(a.exclude,n)]
    if a.limit:names=names[:a.limit]
    status['all_neon_fields']=sum(n.startswith('test_neon_') for n,_ in fields)
    status['selected_fields']=names
    header='''From Coq Require Import ZArith List Lia String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From Neon Require Import neon_goal.
From XtRvv Require Import NeonModel ObjectWindow HelperFacts Bits Arith Geometry Memory Phases StoreTactics EntryTactics WordValues GridPhase TileValues RowTactics ByteBridge TailValues TailTactics TailPhaseTactics ColumnArithmetic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac split_rhs := lazymatch goal with |- derivable1 ?P (andp ?A ?B) => refine (_derivable1_andp_intros P A B _ _); [split_rhs | split_rhs] | _ => idtac end.
Ltac main_pure s1 s2 b1 b2 := first [reflexivity | lia | (vc_pure s1 s2 b1 b2) | (vc_pt s1 s2 b1 b2) | (vc_zmul s1 s2 b1 b2)].
'''
    files=[]
    for n in names:
        p=d/'Vc'/(n+'.v')
        prep='try unfold UndefStructPreduint32x2_t, UndefStructPreduint32x2x2_t in *; csimpl;'
        body=f' unfold {n}.\n first [solve [left; intros; {prep} entailer!; main_pure IS OS BH BW] | solve [right; intros; {prep} entailer!; main_pure IS OS BH BW] | solve [intros; {prep} entailer!; main_pure IS OS BH BW] | solve [vc_auto]].\n'
        if re.fullmatch(r'test_neon_partial_solve_wit_[0-9]+',n) and f'Definition {n}_aux :=' in text:
            body=f' unfold {n}. intros Hpure. unfold {n}_aux. intros. clear Hpure. {prep} entailer!; main_pure IS OS BH BW.\n'
        if n in ['test_neon_partial_solve_wit_36_pure','test_neon_partial_solve_wit_39_pure','test_neon_partial_solve_wit_36','test_neon_partial_solve_wit_39','test_neon_partial_solve_wit_56','test_neon_partial_solve_wit_57']:
            second='_39' in n
            row='(bh-1)' if second else 'bh'
            pointer='i1' if second else 'i0'
            offset='(BH-bh+1)' if second else '(BH-bh)'
            start=(f'unfold {n}. left. intros.' if n.endswith('_pure') else f'unfold {n}. intros Hpure. unfold {n}_aux. intros. clear Hpure. {prep}')
            body=start+f'''
  vc_quot.
  pose proof (xt_input_geometry BW BH IS block_width {row} PI
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia)) as [Hidx [Hend Hptr]].
  match goal with
  | Hi : {pointer} = unsigned_last_nbits ?e 64 |- _ =>
    let Hor := fresh "Hpointer_original" in pose proof Hi as Hor;
    replace e with (PI+8*((BW+1)/2-(block_width+1)/2)+{offset}*IS) in Hi by ring;
    replace {offset} with (BH-{row}) in Hi by ring;
    rewrite Hptr in Hi
  end.
  vc_sz.
  split_rhs.
  all: first [solve [match goal with |- _ |-- coq_prop _ => unfold derivable1,coq_prop;intros; first [assumption | reflexivity | lia | ring] end] | solve [match goal with |- context [UIntArray.undef_full ?p 2 ** UIntArray.full ?b ?n ?L] => rewrite (logic_equiv_sepcon_comm (UIntArray.undef_full p 2) (UIntArray.full b n L)) at 1; apply derivable1_refl end]].
'''
        if n in ['test_neon_partial_solve_wit_36_pure','test_neon_partial_solve_wit_39_pure']:
            body=body[:body.index('  vc_sz.')]+'  vc_sz. entailer!; lia.\n'
        if n=='test_neon_partial_solve_wit_56':
            body=body.replace('  split_rhs.', '  try subst BH.\n  split_rhs.')
        custom=d/'ProofSources'/(n+'.vpart')
        if custom.is_file():body=custom.read_text()
        p.write_text(header+f'Lemma proof : {n}.\nProof.\n'+body+'Qed.\nPrint Assumptions proof.\n')
        files.append(p)
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        futures=[pool.submit(compile,p) for p in files]
        for f in as_completed(futures):
            r=f.result();status['proofs'].append(r)
            (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
            print(r['name'],r['rc'],r['seconds'],flush=True)
    status['proved']=sum(r['rc']==0 for r in status['proofs'])
    status['rc']=3 if status['proved']==len(names) else 1
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    return status['rc']
if __name__=='__main__':raise SystemExit(main())
