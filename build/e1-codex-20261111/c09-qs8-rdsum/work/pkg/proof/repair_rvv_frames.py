#!/usr/bin/env python3
"""Development replay: only pending frame obligations, with abstracted list terms (W22 gen_lists)."""
import argparse,concurrent.futures as cf,json,re,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);args=a.parse_args();assert args.jobs==32;D=Path(args.proof_dir).resolve();S=json.loads((D/'status.json').read_text());cmd0=S['records'][0]['command'];prefix=cmd0[:-1];prefix[prefix.index('timeout')+1]='180'
records=[];files=[]
pre='''Ltac gen_lists := repeat (match goal with
 | |- context[UIntArray.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v
 | |- context[UShortArray.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v
 | |- context[UCharArray.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v
 | |- context[IntArray.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v
 | |- context[CharArray.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v end).
Ltac get_lengths := repeat match goal with
 | |- ?P |-- _ => match P with
   | context[UIntArray.full ?p ?n ?l] =>
     assert_fails(match goal with H:Zlength l=n |- _=>idtac end);
     prop_apply(UIntArray.full_Zlength p n l);let H:=fresh "length_fact" in Intros_p H
   | context[UShortArray.full ?p ?n ?l] =>
     assert_fails(match goal with H:Zlength l=n |- _=>idtac end);
     prop_apply(UShortArray.full_Zlength p n l);let H:=fresh "length_fact" in Intros_p H
   | context[UCharArray.full ?p ?n ?l] =>
     assert_fails(match goal with H:Zlength l=n |- _=>idtac end);
     prop_apply(UCharArray.full_Zlength p n l);let H:=fresh "length_fact" in Intros_p H
   | context[IntArray.full ?p ?n ?l] =>
     assert_fails(match goal with H:Zlength l=n |- _=>idtac end);
     prop_apply(IntArray.full_Zlength p n l);let H:=fresh "length_fact" in Intros_p H
   | context[CharArray.full ?p ?n ?l] =>
     assert_fails(match goal with H:Zlength l=n |- _=>idtac end);
     prop_apply(CharArray.full_Zlength p n l);let H:=fresh "length_fact" in Intros_p H
   end end.
'''
for r in S['records']:
 if not r['file'].startswith('auto_') or r['rc']==0:continue
 src=(D/r['file']).read_text();m=re.search(r'Lemma (\w+) : (\w+)\.',src);name,g=m.groups()
 if '_partial_solve_' not in g or g.endswith('_pure'):continue
 header=src[:src.index('Lemma ')]+pre
 f='length_'+r['file'];files.append(f)
 proof=f'unfold {g}; intros _; unfold {g}_aux; intros; unfold Types.UndefStructPredvint8m2_t, Types.UndefStructPredvint16m4_t, Types.UndefStructPredvint32m8_t in *; gen_lists; get_lengths; entailer_with ltac:(lia).'
 (D/f).write_text(header+f'Lemma {name} : {g}.\nProof. {proof} Qed.\nPrint Assumptions {name}.\n')
def run(f):
 cmd=[*prefix,f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(Path(f).stem+'.log')).write_text(r.stdout+r.stderr);item=dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t);records.append(item);print(f,r.returncode,flush=True)
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:list(ex.map(run,files))
(D/'length-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n')
raise SystemExit(3)
