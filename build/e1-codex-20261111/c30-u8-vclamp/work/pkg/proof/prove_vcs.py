#!/usr/bin/env python3
"""Prove each generated obligation without importing generated admitted files."""
import argparse,pathlib,re,subprocess,os,json,concurrent.futures,time
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--lib-run',type=pathlib.Path,required=True);p.add_argument('--unit',type=pathlib.Path,required=True);p.add_argument('--isa',required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--names',nargs='*');p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
pkg=pathlib.Path(__file__).resolve().parents[1];out=a.out.resolve();out.mkdir(parents=True,exist_ok=False);unit=a.unit.resolve();lib=a.lib_run.resolve();root=a.repo.resolve();ns='C30Neon' if a.isa=='neon' else ('C30Spec'+a.isa[4:] if a.isa.startswith('spec') else 'C30Rvv'+a.isa[3:])
goal=(unit/'kernel_goal.v').read_text();stub=(unit/'kernel_proof_auto.v').read_text();pre=stub[:stub.index('Lemma ')];names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M)
flags=[]
for name in ['C30','C30Strategies','VektoRvv','NeonLib','u8_mixed']:flags+=['-Q',str(lib/name),name]
flags+=['-Q',str(unit),ns,'-Q',str(unit.parent/'layout'),'C30Layout'+a.isa,'-Q',str(out),'C30VC'+a.isa]
if a.names:names=[n for n in names if n in a.names]
assert (unit/'kernel_goal.vo').exists(), 'Compile the generated goal before consumers.'
ALIGN = r'''
Ltac c30_align_undef := repeat lazymatch goal with |- ?P |-- ?Q =>
 multimatch P with context[UCharArray.undef_full ?p ?n] =>
 multimatch Q with context[UCharArray.undef_full ?q ?m] =>
 tryif (constr_eq p q;constr_eq n m) then fail 0 else
   let E:=fresh in
   assert(E:UCharArray.undef_full p n=UCharArray.undef_full q m) by (f_equal;lia);
   rewrite E
 end end end.
'''
results=[]
def one(item):
 i,name=item;f=out/f'VC{i:03}.v';setup=f'unfold {name}; '
 if re.fullmatch(r'\w+_partial_solve_wit_\d+',name) and f'Definition {name}_aux' in goal: setup+=f'intro Hpure; clear Hpure; unfold {name}_aux; '
 body='Proof. '+setup+'''try left; intros;
 try unfold UndefStructPredvuint8m8_t; try unfold UndefStructPredxnn_u8_minmax_params;
 try unfold UndefStructPreduint8x16_t, UndefStructPreduint8x8_t, UndefStructPreduint16x4_t, UndefStructPreduint32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 c30_list_abs; csimpl; try c30_overwrite; c30_align_undef; c30_forget; entailer!; rewrite ?Z.sub_diag, ?Z.quot_1_r, ?Z.rem_1_r in *;
 try lia; try (apply UCharArray.undef_full_split_to_undef_full; lia). Qed.
'''
 manual=pkg/'proof/manual'/('spec' if a.isa.startswith('spec') else a.isa)/(name+'.v.inc')
 if manual.exists():body=manual.read_text()
 f.write_text(pre+'\nFrom C30 Require Import RvvFacts Fast Witness.\n'+('From C30 Require Import NeonAuto.\n' if a.isa=='neon' else '')+'Local Opaque UCharArray.mixed_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full UIntArray.full UIntArray.undef_full.\n'+ALIGN+f'Lemma proof_of_{name} : {name}.\n'+body)
 cmd=['timeout','600','prlimit','--as=34359738368','--','python3',str(pkg/'proof/coqc.py'),*flags,str(f)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=dict(os.environ,VEKTO_REPO_ROOT=str(root)))
 (out/f'VC{i:03}.log').write_text(r.stdout+r.stderr)
 audit_cmd=None
 if r.returncode==0:
  audit=out/f'VC{i:03}Audit.v';qualified=f'C30VC{a.isa}.{f.stem}.proof_of_{name}'
  audit.write_text(f'Require C30VC{a.isa}.{f.stem}.\nPrint Assumptions {qualified}.\n')
  audit_cmd=['timeout','600','prlimit','--as=34359738368','--','python3',str(pkg/'proof/coqc.py'),*flags,str(audit)]
  audit_result=subprocess.run(audit_cmd,capture_output=True,text=True,env=dict(os.environ,VEKTO_REPO_ROOT=str(root)))
  (out/f'VC{i:03}Audit.log').write_text(audit_result.stdout+audit_result.stderr)
  allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
  printed=set(re.findall(r'^([\w.]+)\s*:',audit_result.stdout,re.M)) - {'Axioms'}
  if audit_result.returncode or printed-allowed or 'addr_of_arrow_field_inv' in audit_result.stdout or audit_result.stdout.count('Axioms:')+audit_result.stdout.count('Closed under the global context')!=1:r.returncode=1
 return {'name':name,'module':f.stem,'argv':cmd,'rc':r.returncode,'audit_argv':audit_cmd,'seconds':time.monotonic()-t}
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 for r in ex.map(one,enumerate(names)):results.append(r)
s={'total':len(results),'proved':sum(r['rc']==0 for r in results),'results':results,'proof_complete':False,'jobs':a.jobs};(out/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print(s['proved'],'/',s['total'])
for r in results:
 if r['rc']!=0:print(r['name'],r['rc'])
raise SystemExit(3 if s['proved']!=s['total'] else 0)
