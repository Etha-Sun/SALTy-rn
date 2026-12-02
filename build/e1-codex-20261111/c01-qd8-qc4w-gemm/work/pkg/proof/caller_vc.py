#!/usr/bin/env python3
"""Check caller VCs under the public callee contracts; body closure remains separate."""
import argparse,json,pathlib,re,shutil,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);ap.add_argument('--prepared-models',type=pathlib.Path);a=ap.parse_args();assert a.jobs==32
 rd=a.run_dir.resolve();rd.mkdir(parents=True);root=pathlib.Path(json.loads((P/'ledger.json').read_text())['tools']['repo_root'])
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,scope='caller under public contracts; actual callee-body closure required separately',passed=False,commands=[])
 def run(cmd,cwd,tag):
  cmd=list(map(str,cmd));r=subprocess.run(cmd,cwd=cwd,capture_output=True,timeout=1800);(rd/(tag+'.log')).write_bytes(r.stdout+r.stderr);st['commands'].append(dict(argv=cmd,cwd=str(cwd),rc=r.returncode));assert r.returncode==0,(tag,r.returncode)
 try:
  if a.prepared_models:
   src=a.prepared_models.resolve();assert json.loads((src/'status.json').read_text())['passed']
   for f in (P/'proof/coq').glob('*.v'):
    if (src/f.name).exists():assert f.read_bytes()==(src/f.name).read_bytes(),f
   shutil.copytree(src,rd/'models');st['prepared_models']=str(src)
  else:run([sys.executable,P/'proof/model_check.py','--jobs','32','--run-dir',rd/'models'],P,'models')
  run([sys.executable,P/'proof/caller_generate.py','--jobs','32','--run-dir',rd/'qcp'],P,'generate')
  flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  d=rd/'qcp/out';base=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh']+flags+['-Q',rd/'models','','-Q',rd/'models/QC4W','QC4W','-Q',rd/'models/Qd8Phase','Qd8Phase','-Q',rd/'models/VektoRvv','VektoRvv','-Q',rd/'models/NeonLib','NeonLib','-Q',d,'Qd8Caller']
  run(base+['unit_goal.v'],d,'goal')
  goal=(d/'unit_goal.v').read_text();auto=(d/'unit_proof_auto.v').read_text();fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',goal,re.M)
  body=auto[:auto.index('Lemma ')]+'\nRequire Import VectorModel.\n'
  for name,prop in fields:
   if '_return_' in prop:
    tac='left;intros;sep_apply(common_reference_outputs left_pre right_pre (output_extent nc_pre cn_stride_pre) (reference_output nc_pre cn_stride_pre (reference_values kc_pre nc_pre zp A Ps inv lo hi) O0));Intros L R;Exists L R;entailer!'
   else:
    tac='try left;pre_process_default;subst;unfold domain,capacity in *;entailer!;try lia;try tauto'
   unfold=prop+(', '+prop+'_aux' if 'Definition '+prop+'_aux :=' in goal else '')
   body+='Lemma %s : %s.\nProof. unfold %s; %s. Qed.\n'%(name,prop,unfold,tac)
  body+='Module Checked : VC_Correct.\n'
  for name,_ in fields:body+=' Definition %s := %s.\n'%(name,name)
  body+='End Checked.\n'
  for name,_ in fields:body+='Print Assumptions %s.\n'%name
  (d/'Checked.v').write_text(body);run(base+['Checked.v'],d,'checked')
  allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
  aliases={x.split('.')[-1]:x for x in allowed if x.startswith('CNotation.')};aliases['eval_addr']='SeparationLogic.Snaive_C_Rules64.eval_addr'
  report=(rd/'checked.log').read_text();assert report.count('Axioms:')+report.count('Closed under the global context')==len(fields)
  axs=set(re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",report,re.M))-{'Axioms'};axs={aliases.get(x,x) for x in axs};assert axs<=allowed,sorted(axs-allowed);assert 'addr_of_arrow_field_inv' not in report
  st.update(passed=True,fields=len(fields),assumptions=sorted(axs));print('PASS caller VCs under callee contracts (not kernel proof)')
 finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':main()
