#!/usr/bin/env python3
"""Compile current IGEMM goals and check applications of audited partial lemmas."""
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
from reuse_actual_neon import definitions,fingerprint
P=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--generation-dir',type=Path,required=True);ap.add_argument('--replay-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32
 G=a.generation_dir.resolve();R=a.replay_dir.resolve();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);generated=json.loads((G/'generation-status.json').read_text());assert generated['qcp_rc']==0
 target=json.loads((P/'proof/generation-targets.json').read_text())['neon-igemm-functional'];unit=G/'unit.c';assert sha(unit)==generated['unit_sha256']==target['unit_sha256']
 bundle=P/'proof/reuse-igemm';manifest=json.loads((bundle/'manifest.json').read_text());basis_path=R/('status.json'if(R/'status.json').exists()else'prepared-status.json');basis=json.loads(basis_path.read_text())
 for m,e in manifest['modules'].items():
  assert basis['modules'][m]['sha256']==e['sha256'];assert sha(bundle/e['source'])==e['sha256']
 text=(G/'goal/unit_goal.v').read_text();oldtext=(bundle/'coq/C03IgemmActual/unit_goal.v').read_text();newdefs=definitions(text);olddefs=definitions(oldtext);fields=re.findall(r'^Axiom (proof_of_\w+) : (test_neon_\w+)\.',text,re.M);assert fields
 ns='C03IgemmNew';marker='(*----- Function test_neon -----*)';adapted=text.replace(marker,'From '+ns+' Require Import Layouts.\n'+marker,1);assert adapted.replace('From '+ns+' Require Import Layouts.\n','',1)==text
 (D/'original_goal.v.txt').write_text(text);(D/'unit_goal.v').write_text(adapted);shutil.copyfile(bundle/'coq/C03IgemmActual/Layouts.v',D/'Layouts.v')
 base=basis['base_argv']+['-Q',str(D),ns];state=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=3,partial=True,formal_complete=False,scope='checked field connections for the current IGEMM A body; callers and Bopt remain separate',unit_sha256=sha(unit),goal_sha256=sha(G/'goal/unit_goal.v'),base_argv=base,fields=[p for _,p in fields],compiled=[],failed=[],unmapped=[],commands=[],mapping={},bundle_manifest_sha256=sha(bundle/'manifest.json'));start=time.monotonic()
 def save():
  state['seconds']=time.monotonic()-start;tmp=D/'status.json.tmp';tmp.write_text(json.dumps(state,indent=2)+'\n');tmp.replace(D/'status.json')
 def run(file,limit=240):
  cmd=base[:];cmd[cmd.index('/usr/bin/timeout')+2]=str(limit);cmd+=[str(file)];tick=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit+30);rc,log=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,log=124,((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
  logpath=D/(file.stem+'.log');logpath.write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-tick,log=logpath.name)
 save()
 for name in ['Layouts','unit_goal']:
  r=run(D/(name+'.v'),600);state['commands'].append(r);save()
  if r['rc']!=0:state.update(rc=1,error='goal compilation '+name);save();return 1
 # Wait only for this bounded source replay, never treat a partial status as passed.
 deadline=time.monotonic()+1200
 while True:
  try:basis=json.loads((R/'status.json').read_text())
  except (FileNotFoundError,json.JSONDecodeError):basis={}
  if basis.get('replay_passed'):break
  assert not basis.get('failed'),basis.get('failed')
  if time.monotonic()>deadline:state.update(rc=1,error='bounded prerequisite replay wait expired');save();return 1
  time.sleep(10)
 index={}
 for prop,constant in manifest['fields'].items():index.setdefault(fingerprint(prop,olddefs),[]).append(prop)
 selected=[]
 for proof,prop in fields:
  matches=index.get(fingerprint(prop,newdefs),[])
  old=next((p for p in matches if p==prop),matches[0]if matches else None)
  mode='conversion'if old else'application'
  if old is None and prop in manifest['fields']:old=prop
  if old is None:state['unmapped'].append(prop);continue
  record=dict(old_prop=old,old_constant=manifest['fields'][old],mode=mode);state['mapping'][prop]=record;selected.append((proof,prop,record))
 save()
 def one(item):
  proof,prop,m=item;constant=m['old_constant'];module=constant.rsplit('.',1)[0];file=D/('VC_'+prop+'.v');header='Require Import '+ns+'.unit_goal.\nRequire '+module+'.\n'
  if m['mode']=='conversion':source=header+'Definition '+proof+' : '+ns+'.unit_goal.'+prop+' := '+constant+'.\n'
  else:
   source=header+'Lemma '+proof+' : '+ns+'.unit_goal.'+prop+'.\nProof.\n'
   source+='unfold '+ns+'.unit_goal.'+prop+'.\npose proof '+constant+' as Hreuse.\nunfold C03IgemmActual.unit_goal.'+m['old_prop']+' in Hreuse.\n'
   source+='''lazymatch type of Hreuse with
 | or _ _ => destruct Hreuse as [Hreuse|Hreuse]
 | _ => idtac
 end;
 first [solve [intros; eapply Hreuse; eauto 6]
       |solve [left; intros; eapply Hreuse; eauto 6]
       |solve [right; intros; eapply Hreuse; eauto 6]].
Qed.
'''
  file.write_text(source+'Set Printing All.\nPrint Assumptions '+proof+'.\n');return prop,run(file)
 with cf.ThreadPoolExecutor(max_workers=32)as pool:
  for prop,r in pool.map(one,selected):state['commands'].append(r);state['compiled'if r['rc']==0 else'failed'].append(prop);save()
 state['pending']=sorted(set(state['fields'])-set(state['compiled']));state['internal_body_fields_closed']=not state['pending'];save();print('current actual fields',len(fields),'closed',len(state['compiled']),'pending',len(state['pending']));return 3
if __name__=='__main__':sys.exit(main())
