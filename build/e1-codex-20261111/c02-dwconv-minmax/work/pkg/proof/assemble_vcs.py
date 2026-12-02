#!/usr/bin/env python3
"""Instantiate actual VC_Correct only from a complete checked profile inventory."""
import argparse,json,pathlib,re,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--vcs',required=True);p.add_argument('--isa',nargs='+',default=['neon','rvv128','rvv256','rvv512']);a=p.parse_args()
root=pathlib.Path(a.vcs).resolve();status=json.loads((root/'status.json').read_text())
package=pathlib.Path(__file__).resolve().parents[1];records=[]
for isa in a.isa:
 ns={'neon':'Neon','rvv128':'Rvv128','rvv256':'Rvv256','rvv512':'Rvv512'}[isa]
 fields=json.loads((package/'proof/profiles'/isa/'vcs/fields.json').read_text())
 selected=[x for x in status['records']if x['isa']==isa]
 assert len(selected)==len(fields) and all(x['rc']==0 for x in selected), 'complete successful inventory required'
 assert {x['name']for x in selected}=={x['name']for x in fields}
 directory=root/isa
 for x in fields:
  source=(directory/x['file']).read_text()
  assert not re.search(r'\b(?:Abort|Admitted|admit)\b',source)
  assert 'Print Assumptions proof_of_'+x['name']+'.' in source
  assert re.search(r'\bQed\.',source)
 imports='From VC'+ns+' Require Import '+' '.join(x['file'][:-2]for x in fields)+'.\n'
 source='From Dwconv Require Import dw_maps_strategy_proof.\nFrom Dwconv'+ns+' Require Import kernel_goal.\n'+imports
 source+='Module Checked : Dwconv'+ns+'.kernel_goal.VC_Correct.\nInclude Dwconv.dw_maps_strategy_proof.CheckedMaps.\n'
 for x in fields:source+='Definition proof_of_'+x['name']+' := VC'+ns+'.'+x['file'][:-2]+'.proof_of_'+x['name']+'.\n'
 source+='End Checked.\n'
 # One conjunction covers every field while traversing shared dependencies once.
 aggregate='I'
 for x in reversed(fields):aggregate='conj Checked.proof_of_'+x['name']+' ('+aggregate+')'
 source+='Definition checked_all_fields := '+aggregate+'.\nPrint Assumptions checked_all_fields.\n'
 final=directory/'Final.v';final.write_text(source)
 cmd=selected[0]['argv'][:-1]+[str(final)];cmd[1]='--as=34359738368';cmd[3]='600';start=time.time()
 print(isa,'checking complete VC_Correct',flush=True)
 with (directory/'Final.log').open('wb') as log:
  result=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
 records.append(dict(isa=isa,fields=len(fields),argv=cmd,rc=result.returncode,seconds=time.time()-start))
 print(isa,'VC_Correct',result.returncode,flush=True)
 if result.returncode:break
passed=len(records)==len(a.isa)and all(x['rc']==0 for x in records)
(root/'assembly-status.json').write_text(json.dumps(dict(records=records,passed=passed,whole_package_verified=False),indent=2)+'\n')
raise SystemExit(0 if passed else 1)
