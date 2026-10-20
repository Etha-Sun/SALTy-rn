"""Read-only audit of all nine frozen Typed pointer goals and proof-script leaves."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[3]
BASE=Path(__file__).resolve().parent
NEW=BASE/'rvv-address-pilot-v03';OLD=BASE/'rvv-address-pilot-v02'
OUT=NEW/'pointer-review.json'
assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
runs={}
for name in ['controls01','pointers01','root02']:
 folder=NEW/'diagnostics'/name; result=load(folder/'result.json');snapshot=load(folder/'inputs.json')
 assert result['exit']==0 and result['inputs_unchanged'] and not result['execution_errors']
 assert all(sha(p)==v for p,v in snapshot.items())
 runs[name]={'result':result,'snapshot_files':len(snapshot),'all_current_hashes_match_before':True,'raw_sha256':sha(folder/'raw.json'),'log_sha256':sha(folder/'run.log'),'snapshot_sha256':sha(folder/'inputs.json'),'command_sha256':sha(folder/'command.json')}
assert runs['controls01']['result']['accepted']
newraw=load(NEW/'diagnostics/pointers01/raw.json');oldraw=load(OLD/'diagnostics/pointers01/raw.json')
identity=lambda g:(g['goal'],g['property'],g['function'],g['line'],g['smoke'],Path(g['file']).name)
assert len(newraw)==len(oldraw)==9 and len({identity(g) for g in newraw})==9 and {identity(g) for g in newraw}=={identity(g) for g in oldraw}
assert all(g['passed'] and g['verdict']=='valid' for g in newraw)
lock=load(NEW/'model-lock.json')['files'];oldlock=load(OLD/'model-lock.json')['files']
original=ROOT.parent/'shim-c/experiments/shim-c-v2/handoff-model-front'
base_lock={str(Path(k) if Path(k).is_absolute() else original.parents[2]/k):v for k,v in load(original/'float_model_lock.json')['files'].items()}
assert len(base_lock)==9975 and all(lock[k]==v and sha(k)==v for k,v in base_lock.items())
assert all(sha(k)==v for k,v in lock.items())
assert {k.replace('/rvv-address-pilot-v03/','/rvv-address-pilot-v02/'):v for k,v in lock.items()}==oldlock
for name in ['controls01','pointers01','root02']:
 snapshot=load(NEW/'diagnostics'/name/'inputs.json');assert all(snapshot[k]==v for k,v in lock.items())
plain={}
for p in sorted((NEW/'draft/plain').iterdir()):
 if p.suffix in {'.c','.h'}:plain[p.name]={'same_bytes_as_v02':p.read_bytes()==(OLD/'draft/plain'/p.name).read_bytes(),'sha256':sha(p)}
assert len(plain)==7 and all(x['same_bytes_as_v02'] for x in plain.values())
runners={name:{'same_bytes_as_v02':sha(NEW/name)==sha(OLD/name),'sha256':sha(NEW/name)} for name in ['diagnose.py','frama_c.py','replay_v10.py','modular_v10.py']}
assert all(x['same_bytes_as_v02'] for x in runners.values())
proofs=[]
for proof_run in ['pointers01','root02']:
 replay_raw=load(NEW/'diagnostics'/proof_run/'raw.json')
 assert len(replay_raw)==9 and {identity(g) for g in replay_raw}=={identity(g) for g in newraw}
 assert all(g['passed'] and g['verdict']=='valid' for g in replay_raw)
 for g in replay_raw:
  script=NEW/'diagnostics'/proof_run/'session/script'/(g['goal'].removeprefix('typed_raw_fma_')+'.json')
  nodes=load(script);steps=[];leaves=[]
  def walk(node,depth=0):
   assert isinstance(node,dict)
   if 'tactic' in node:
    assert node['tactic'] in ['Wp.clear','Wp.unfold'] and isinstance(node['select'],dict)
    steps.append({'tactic':node['tactic'],'header':node.get('header'),'select':node['select'],'depth':depth})
    children=node.get('children');assert isinstance(children,dict) and len(children)==1
    child_nodes=next(iter(children.values()));assert isinstance(child_nodes,list) and len(child_nodes)==1
    walk(child_nodes[0],depth+1)
   else:
    assert node.get('verdict')=='valid' and node.get('prover') in ['CVC5:1.2.1','Z3:4.12.5','Qed']
    leaves.append(node)
  assert len(nodes)==1;walk(nodes[0])
  assert len(steps)==g['tactics'] and len(leaves)==1
  for step in steps:
   target=' '.join(step['select'].get('target','').split())
   if step['tactic']=='Wp.clear':
    assert ('forall ' in target or bool(re.search(r'\((valid_rd|valid_rw|separated|linked|framed|is_sint32_chunk|is_uint32_chunk|is_uint64_chunk)\s',target))),target
   else:assert re.search(r'\(shift_uint32\s',target),target
  proofs.append({'run':proof_run,'goal':g['goal'],'raw':g,'script_sha256':sha(script),'script_path':str(script.relative_to(ROOT)),'tactic_count':len(steps),'single_branch_at_every_tactic':True,'all_leaves_valid':True,'leaf':leaves[0],'steps':steps})
report={'passed':True,'scope':'Nine existing pointer VCs of an explicitly modified RVV-only C pilot, not full RVV/body/kernel proof. No old and new runs combined.','auditor_sha256':sha(Path(__file__)),'same_nine_goal_identities_as_v02':True,'goal_identity_fields':['goal','property','function','line','smoke','file basename'],'runs':runs,'base_model_files':9975,'base_model_all_preserved_and_current_hash_match':True,'candidate_model_lock_files':len(lock),'model_lock_delta':'Only the byte-identical candidate frontend launcher path v02 -> v03; original 9975 files and six extra audit/launcher pins retained.','plain_C_H_files':plain,'runners':runners,'packaging_audit_sha256':sha(NEW/'packaging-audit.json'),'proof_sha256':sha(NEW/'case/proof.patch'),'frozen_sha256':sha(NEW/'case/frozen.json'),'proofs':proofs,'outstanding':'All full-body RTE/termination/frame/postconditions, intrinsic real bodies, ghost helper bodies/call preconditions, caller/public-domain connections, NEON and original uintptr implementation remain independent obligations.'}
OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'passed':True,'goals':len(newraw),'proof_trees':len(proofs),'leaves':sum(x['all_leaves_valid'] for x in proofs),'max_tactics':max(x['tactic_count'] for x in proofs),'base_model_files':len(base_lock),'lock_files':len(lock),'out':str(OUT.relative_to(ROOT))}))
