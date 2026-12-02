"""Prepare or supervisor-regenerate the pinned MSG-43 annotation-only target."""
from pathlib import Path
import hashlib,json,subprocess,sys,time
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def execute(P,D,a,st,save):
 T=P/'proof/gemm-cursor-generation-targets.json';M=json.loads(T.read_text())
 assert sha(P/M['generator_source'])==M['generator_sha256']
 assert all(sha(P/f)==h for f,h in M['files'].items())
 V=M['scope_validation'];SM=json.loads((P/V['manifest']).read_text());SS=json.loads((P/V['status']).read_text())
 assert sha(P/V['manifest'])==V['manifest_sha256'] and sha(P/V['status'])==V['status_sha256']
 assert SS['manifest_sha256']==V['manifest_sha256'] and SS['all_scoped_fields_checked'] and SS['raw_generation_replayed']
 assert SS['positive_kernel_field_credits']==0 and not SS['full_kernel_result'] and not SS['failed']
 assert all(SS['profiles'][v]['fields_proved']==len(g['fields']) and SS['profiles'][v]['full_native_interface'] and SS['profiles'][v]['exact_type_STANDARD_audit'] and g['full_prepared_unit_sha256']==M['targets'][v]['unit_sha256'] for v,g in SM['profiles'].items())
 assert all(sha((P/V['manifest']).parent/f)==h for f,h in SM['files'].items())
 assert all(sha(P/f)==h for f,h in SM['package_dependencies'].items())
 assert not a.regenerate_vl_context or a.supervisor_long
 st.update(scope=M['scope'],cursor_target_manifest_sha256=sha(T),scoped_validation=V,regeneration_executed=False,inherited_field_credits=0,requires_new_raw_binding_and_audit=True,cursor_profiles={})
 def run(name,cmd,limit,expected):
  tick=time.monotonic()
  with(D/(name+'.log')).open('w')as log:r=subprocess.run(['/usr/bin/timeout','--kill-after=30',str(limit),*cmd],stdout=log,stderr=subprocess.STDOUT,timeout=limit+45)
  st['commands'].append(dict(argv=cmd,rc=r.returncode,expected_rc=expected,seconds=time.monotonic()-tick,outer_timeout_seconds=limit));save();assert r.returncode==expected,(name,r.returncode)
 run('r58-lowering',[sys.executable,str(P/'proof/prepare_gemm_r58_original.py'),'--jobs','32','--run-dir',str(D/'r58-lowering')],600,0)
 for v in ([str(a.vlen)]if a.vlen else ['128','256','512']):
  target=M['targets'][v];out=D/('b'+v+'-unit');args=['--jobs','32','--vlen',v,'--do-while-normalise','--vl-context','--lowering-dir',str(D/'r58-lowering'),'--run-dir',str(out),'--memory-gib','64']
  run('prepare'+v,[sys.executable,str(P/'proof/prepare_rvv_cursor_units.py'),*args],600,3)
  q=json.loads((out/'prepared-status.json').read_text());assert q['unit_sha256']==target['unit_sha256']and q['source_lowered_sha256']==target['source_lowered_sha256']and q['C_tokens_unchanged']and q['vl_context_repair']and q['functional']['cursor_integer_guards']==10 and not q['qcp_executed']
  genout=D/('b'+v+'-qcp');command=[sys.executable,str(P/'proof/prepare_rvv_cursor_units.py'),'--jobs','32','--vlen',v,'--do-while-normalise','--vl-context','--lowering-dir',str(D/'r58-lowering'),'--run-dir',str(genout),'--memory-gib','192','--seconds',str(a.qcp_seconds),'--execute','--supervisor-long']
  st['cursor_profiles'][v]=dict(unit_sha256=q['unit_sha256'],baseline_unit_sha256=target['baseline_unit_sha256'],source_lowered_sha256=q['source_lowered_sha256'],prepared=True,supervisor_argv=command,field_proof_credits=0);save()
  if a.regenerate_vl_context:
   st['regeneration_executed']=True;save();run('qcp'+v,command,a.qcp_seconds+90,3)
   G=json.loads((genout/'generation-status.json').read_text());E=json.loads((genout/'execution-status.json').read_text());raw=genout/'goal/unit_goal.v'
   assert G['qcp_rc']==0 and not G['running']and G['unit_sha256']==target['unit_sha256']and G['qcp_memory_bytes']==192*1024**3
   assert '--as='+str(192*1024**3)in G['qcp_argv']and E['running']and E['qcp_memory_bytes']==192*1024**3
   import re
   fields=re.findall(r'^Axiom proof_of_(test_rvv_\w+) :',raw.read_text(),re.M);assert fields
   st['cursor_profiles'][v].update(qcp_rc=0,goal_sha256=sha(raw),native_fields=fields,goal_source=str(raw.relative_to(D)),fresh_native_binding=True)
   (D/('generation-'+v+'.json')).write_text(json.dumps(st['cursor_profiles'][v],indent=2)+'\n');save()
 st['blocked']=['new native raw goals must be independently bound, proved and audited; old field results have no inherited credits for the repaired target']
 st.update(rc=3,attempt_finished=True);save();return 3
