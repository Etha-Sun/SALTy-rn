#!/usr/bin/env python3
"""Retype MSG42 tactic sources on transported MSG43 native fields; no old VC imports."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,sys,time
P=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--vlen',choices=['128','256','512'],required=True);ap.add_argument('--transport-run',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--execute',action='store_true');ap.add_argument('--seconds',type=int,default=240);ap.add_argument('--include-cursor-entries',action='store_true');ap.add_argument('--fields',nargs='*');a=ap.parse_args();assert a.jobs==32 and 0<a.seconds<=900
 B=P/'proof/reuse-rvv-gemm/cursor-192';M=json.loads((B/'manifest.json').read_text());T=a.transport_run.resolve();S=json.loads((T/'status.json').read_text());assert S['attempt_finished']and S['source_transport_checked']and not S['failed'];v=a.vlen;g=M['generations'][v];sg=S['generations'][v];assert sha(B/g['goal_source'])==g['goal_sha256']==sg['goal_sha256'];assert sha(B/g['unit_source'])==g['unit_sha256']==sg['unit_sha256'];O=P/'proof/reuse-rvv-gemm/vl-context-192';OM=json.loads((O/'manifest.json').read_text());TM=P/'proof/gemm-cursor-generation-targets.json';tm=json.loads(TM.read_text());assert M['source_target_manifest_sha256']==sha(TM)and sha(O/'manifest.json')==tm['proof_tactic_references']['manifest_sha256'];rv=v if v in OM['fields']else'256';refs=OM['fields'][rv];fs=[f for f in refs if f in g['fields']];entries=['test_rvv_entail_wit_'+str(n)for n in [8,22,36,50]]
 if a.include_cursor_entries:fs+=entries
 if a.fields:fs=a.fields
 assert all(f in g['fields']and(f in refs or f in entries)for f in fs);D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);ns='C03Msg43Proof'+v+'_'+re.sub(r'\W','',D.name);newns=sg['goal_module'].rsplit('.',1)[0];base=S['base_argv'][:];base[1]='--as='+str(32*1024**3);base[5]=str(a.seconds)
 for group in ['C03Msg40Support','C03Msg40AlignSupport','C03Msg40Bounds','C03Msg40Ceil','C03Msg40Reads','C03Msg40ReadAt']:assert group in base,'transport must use the checked 24-module cursor support directory'
 base+=['-Q',str(D),ns];head=(B/g['goal_source']).read_text().split('(*----- Function')[0];st=dict(rc=1,jobs=32,partial=True,formal_complete=False,attempt_finished=False,reference_field_credits=0,goal_module=sg['goal_module'],goal_sha256=g['goal_sha256'],unit_sha256=g['unit_sha256'],source_transport_state_sha256=sha(T/'status.json'),reference_manifest_sha256=sha(O/'manifest.json'),reference_profile=rv,unmapped_reference_fields=sorted(set(refs)-set(g['fields'])),base_argv=base,selected=fs,compiled=[],failed=[],commands=[],proof_modules={},source_pins={});start=time.monotonic()
 def save():(D/'status.json').write_text(json.dumps(dict(st,seconds=time.monotonic()-start),indent=2)+'\n')
 def source(f):
  target=sg['field_modules'][f];u=target+'.'+f
  if f in refs:
   om=refs[f].rsplit('.',1)[0];e=OM['modules'][om];p=O/e['source'];assert sha(p)==e['sha256'];text=p.read_text();mt=re.search(r'\bLemma proof_of_'+re.escape(f)+r'\s*:\s*([\w.]+)\s*\.\s*Proof\.',text);assert mt;old=mt[1];text=text[:mt.start()]+'Lemma proof_of_'+f+' : '+u+'.\nProof.'+text[mt.end():];text=text.replace(old.rsplit('.',1)[0],target);text=re.sub(r'C03Msg42Shard(?:128|256)',newns,text)
  else:
   text=head+'\nFrom Coq Require Import ZArith Lia.\nRequire Import '+target+' '+newns+'.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq C03Msg40AlignSupport.Geometry8 C03Msg40Ceil.Ceil.\nImport Snaive_C_Rules64.\nLocal Open Scope Z_scope.\nLocal Open Scope sac.\nLemma proof_of_'+f+' : '+u+'.\nProof.\nunfold '+u+'.\nlazymatch goal with|-or _ _=>right|_=>idtac end;intros.\nrepeat multimatch goal with H : ?x = ?e |- _ =>is_var x;let ty:=type of x in constr_eq ty Z;subst x end.\nrepeat rewrite sizeof_float in *;qcp_zero_normalize.\nmultimatch goal with H : Z.rem ?x 16=0 |- _ =>let HA:=fresh in assert(HA:x mod 8=0)by(apply rem16_mod8;lia);rewrite(aligned_ceil8_mod x ltac:(lia) HA);rewrite Z.rem_mod_nonneg by lia;rewrite HA end.\nqcp_zero_normalize;unfold derivable1,andp,coq_prop;intros.\nrepeat match goal with H:_ /\\ _|-_=>destruct H end.\nrepeat first[assumption|reflexivity|apply conj|solve[ring]|solve[lia]].\nQed.\n'
  assert not re.search(r'C03Msg(?:39|42)(?:Shard|Gemm)|Require[^\n]*\.VC_|\b(?:Axiom|Admitted|Abort)\b|\btimeout\s+\d|addr_of_arrow_field_inv',text),f;return text
 for f in fs:
  p=D/('VC_'+f+'.v');p.write_text(source(f));st['source_pins'][f]=sha(p);st['proof_modules'][f]=ns+'.VC_'+f
 save()
 if a.execute:
  def one(f):
   p=D/('VC_'+f+'.v');cmd=base+[str(p)];tick=time.monotonic()
   try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+30);rc,log=r.returncode,r.stdout+r.stderr
   except subprocess.TimeoutExpired as ex:rc,log=124,((ex.stdout or b'')+(ex.stderr or b'')).decode(errors='replace')
   p.with_suffix('.log').write_text(log);return f,dict(argv=cmd,rc=rc,seconds=time.monotonic()-tick,source=p.name,sha256=sha(p))
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   for f,r in pool.map(one,fs):st['commands'].append(r);st['compiled'if r['rc']==0 else'failed'].append(f);save()
 st.update(rc=3,attempt_finished=True,coq_executed=a.execute,independent_audit_required=True);save();print(len(st['compiled']),len(st['failed']),len(fs));return 3
if __name__=='__main__':sys.exit(main())
