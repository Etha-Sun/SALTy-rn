#!/usr/bin/env python3
"""Cold-compile checked generic tactic/math dependencies, never old VC proofs."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
P=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32;D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);B=P/'proof/reuse-rvv-gemm/vl-context-192';M=json.loads((B/'manifest.json').read_text());tm=json.loads((P/'proof/gemm-cursor-generation-targets.json').read_text());assert sha(B/'manifest.json')==tm['proof_tactic_references']['manifest_sha256'];models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values());env=json.loads((P/'environment.json').read_text());base=['/usr/bin/prlimit','--as='+str(32*1024**3),'--','/usr/bin/timeout','--kill-after=10','300',env['env_exec'],*env['coq_flags']]
 for g in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(g or'Root')),g]
 for g in ['C03Memory','neon_array']:base+=['-Q',str(models/g),g]
 prefixes=('C03IgemmActual.','C03IgemmSupport.','C03Msg27Support.','C03Msg29bLoadSupport.','C03Msg29bSupport.','C03Msg30Support.','C03StoreWitness.','C03Msg40Support.','C03Msg40AlignSupport.','C03Msg40Bounds.','C03Msg40Ceil.','C03Msg40Reads.','C03Msg40ReadAt.');mods={n:dict(e)for n,e in M['modules'].items()if n.startswith(prefixes)};assert len(mods)==24,len(mods)
 for n,e in mods.items():
  src=B/e['source'];assert sha(src)==e['sha256'];text=src.read_text();assert not re.search(r'Require[^\n]*\.VC_|addr_of_arrow_field_inv|\b(?:Admitted|Abort)\b',text);q=D/e['source'];q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,q);e['dependencies']=sorted(m for m in mods if m!=n and re.search(r'\b'+re.escape(m)+r'\b',text))
 for g in sorted({n.rsplit('.',1)[0]for n in mods}):base+=['-Q',str(D/'coq'/g),g]
 st=dict(rc=1,jobs=32,partial=True,formal_complete=False,base_argv=base,modules=mods,compiled=[],failed=[],pending=list(mods),commands=[],positive_kernel_field_credits=0);start=time.monotonic()
 def save():(D/'status.json').write_text(json.dumps(dict(st,seconds=time.monotonic()-start),indent=2)+'\n')
 def one(n):
  p=D/mods[n]['source'];cmd=base+[str(p)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=325);p.with_suffix('.log').write_text(r.stdout+r.stderr);return n,dict(argv=cmd,rc=r.returncode,seconds=time.monotonic()-t,source=mods[n]['source'],sha256=sha(p))
 save()
 while st['pending']:
  ready=[n for n in st['pending']if set(mods[n]['dependencies'])<=set(st['compiled'])];assert ready,st['pending']
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   for n,r in pool.map(one,ready):st['commands'].append(r);st['compiled'if r['rc']==0 else'failed'].append(n);st['pending'].remove(n);save()
  assert not st['failed'],st['failed']
 st.update(rc=3,attempt_finished=True);save();print(len(st['compiled']));return 3
if __name__=='__main__':sys.exit(main())
