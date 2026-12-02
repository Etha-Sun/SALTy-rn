#!/usr/bin/env python3
import concurrent.futures,json,os,pathlib,resource,shutil,subprocess,sys,time,argparse
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT;ENV=ROOT/'.local/qcp/env-exec.sh'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',required=True);ap.add_argument('--jobs',type=int,default=32);args=ap.parse_args()
 rd=pathlib.Path(args.run_dir).resolve()
 if rd.exists() and any(rd.iterdir()):ap.error('empty run directory required')
 rd.mkdir(parents=True,exist_ok=True);L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);records=[];start=time.time()
 st={'argv':[sys.executable]+sys.argv,'cwd':os.getcwd(),'jobs':args.jobs,'rc':1,'passed':False,'partial':True,'commands':records}
 def limits():resource.setrlimit(resource.RLIMIT_AS,(32*1024**3,32*1024**3))
 flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 (rd/'neon').mkdir();(rd/'rvv').mkdir()
 for isa,file in [('neon','NeonLib.v'),('rvv','RvvModel.v')]:shutil.copy2(L/isa/file,rd/isa/file)
 shutil.copy2(P/'spec/BlockModels.v',rd/'BlockModels.v')
 def compile_file(path):
  cmd=[str(ENV)]+flags+['-Q',str(rd),'C12','-Q',str(rd/'neon'),'NeonLib','-Q',str(rd/'rvv'),'VektoRvv',str(path)]
  t=time.time();r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=600,preexec_fn=limits)
  (rd/(path.stem+'.log')).write_text(r.stdout+r.stderr);records.append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t});assert r.returncode==0,(path.name,r.stderr[-1500:])
  return r.stdout
 try:
  with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:list(pool.map(compile_file,[rd/'neon/NeonLib.v',rd/'rvv/RvvModel.v']))
  output=compile_file(rd/'BlockModels.v')
  allow={line.split('#')[0].strip().split()[0] for line in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()}
  import re
  seen={m.group(1) for m in re.finditer(r'^(\S+)\s*:',output,re.M) if m.group(1)!='Axioms'}
  assert not seen-allow,seen-allow
  assert output.count('Closed under the global context')+output.count('Axioms:')==5,output
  st.update(rc=0,passed=True,assumptions=sorted(seen));print('PASS block model counterexamples, 5 Print Assumptions checked')
 except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr)
 finally:st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st['rc']
if __name__=='__main__':sys.exit(main())
