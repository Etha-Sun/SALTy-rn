#!/usr/bin/env python3
"""Assemble every original RVV VC_Correct field and audit their assumptions."""
import argparse,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',required=True,type=int);ap.add_argument('--proofs',required=True,type=Path)
 ap.add_argument('--vlen',required=True,type=int,choices=[128,256,512]);ap.add_argument('--run-dir',required=True,type=Path)
 a=ap.parse_args();assert a.jobs==32
 p=a.proofs.resolve();d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);(d/'Certificate').mkdir()
 s=json.loads((p/'status.json').read_text());ns='Rvv'+str(a.vlen);vc='RvvVc'+str(a.vlen);cert='RvvCertificate'+str(a.vlen);module='CheckedRvv'+str(a.vlen)
 assert s['vlen']==a.vlen and s['vc_namespace']==vc and s['rc']==3
 raw=(p/ns/'rvv_goal.v').read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',raw)
 assert len(fields)==441 and all(x==y for x,y in fields)
 names=[x for x,y in fields];assert set(s['selected_fields'])==set(names)
 assert len(s['proofs'])==len(names) and all(x['rc']==0 for x in s['proofs']) and all(x['rc']==0 for x in s['dependencies'])
 for r in s['proofs']:
  f=p/'Vc'/(r['name']+'.v');assert hashlib.sha256(f.read_bytes()).hexdigest()==r['source_sha256']
  assert f.with_suffix('.vo').is_file()
 src=f'From {ns} Require Import rvv_goal.\nFrom ArrayStrategies Require Import arrays_strategy_goal arrays_strategy_proof.\n'
 for n in names:src+=f'From {vc} Require Import {n}.\n'
 src+=f'Module CheckedRvv : rvv_goal.VC_Correct.\nInclude arrays_strategy_proof.CheckedArrays.\n'
 for n in names:src+=f'Definition proof_of_{n} : rvv_goal.{n} := {n}.proof.\n'
 src+='End CheckedRvv.\nRecord CompleteRvvCertificate : Prop := {\n'
 src+=';\n'.join([*[f' checked_strategy{i} : arrays_strategy_goal.arrays_strategy{i}' for i in range(1,5)],*[f' checked_{n} : rvv_goal.{n}' for n in names]])+'\n}.\n'
 src+='Definition checked_rvv : CompleteRvvCertificate := {|\n'
 src+=';\n'.join([*[f' checked_strategy{i} := CheckedRvv.arrays_strategy{i}_correctness' for i in range(1,5)],*[f' checked_{n} := CheckedRvv.proof_of_{n}' for n in names]])+'\n|}.\nPrint Assumptions checked_rvv.\n'
 v=d/'Certificate'/(module+'.v');v.write_text(src)
 root=toolchain_root();flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','VektoRvv','ArrayStrategies',ns]:flags+=['-Q',str(p/n),n]
 flags+=['-Q',str(p/'Vc'),vc,'-Q',str(d/'Certificate'),cert]
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 cmd=['prlimit','--as=17179869184','--','timeout','--kill-after=5','1200',*flags,str(v)]
 out=dict(command=sys.argv,jobs=a.jobs,vlen=a.vlen,scope='Complete original RVV VC_Correct; final E1 composition pending',partial=True,proof_complete=False,fields=len(names),strategy_fields=4,rc=1,compile_command=cmd,namespace=cert,module=module)
 (d/'status.json').write_text(json.dumps(out,indent=2)+'\n');t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(d/'compile.log').write_text(log);out.update(coqc_rc=r.returncode,seconds=round(time.monotonic()-t,3))
 if not r.returncode:
  assert 'addr_of_arrow_field_inv' not in log
  allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()};resolved={}
  for n in set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}:
   matches={x for x in allowed if x==n or x.endswith('.'+n)};assert len(matches)==1,(n,matches);resolved[n]=matches.pop()
  out.update(rc=3,rvv_vc_correct=True,assumptions=resolved)
 out['sha256']={str(q):hashlib.sha256(q.read_bytes()).hexdigest() for q in [v,p/ns/'rvv_goal.v',p/'status.json',*[q for q in p.rglob('*.v')]]}
 (d/'status.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['rc','fields','vlen']}));return out['rc']
if __name__=='__main__':raise SystemExit(main())
