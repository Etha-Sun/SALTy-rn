#!/usr/bin/env python3
"""Assemble and audit a checked record of the actual NEON safety/call fields.
This subset certificate is explicitly partial; it cannot establish kernel closure.
"""
import argparse,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--proofs',type=Path,required=True)
 ap.add_argument('--replacement',action='append',default=[],help='field=module, already compiled in the input Vc namespace')
 a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);(d/'Certificate').mkdir()
 p=a.proofs.resolve();s=json.loads((p/'status.json').read_text());replacements=dict(x.split('=',1) for x in a.replacement)
 goal=(p/'Neon/neon_goal.v').read_text();allfields=[x for x,y in re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',goal) if x.startswith('test_neon_')]
 required=[n for n in allfields if re.match(r'test_neon_(safety|partial)_',n)]
 assert len(required)==328 and len(allfields)==374
 ok={x['name']:x['name'] for x in s['proofs'] if x['rc']==0};ok.update(replacements)
 assert set(required)<=set(ok),(set(required)-set(ok))
 status=dict(command=sys.argv,jobs=a.jobs,scope='Checked record of 328/374 NEON kernel fields; not full VC_Correct',partial=True,rc=1,fields=len(required),replacements=replacements)
 source='From Neon Require Import neon_goal.\n'
 for n in required:
  module=ok[n];assert re.fullmatch(r'\w+',module)
  assert (p/f'Vc/{module}.vo').is_file(),module
  source+=f'From Vc Require Import {module}.\n'
 source+='\nRecord SafetyCallsCertificate : Prop := {\n'
 source+=';\n'.join(f'  checked_{n} : neon_goal.{n}' for n in required)+'\n}.\n'
 source+='\nDefinition checked_safety_calls : SafetyCallsCertificate := {|\n'
 source+=';\n'.join(f'  checked_{n} := {ok[n]}.proof' for n in required)+'\n|}.\nPrint Assumptions checked_safety_calls.\n'
 v=d/'Certificate/CheckedSafetyCalls.v';v.write_text(source)
 root=toolchain_root();f=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];f[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','Neon','Vc']:f+=['-Q',str(p/n),n]
 f+=['-Q',str(d/'Certificate'),'Certificate']
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 cmd=['prlimit','--as=17179869184','--','timeout','600',*f,str(v)];status['compile_command']=cmd
 (d/'status.json').write_text(json.dumps(status,indent=2)+'\n');t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,text=True,capture_output=True)
 out=r.stdout+r.stderr;(d/'compile.log').write_text(out);status.update(coqc_rc=r.returncode,seconds=round(time.monotonic()-t,3))
 if r.returncode==0:
  assert 'addr_of_arrow_field_inv' not in out
  allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',out,re.M))-{'Axioms'};resolved={}
  for n in names:
   matches={x for x in allowed if x==n or x.endswith('.'+n)};assert len(matches)==1,(n,matches);resolved[n]=matches.pop()
  status.update(rc=3,assumptions=resolved)
 status['sha256']={str(q):hashlib.sha256(q.read_bytes()).hexdigest() for q in [p/'Neon/neon_goal.v',v,PKG/'proof/coq/XtRvv/NeonModel.v']}
 (d/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps({k:status[k] for k in ['rc','fields','scope','partial']},indent=2));return status['rc']
if __name__=='__main__':raise SystemExit(main())
