#!/usr/bin/env python3
"""Recursively check the complete NEON certificate with pinned coqchk.
This check alone is partial E1 work and returns 3 on success.
"""
import argparse,hashlib,json,os,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',required=True,type=int)
 ap.add_argument('--proofs',required=True,type=Path)
 ap.add_argument('--certificate',required=True,type=Path)
 ap.add_argument('--run-dir',required=True,type=Path)
 a=ap.parse_args();assert a.jobs==32
 p=a.proofs.resolve();c=a.certificate.resolve();d=a.run_dir.resolve()
 assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 s=json.loads((c/'status.json').read_text());assert s['coqc_rc']==0 and s['neon_vc_correct'] and s['fields']==387
 for name,digest in s['sha256'].items():assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,name
 root=toolchain_root();f=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];assert f[1:3]==['coqc','-q']
 maps=f[3:]
 for n in ['NeonLib','XtRvv','Neon','Vc']:maps+=['-Q',str(p/n),n]
 maps+=['-Q',str(c/'Certificate'),'Certificate']
 cmd=['prlimit','--as=34359738368','--','timeout','3600',str(root/'.local/qcp/coq-8.20.1/bin/coqchk'),'-silent','-m',*maps,'Certificate.CheckedNeon']
 out=dict(command=[sys.executable,*sys.argv],jobs=32,partial=True,proof_complete=False,scope='Recursive NEON certificate closure only; RVV E1 sides pending',rc=1,coqchk_command=cmd)
 (d/'status.json').write_text(json.dumps(out,indent=2)+'\n');t=time.monotonic()
 r=subprocess.run(cmd,cwd=d,env=os.environ.copy(),capture_output=True,text=True)
 (d/'coqchk.log').write_text(r.stdout+r.stderr);out.update(coqchk_rc=r.returncode,seconds=round(time.monotonic()-t,3))
 if r.returncode==0:out.update(rc=3,neon_recursive_check=True)
 out['sha256']={str(q):hashlib.sha256(q.read_bytes()).hexdigest() for q in [c/'Certificate/CheckedNeon.v',c/'Certificate/CheckedNeon.vo',p/'Neon/neon_goal.v']}
 (d/'status.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['rc','scope','partial','coqchk_rc']}));return out['rc']
if __name__=='__main__':raise SystemExit(main())
