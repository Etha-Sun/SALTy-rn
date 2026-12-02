#!/usr/bin/env python3
"""Replay the IGEMM projection of the unchanged frozen original counterexamples."""
from pathlib import Path
import argparse,json,subprocess,sys
P=Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32;D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);src=(P/'difftest/original_replay.py').read_text();old="for kernel,ind in [('gemm',False),('igemm',True)]:";assert old in src;src=src.replace(old,"for kernel,ind in [('igemm',True)]:");src=src.replace('WORK=pathlib.Path(__file__).resolve().parents[1]','WORK=pathlib.Path('+repr(str(P))+')');old="else: assert dest.read_bytes()==actual,'cex/expected.json differs byte-for-byte'";assert old in src;src=src.replace(old,"else:\n        frozen=json.loads(dest.read_text());frozen['cases']={k:v for k,v in frozen['cases'].items()if k=='igemm'};frozen['results']={k:v for k,v in frozen['results'].items()if k.startswith('igemm_')};assert dump(frozen)==actual,'frozen IGEMM counterexample projection changed'");p=D/'replay.py';p.write_text(src);cmd=[sys.executable,str(p),'--jobs','32','--run-dir',str(D/'native')];r=subprocess.run(cmd,timeout=1500);(D/'status.json').write_text(json.dumps(dict(rc=r.returncode,formal_complete=False,jobs=32,commands=[dict(argv=cmd,rc=r.returncode)]),indent=2)+'\n');return r.returncode
if __name__=='__main__':raise SystemExit(main())
