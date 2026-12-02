#!/usr/bin/env python3
"""Check original XNNPACK arithmetic helper bodies; no intrinsic models here."""
import argparse,json,pathlib,re,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 rd=a.run_dir.resolve();rd.mkdir(parents=True);(rd/'out').mkdir()
 l=json.loads((P/'ledger.json').read_text());root=pathlib.Path(l['tools']['repo_root'])
 math=(root/'benchmark/XNNPACK/src/xnnpack/math.h').read_text()
 start=math.index('XNN_INLINE static bool is_po2(');end=math.index('XNN_INLINE static size_t mod_po2(',start)
 helpers=math[start:end]
 contracts={
 'is_po2':'/*@ Require n==2 && emp Ensure __return==1 && emp */',
 'round_down_po2':'/*@ Require q==2 && 0<=n && n<=18446744073709551615 && emp Ensure __return==Z::land(n@pre,18446744073709551614) && emp */',
 'round_up_po2':'/*@ Require q==2 && 0<=n && n<=18446744073709551613 && emp Ensure __return==Z::land(n@pre+1,18446744073709551614) && emp */'}
 for name,c in contracts.items():
  helpers=re.sub(r'('+name+r'\([^)]*\))\s*\{',lambda m:m[1]+'\n'+c+'\n{',helpers,count=1)
 unit='''typedef unsigned long long size_t;
typedef _Bool bool;
#define XNN_INLINE inline
void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
/*@ Extern Coq (Z::land : Z -> Z -> Z) */
'''+helpers
 (rd/'unit.c').write_text(unit)
 pp=['gcc','-E','-P','-CC','-nostdinc',str(rd/'unit.c'),'-o',str(rd/'unit.i')]
 rpp=subprocess.run(pp,capture_output=True,timeout=60)
 (rd/'preprocess.log').write_bytes(rpp.stdout+rpp.stderr);assert rpp.returncode==0
 cmd=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(rd/'unit.i'),'--coq-output-dir='+str(rd/'out'),'--coq-logic-path=Qd8Helpers']
 r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=180)
 (rd/'qcp.log').write_bytes(r.stdout+r.stderr)
 (rd/'status.json').write_text(json.dumps(dict(argv=list(map(str,cmd)),preprocess=pp,jobs=32,rc=r.returncode,scope='original helper body generation, no kernel proof'),indent=2))
 print('helper generation',r.returncode);print((r.stdout+r.stderr).decode()[-1700:]);return r.returncode
if __name__=='__main__':sys.exit(main())
