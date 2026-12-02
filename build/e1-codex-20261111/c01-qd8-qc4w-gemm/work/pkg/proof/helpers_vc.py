#!/usr/bin/env python3
"""Replay exact ordinary helper bodies and close all generated fields."""
import argparse,hashlib,json,pathlib,re,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 rd=a.run_dir.resolve();rd.mkdir(parents=True)
 l=json.loads((P/'ledger.json').read_text());root=pathlib.Path(l['tools']['repo_root'])
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,passed=False,commands=[],scope='exact XNNPACK helper bodies, not GEMM kernel')
 def run(cmd,cwd,tag):
  cmd=list(map(str,cmd));r=subprocess.run(cmd,cwd=cwd,capture_output=True,timeout=1800)
  (rd/(tag+'.log')).write_bytes(r.stdout+r.stderr);st['commands'].append(dict(argv=cmd,cwd=str(cwd),rc=r.returncode));assert r.returncode==0,tag
 try:
  run([sys.executable,P/'proof/helpers.py','--jobs','32','--run-dir',rd/'qcp'],P,'generate')
  d=rd/'qcp/out';goal=(d/'unit_goal.v').read_text();auto=(d/'unit_proof_auto.v').read_text()
  body=auto[:auto.index('Lemma ')]+'''
Lemma mask64 : forall n,0<=n<=18446744073709551615 ->
 Z.land n (-2)=Z.land n 18446744073709551614.
Proof.
 intros n Hn.
 assert (E:Z.land n (Z.ones 64)=n).
 { rewrite Z.land_ones by lia. change (n mod 18446744073709551616=n). apply Z.mod_small;lia. }
 rewrite <-E at 1. rewrite <-Z.land_assoc.
 change (Z.land n 18446744073709551614=Z.land n 18446744073709551614). reflexivity.
Qed.
'''
  fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',goal,re.M)
  for name,prop in fields:
   unfold=prop+(', '+prop+'_aux' if 'Definition '+prop+'_aux :=' in goal else '')
   body+='Lemma %s : %s.\nProof. unfold %s. try left;pre_process_default;subst;cbn in *;entailer!;try lia;try (apply mask64;lia);try (f_equal;lia). Qed.\n'%(name,prop,unfold)
  body+='Module Checked : VC_Correct.\n'
  for name,_ in fields:body+=' Definition %s := %s.\n'%(name,name)
  body+='End Checked.\n'
  for name,_ in fields:body+='Print Assumptions %s.\n'%name
  (d/'Checked.v').write_text(body)
  flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  base=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh']+flags+['-Q',d,'Qd8Helpers']
  for f in ['unit_goal.v','Checked.v']:run(base+[f],d,f)
  report=(rd/'Checked.v.log').read_text()
  allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
  aliases={x.split('.')[-1]:x for x in allowed if x.startswith('CNotation.')}
  axs=set(re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",report,re.M))-{'Axioms'}
  axs={aliases.get(x,x) for x in axs}
  assert axs<=allowed,sorted(axs-allowed)
  assert 'addr_of_arrow_field_inv' not in report
  assert report.count('Axioms:')+report.count('Closed under the global context')==len(fields)
  # Execute the same preprocessed original helper bodies, with test-only assertions.
  src=(rd/'qcp/unit.i').read_text()
  native=src+"""
#include <stdlib.h>
void qcp_assert(int c) { if (!c) abort(); }
int main(void) {
 const size_t ns[]={0,1,2,3,7,8,127,128,255,256,65535,65536,
  2147483647ULL,2147483648ULL,4294967295ULL,4294967296ULL,
  18446744073709551612ULL,18446744073709551613ULL};
 for(unsigned i=0;i<sizeof(ns)/sizeof(ns[0]);i++) {
  size_t n=ns[i];
  if(!is_po2(2)) return 1;
  if(round_down_po2(n,2)!=2*(n/2)) return 2;
  if(round_up_po2(n,2)!=2*((n+1)/2)) return 3;
 }
 return 0;
}
"""
  (rd/'native.c').write_text(native)
  # unit.i declares size_t identically to the pinned 64-bit C profile; avoid stdlib's host typedef.
  native=native.replace('#include <stdlib.h>','extern void abort(void);')
  (rd/'native.c').write_text(native)
  for opt in ['0','2']:
   run(['gcc','-std=c11','-O'+opt,rd/'native.c','-o',rd/('native-O'+opt)],rd,'native-build-O'+opt)
   run([rd/('native-O'+opt)],rd,'native-run-O'+opt)
  st['assumptions']=sorted(axs)
  st['source_sha256']=hashlib.sha256((root/'benchmark/XNNPACK/src/xnnpack/math.h').read_bytes()).hexdigest()
  st['fields']=len(fields);st['passed']=True
 finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 print('helpers VC closure:',st['passed'])
if __name__=='__main__':main()
