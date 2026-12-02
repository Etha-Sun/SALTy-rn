#!/usr/bin/env python3
"""Fresh Coq checks of actual native output cells against the reference model.
Every input byte is decoded as the kernel's NR16 panel format, including the
readable NR32/64 control buffers. NaN payloads and signed zeros use fp_observed.
"""
import argparse,concurrent.futures,hashlib,json,pathlib,re,shutil,struct,subprocess,sys,time
P=pathlib.Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def zlist(xs):return '['+';'.join(map(str,xs))+']'
def flist(xs):return '['+';'.join('(of32 %d)'%x for x in xs)+']'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--model-dir',type=pathlib.Path,required=True);ap.add_argument('--native-dir',type=pathlib.Path,required=True);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 r=a.run_dir.resolve();r.mkdir(parents=True);md=a.model_dir.resolve();nd=a.native_dir.resolve();root=pathlib.Path(json.loads((P/'ledger.json').read_text())['tools']['repo_root'])
 ms=json.loads((md/'status.json').read_text());ns=json.loads((nd/'status.json').read_text());assert ms['passed'] and ns['passed']
 for f in (P/'proof/coq').glob('*.v'):
  if (md/f.name).exists():assert f.read_bytes()==(md/f.name).read_bytes()
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,scope='native A and original conditional RVV outputs versus the checked reference model',passed=False,commands=[],pins={'models':sha(md/'status.json'),'native':sha(nd/'status.json'),'observation':sha(P/'proof/coq/NativeObservation.v')})
 def save():(r/'status.tmp').write_text(json.dumps(st,indent=2)+'\n');(r/'status.tmp').replace(r/'status.json')
 flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=['prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh')]+flags+['-Q',str(md),'','-Q',str(r),'Qd8Native']
 allow={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()};aliases={x.split('.')[-1]:x for x in allow if x.startswith('CNotation.')};aliases['eval_addr']='SeparationLogic.Snaive_C_Rules64.eval_addr'
 def compile(f):
  cmd=base+[f];t=time.monotonic()
  try:z=subprocess.run(cmd,cwd=r,capture_output=True,timeout=1800);rc=z.returncode;out=z.stdout+z.stderr
  except subprocess.TimeoutExpired as e:rc=124;out=(e.stdout or b'')+(e.stderr or b'')+b'\nTIMEOUT\n'
  (r/(f+'.log')).write_bytes(out);txt=out.decode();axs={aliases.get(x,x) for x in re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",txt,re.M)}-{'Axioms'};ok=rc==0 and axs<=allow and txt.count('Axioms:')+txt.count('Closed under the global context')==(1 if f=='NativeObservation.v' else 2) and 'addr_of_arrow_field_inv' not in txt
  return dict(argv=cmd,rc=rc,checked=ok,assumptions=sorted(axs),elapsed=time.monotonic()-t)
 try:
  obs=json.loads((nd/'observed.json').read_text());assert all(not v for k,v in obs['mismatches'].items() if k.startswith('neon'))
  shutil.copy2(P/'proof/coq/NativeObservation.v',r/'NativeObservation.v');row=compile('NativeObservation.v');st['commands'].append(row);save();assert row['checked'],row
  cases=json.loads((nd/'cases.json').read_text());data=(nd/'neon_q7_O2.bin').read_bytes();rvdata=(nd/'rvv128_q7_O2.bin').read_bytes();pos=0;tasks=[]
  for i,c in enumerate(cases):
   n,k,stride=c['n'],c['k'],c['stride'];kr=(k+1)//2*2;pc=(n+15)//16;pb=192+8*kr
   ab=bytes.fromhex(c['a_hex']);wb=bytes.fromhex(c['w_hex']);assert len(ab)>=8*((kr+7)//8) and len(wb)>=pc*pb
   aa=struct.unpack('<%db'%len(ab),ab);ps=[]
   for t in range(pc):
    off=t*pb;sums=struct.unpack_from('<16i',wb,off);weights=struct.unpack_from('<%db'%(8*kr),wb,off+64);sc=struct.unpack_from('<16I',wb,off+64+8*kr);bi=struct.unpack_from('<16I',wb,off+128+8*kr)
    ps.append('{|sums:='+zlist(sums)+';weights:='+zlist(weights)+';scales:='+flist(sc)+';biases:='+flist(bi)+'|}')
   extent=n if n<=16 else max((stride//4)*(pc-2)+16,(stride//4)*(pc-1)+n-16*(pc-1));slots=((n-1)//16)*(stride//4)+(n-1)%16+1;assert slots==extent
   block=struct.unpack_from('<%dI'%(slots+32),data,pos);pos+=(slots+32)*4;native=block[16:-16];rvnative=struct.unpack_from('<%dI'%(slots+32),rvdata,pos-(slots+32)*4)[16:-16]
   fn='Case_%03d.v'%i;source='From Coq Require Import ZArith List.\nFrom SimpleC.SL Require Import FloatLib.\nFrom Qd8Native Require Import NativeObservation.\nRequire Import VektoRvv.RvvModel StridedOutput NoNanTrace.\nImport ListNotations.\nLocal Open Scope Z_scope.\n'
   source+='Definition A0:list Z:='+zlist(aa)+'.\nDefinition Ps0:list panel:= ['+';'.join(ps)+'].\n'
   source+='Lemma native_case:output_related (map (@Some fp32) '+flist(native)+') (reference_output %d %d (reference_values %d %d (%d) A0 Ps0 (of32 %d) (of32 %d) (of32 %d)) (repeat (Some(of32 1515870810)) %d)).\n'%(n,stride,k,n,c['zp'],c['inv'],c['lo'],c['hi'],slots)
   source+='Proof. apply native_cellsb_sound;vm_compute;reflexivity. Qed.\n'
   source+='Lemma original_conditional_case : c017b %d (%d) A0 Ps0 (of32 %d) (of32 %d) (of32 %d) -> output_related (map (@Some fp32) '%(k,c['zp'],c['inv'],c['lo'],c['hi'])+flist(rvnative)+') (reference_output %d %d (reference_values %d %d (%d) A0 Ps0 (of32 %d) (of32 %d) (of32 %d)) (repeat (Some(of32 1515870810)) %d)).\n'%(n,stride,k,n,c['zp'],c['inv'],c['lo'],c['hi'],slots)
   source+='Proof. intro H;apply native_cellsb_sound;vm_compute in H |- *;congruence. Qed.\nPrint Assumptions native_case.\nPrint Assumptions original_conditional_case.\n';(r/fn).write_text(source);tasks.append(fn)
  assert pos==len(data) and len(tasks)==396;st.update(required=len(tasks),closed=0,cases_sha256=sha(nd/'cases.bin'));save()
  with concurrent.futures.ThreadPoolExecutor(max_workers=32) as ex:
   for row in ex.map(compile,tasks):st['commands'].append(row);st['closed']+=int(row['checked']);save()
  assert st['closed']==st['required'];st['passed']=True;print('PASS native/reference-model observations for all',st['required'],'cases')
 finally:save()
 return 0 if st['passed'] else 1
if __name__=='__main__':sys.exit(main())
