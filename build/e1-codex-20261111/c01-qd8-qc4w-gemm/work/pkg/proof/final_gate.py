#!/usr/bin/env python3
"""Dependency closure, nonempty-call witness, B1 scan and final certificate.
A preflight-only invocation remains partial (rc=3). A complete invocation checks
all four body modules, the caller, native/model replays and the exact contracts.
"""
import argparse,hashlib,json,pathlib,re,shutil,struct,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'))
from contract_eq import norm
from deterministic_vc import check_recipe
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def strip_comments(s,coq=False):
 if not coq:return re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
 out=[];depth=0;i=0
 while i<len(s):
  if s[i:i+2]=='(*':depth+=1;i+=2
  elif depth and s[i:i+2]=='*)':depth-=1;i+=2
  else:
   if not depth:out.append(s[i])
   i+=1
 assert depth==0
 return ''.join(out)
def function(s,name):
 s=strip_comments(s);matches=list(re.finditer(r'^\s*(?:(?:static|inline|extern)\s+)*(?:void|int|size_t|bool|_Bool)\s+'+re.escape(name)+r'\s*\(',s,re.M));assert len(matches)==1,(name,len(matches))
 start=matches[0].start();i=matches[0].end();d=1
 while d:d+=(s[i]=='(')-(s[i]==')');i+=1
 brace=s.find('{',i);semi=s.find(';',i);assert brace>=0 and (semi<0 or brace<semi),(name,'no body')
 i=brace+1;d=1
 while d:d+=(s[i]=='{')-(s[i]=='}');i+=1
 return s[start:i],s[brace+1:i-1]
def tokens(s):return re.findall(r'[A-Za-z_]\w*|[0-9]+|[^\s]',strip_comments(s))
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True)
 for key in ['models','arrays','neon-generation','rvv-generation','caller','native','copy-native','native-model','helpers'] :ap.add_argument('--'+key,type=pathlib.Path,required=True)
 for key in ['neon-body','rvv-body']:ap.add_argument('--'+key,type=pathlib.Path)
 ap.add_argument('--preflight-only',action='store_true');a=ap.parse_args();assert a.jobs==32
 for key,value in vars(a).items():
  if isinstance(value,pathlib.Path):setattr(a,key,value.resolve())
 r=a.run_dir.resolve();r.mkdir(parents=True);root=pathlib.Path(json.loads((P/'ledger.json').read_text())['tools']['repo_root']);lib=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);st=dict(argv=[sys.executable]+sys.argv,jobs=32,partial=True,passed=False,commands=[],gates=[])
 def gate(name,ok,detail=''):
  st['gates'].append(dict(name=name,passed=bool(ok),detail=detail));assert ok,(name,detail)
 def run(cmd,cwd,tag,limit=1800):
  cmd=list(map(str,cmd));z=subprocess.run(cmd,cwd=cwd,capture_output=True,timeout=limit);(r/(tag+'.log')).write_bytes(z.stdout+z.stderr);st['commands'].append(dict(argv=cmd,cwd=str(cwd),rc=z.returncode));gate(tag,z.returncode==0,(z.stdout+z.stderr).decode()[-700:]);return (z.stdout+z.stderr).decode()
 allow={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()};aliases={x.split('.')[-1]:x for x in allow if x.startswith('CNotation.')};aliases['eval_addr']='SeparationLogic.Snaive_C_Rules64.eval_addr'
 def audit(label,report):
  ax={aliases.get(x,x) for x in re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",report,re.M)}-{'Axioms'};gate(label,ax<=allow and 'addr_of_arrow_field_inv' not in report and report.count('Axioms:')+report.count('Closed under the global context')==1,str(sorted(ax)))
 def status(path):
  x=json.loads((path/'status.json').read_text());gate('complete '+str(path),x.get('passed') is True);return x
 try:
  for key in ['models','arrays','caller','native','copy_native','native_model','helpers']:status(getattr(a,key))
  ng=status(a.neon_generation);rg=status(a.rvv_generation)
  gate('library v1.6.2',json.loads((P/'ledger.json').read_text())['library']['version']=='1.6.2')
  own=list((P/'proof/coq').rglob('*.v'))+[P/'spec/observation.v',P/'proof/lib/rvv_tactics.v']
  bad=[]
  for f in own:
   text=strip_comments(f.read_text(),True)
   if re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Hypothesis|Conjecture|Abort|exact_no_check|vm_cast_no_check|native_cast_no_check|addr_of_arrow_field_inv)\b',text):bad.append(str(f.relative_to(P)))
  gate('B1 no unchecked proof escape',not bad,str(bad))
  call_records=[]
  def calls(kind,v,gen,body_name,original,hdr):
   unit=(gen/'unit.c').read_text();pp=(gen/'unit.i').read_text();orig=(P/original).read_text();u,ub=function(unit,body_name);o,_=function(orig,body_name)
   gate(kind+' ordinary C tokens unchanged',tokens(u)==tokens(o));gate(kind+' canonical header literal',hdr.read_text() in unit)
   hclean=strip_comments(hdr.read_text());decls=set(re.findall(r'^\s*(?:void|size_t|int|bool|_Bool)\s+(\w+)\s*\(',hclean,re.M));_,b=function(pp,body_name);used=set(re.findall(r'\b(\w+)\s*\(',b))-{'if','while','for','sizeof'}
   defs=set(re.findall(r'^\s*(?:(?:static|inline|extern)\s+)*(?:void|size_t|int|bool|_Bool)\s+(\w+)\s*\([^;{}]*\)\s*\{',strip_comments(pp),re.M));goal=(gen/'out/unit_goal.v').read_text()
   gate(kind+' called functions covered',used<=decls|defs|{'qcp_assert'},str(sorted(used-decls-defs-{'qcp_assert'})))
   for fn in defs:gate(kind+' body VCs '+fn,bool(re.search(r'^Axiom proof_of_'+re.escape(fn)+r'_',goal,re.M)))
   for fn in (used & decls)-{'qcp_assert'}:
    count=len(re.findall(r'^\s*(?:void|size_t|int|bool|_Bool)\s+'+re.escape(fn)+r'\s*\(',strip_comments(unit),re.M));gate(kind+' unique canonical declaration '+fn,count==1,str(count))
   asserts=re.findall(r'void\s+qcp_assert\s*\([^;{}]*?\)\s*(/\*@.*?\*/);',unit,re.S);canonical_asserts=re.findall(r'void\s+qcp_assert\s*\([^;{}]*?\)\s*(/\*@.*?\*/);',hdr.read_text(),re.S);gate(kind+' identical assertion contracts',bool(asserts) and all(norm(c)==norm('/*@ Require c!=0 && emp Ensure emp */') for c in asserts))
   call_records.append(dict(isa=kind,vlen=v,functions=sorted(used),bodies=sorted(defs),ordinary_token_count=len(tokens(o))))
  calls('NEON',None,a.neon_generation,'test_neon','proof/lowered/neon/unit.normalized.c',lib/'neon/neon_contracts.h')
  for v in [128,256,512]:calls('RVV'+str(v),v,a.rvv_generation/str(v),'test_rvv','proof/lowered/rvv/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.lowered.c',lib/f'rvv/rvv_contracts_vlen{v}.h')
  st['call_closure']=call_records
  run([sys.executable,P/'proof/contract_check.py','--neon-generation',a.neon_generation,'--rvv-generation',a.rvv_generation,'--caller-unit',a.caller/'qcp/unit.i','--run-dir',r/'contracts'],P,'contracts')
  # Link the explicit Coq witness to every public pure conjunct and to native case 0.
  spec=(P/'spec.c').read_text();block=spec[spec.index('int equivalent('):];req=block[block.index('Require')+7:block.index('CharArray::full')];pure=[norm(x) for x in req.rstrip().removesuffix('&&').split('&&') if x.strip()]
  want=['domain(mr,nc,kc,Ps,cn_stride)','capacity(nc,kc,cn_stride,a,w,left)','capacity(nc,kc,cn_stride,a,w,right)','c017b(kc,zp,A,Ps,inv,lo,hi)','output_layout(nc,cn_stride)','params!=0','quantization_params!=0'];gate('witness covers every public pure conjunct',pure==want,str(pure))
  cases=json.loads((a.native/'cases.json').read_text());c=next(x for x in cases if x['name']=='finite_n1_k1_s64')
  witness=json.loads((P/'spec/witness-input.json').read_text())
  gate('witness is native finite_n1_k1_s64',c==witness)
  flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh']+flags+['-Q',a.models,'','-Q',r,'Qd8Final']
  shutil.copy2(P/'proof/coq/SpecWitness.v',r/'SpecWitness.v');audit('witness assumptions',run(base+['SpecWitness.v'],r,'witness'))
  st['witness_source_sha256']=sha(P/'proof/coq/SpecWitness.v')
  if a.preflight_only:
   print('PASS structural gates and witness; body/final module omitted: partial rc=3');return 3
  gate('both body paths supplied',a.neon_body is not None and a.rvv_body is not None)
  nb=status(a.neon_body);rb=status(a.rvv_body);cs=status(a.caller)
  def exact_inventory(d,info):
   goal=(d/'unit_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',goal,re.M);gate('all body fields '+str(d),bool(fields) and set(info['closed'])=={n for n,_ in fields} and not info['pending']);gate('body module '+str(d),(d/'BodyChecked.vo').is_file())
   isa='neon' if d==a.neon_body/'out' else 'rvv'+d.name
   for name,prop in fields:check_recipe(isa,name,goal,(d/('Vc_'+prop+'.v')).read_text())
   gate('direct recipes and no tactic deadlines '+isa,True,'all '+str(len(fields))+' checked proofs')
   return fields
  for generated,checked in [(a.neon_generation/'out',a.neon_body/'out')]+[(a.rvv_generation/str(v)/'out',a.rvv_body/str(v)) for v in [128,256,512]]:
   for filename in ['Model.v','unit_goal.v']:gate('generated proof input identity '+str(checked/filename),(generated/filename).read_bytes()==(checked/filename).read_bytes())
  exact_inventory(a.neon_body/'out',nb)
  for v in [128,256,512]:gate('RVV module checked '+str(v),rb['vlen'][str(v)].get('module_checked'));exact_inventory(a.rvv_body/str(v),rb['vlen'][str(v)])
  cc=(a.caller/'qcp/out/unit_goal.v').read_text();gate('caller inventory complete',len(re.findall(r'^Axiom proof_of_',cc,re.M))==cs['fields'] and (a.caller/'qcp/out/Checked.vo').exists())
  bindings=[('Qd8Neon',a.neon_body/'out'),('Qd8Caller',a.caller/'qcp/out'),('Qd8ArrayMatch',a.arrays)]+[('Qd8Rvv'+str(v),a.rvv_body/str(v)) for v in [128,256,512]]
  for namespace,path in bindings:base+=['-Q',path,namespace]
  text='From Qd8Neon Require Import BodyChecked.\nFrom Qd8Caller Require Import Checked.\n'
  for v in [128,256,512]:text+=f'From Qd8Rvv{v} Require Import BodyChecked.\n'
  text+='From Qd8Final Require Import SpecWitness.\nModule NeonComplete := Qd8Neon.BodyChecked.Checked.\nModule CallerComplete := Qd8Caller.Checked.Checked.\n'
  for v in [128,256,512]:text+=f'Module Rvv{v}Complete := Qd8Rvv{v}.BodyChecked.Checked.\n'
  props=['Qd8Neon.unit_goal.test_neon_return_wit_1']+[f'Qd8Rvv{v}.unit_goal.test_rvv_return_wit_1' for v in [128,256,512]]+['Qd8Caller.unit_goal.equivalent_return_wit_1'];proofs=['NeonComplete.proof_of_test_neon_return_wit_1']+[f'Rvv{v}Complete.proof_of_test_rvv_return_wit_1' for v in [128,256,512]]+['CallerComplete.proof_of_equivalent_return_wit_1']
  term=proofs[-1]
  for pr in reversed(proofs[:-1]):term='(conj '+pr+' '+term+')'
  text+='Theorem final_kernel_closure : '+' /\\ '.join(props)+'.\nProof. exact '+term+'. Qed.\nPrint Assumptions final_kernel_closure.\n'
  (r/'Equivalence.v').write_text(text);audit('complete certificate assumptions',run(base+['Equivalence.v'],r,'complete-certificate'))
  st.update(partial=False,passed=True);print('PASS complete C bodies, caller, exact contracts, witness and final certificate');return 0
 finally:(r/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':sys.exit(main())
