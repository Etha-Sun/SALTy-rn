from paths import PKG,LIB
from prove_unit import audit_text
from pathlib import Path
import re,json,sys,hashlib

def contracts(text,name):
 pat=r'(?m)^\s*(?:void|size_t)\s+'+re.escape(name)+r'\s*\([^;{}]*?\)\s*/\*@.*?\*/'
 return [m.group(0).lstrip() for m in re.finditer(pat,text,re.S)]
def intrinsic_equal(source,used,name):
 a=contracts(source,name);return bool(a) and a==contracts(used,name)
def calls(text):
 text=re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S)
 return set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',text))
def contracts_gate(r):
 rd=r.rd;records=[]
 for side in ['neon','rvv128','rvv256','rvv512']:
  u=rd/side;flat=(u/'flat/kernel.c').read_text();name='test_neon' if side=='neon' else 'test_rvv'
  mine=contracts(flat,name);assert len(mine)==1
  for v in [128,256,512]:
   if side!='neon' and side!='rvv'+str(v):continue
   other=contracts((rd/f'spec{v}/flat/kernel.c').read_text(),name);assert other==mine
   records.append(dict(function=name,vlen=v,byte_identical=True))
  body=(u/'kernel.c').read_text();body=body[body.index('void '+name+'('):]
  native={n for n in calls(body) if n.startswith(('qcpo_','qcp_copy_','qcp_p_','__riscv_'))}
  allowed={'assert','qcp_assert',name,'sizeof','if','while','for'}|native
  assert calls(body)<=allowed, calls(body)-allowed
  source=(LIB/'neon/neon_contracts.h').read_text() if side=='neon' else (LIB/f'rvv/rvv_contracts_vlen{side[3:]}.h').read_text()+(LIB/f'rvv/rvv_avl0_contracts_vlen{side[3:]}.h').read_text()
  for n in sorted(native):
   originals=contracts(source,n);used=contracts(flat,n)
   assert intrinsic_equal(source,flat,n),(side,n,'intrinsic contract bytes differ')
   for c in originals:
    for a,b in [('Require','Require '),('Ensure','Ensure '),('<=','<')]:
     if a in c:
      mutated=flat.replace(c,c.replace(a,b,1),1)
      assert mutated!=flat and not intrinsic_equal(source,mutated,n)
   records.append(dict(side=side,intrinsic=n,variants=len(originals),byte_identical=True,mutations_rejected=True))
  records.append(dict(side=side,call_closure=sorted(native|{'qcp_assert'})))
 # Kernel declaration/spec mutations use the exact same byte comparator.
 for v in [128,256,512]:
  for n in ['test_neon','test_rvv']:
   c=contracts((rd/f'spec{v}/flat/kernel.c').read_text(),n)[0]
   for a,b in [('Require','Require '),('Ensure','Ensure '),('<=','<')]:
    mutant=c.replace(a,b,1);assert mutant!=c
    changed=(rd/f'spec{v}/flat/kernel.c').read_text().replace(c,mutant,1)
    original=contracts((rd/('neon' if n=='test_neon' else 'rvv'+str(v))/'flat/kernel.c').read_text(),n)
    assert contracts(changed,n)!=original
 (rd/'contracts-and-closure.json').write_text(json.dumps(records,indent=2)+'\n')
 r.state['gates']['contracts_byte_equality_mutations_and_call_closure']=True

def finish(r,ledger,allow):
 rd=r.rd
 assert set(r.state['units'])=={'neon','rvv128','rvv256','rvv512','spec128','spec256','spec512'}
 assert all(r.state['proof_units'][u]['passed'] for u in r.state['units'])
 assert calls((PKG/'spec.c').read_text())<={'equivalent','test_neon','test_rvv','compare_outputs','sizeof'}
 assert calls((PKG/'spec/compare.c').read_text())<={'compare_outputs','if','for'}
 contracts_gate(r)
 b1=[]
 for rel in r.state['units']:
  _,out=r.run('B1-'+rel,[sys.executable,PKG/'proof/lib/scan_goal.py',rd/rel/'qcp/kernel_goal.v'])
  assert re.search(r'[1-9][0-9]* VCs',out) and '0 VCs with duplicate-address LHS' in out,(rel,out)
  b1.append(dict(unit=rel,output=out))
 (rd/'b1.json').write_text(json.dumps(b1,indent=2)+'\n');r.state['gates']['B1']=True
 # All local numerical lemmas are audited in an import-only context.
 audit='';targets=[]
 for src in sorted((rd/'coq/own').glob('*.v')):
  text=src.read_text();assert not re.search(r'\b(?:Admitted|Axiom|Parameter|Abort)\b',text),src.name
  names=re.findall(r'^(?:Lemma|Theorem) (\w+)',text,re.M)
  audit+=f'Require C34.{src.stem}.\n';targets += [f'C34.{src.stem}.{n}' for n in names]
 audit+='\n'.join('Print Assumptions '+n+'.' for n in targets)+'\n'
 (rd/'MathAudit.v').write_text(audit);_,out=r.coq('MathAudit',rd/'MathAudit.v');audit_text(out,len(targets),allow)
 r.state['gates']['math_and_witness_assumptions']=True
 assert 'require_witness' in (rd/'coq/own/Witness.v').read_text()
 # Fresh native executions and fresh Coq model data, including actual copy bodies.
 r.run('original-kernel-difftest',[sys.executable,PKG/'proof/run_originals.py',rd/'originals'],seconds=1200)
 st=json.loads((rd/'originals/status.json').read_text());assert st['passed'] and not st['whole_kernel_verified']
 assert all(x['first_counterexample']==dict(case=['0','256','3f800000','1'],lane=0,a='c3800000',b='00000000') for x in st['results'].values())
 r.run('lowering-difftest',[sys.executable,PKG/'proof/run_lowered.py',rd/'lowered-diff',rd/'lower',rd/'originals'],seconds=1200)
 assert json.loads((rd/'lowered-diff/status.json').read_text())['copy_bodies_executed']
 r.state['gates']['original_counterexample_and_lowering_difftest']=True
 r.run('intrinsic-difftest',[sys.executable,PKG/'proof/difftest.py','--jobs',r.jobs,'--run-dir',rd/'intrinsics'],seconds=6900,mem=64)
 st=json.loads((rd/'intrinsics/status.json').read_text());assert st['passed'] and len(st['counts']['neon'])==16
 assert 'neon_copy' in st['counts'] and 'rvv_copy' in st['counts']
 r.state['gates']['intrinsic_models_and_actual_copy_bodies_difftest']=True
 from helper_gate import run
 run(r)
 # Required compiler premises must be present on every native kernel/helper compile.
 for sub in [rd/'originals/status.json',rd/'lowered-diff/status.json',rd/'intrinsics/status.json']:
  s=json.loads(sub.read_text())
  for c in s['commands']:
   a=list(map(str,c['argv']))
   if 'cc' in a:assert '-ffp-contract=off' in a and '-fno-fast-math' in a and any(x in a for x in ['-O2','-O0'])
 r.state['gates']['compiler_environment_flags']=True
