from paths import PKG,TOOLS
from pathlib import Path
import json

def run(r):
 d=r.rd/'helper';d.mkdir()
 src=(PKG/'difftest/comparator.c').read_text();assert '#include "../spec/compare.c"' in src and 'int compare_outputs(' not in src
 for side,target in [('neon','aarch64-linux-musl'),('rvv','riscv64-linux-musl')]:
  flags=['-mcpu=baseline+v'] if side=='rvv' else []
  for kind,source,extra in [('compare','comparator.c',[]),('witness','witness.c',['-DTEST_NEON'] if side=='neon' else [])]:
   r.run('helper-build-'+side+'-'+kind,[TOOLS/'ziglang/zig','cc','-target',target,*flags,'-O2','-static','-ffp-contract=off','-fno-fast-math',*extra,PKG/'difftest'/source,'-o',d/(side+'-'+kind)],mem=8)
 _,reference=r.run('helper-neon',[TOOLS/'qemu-aarch64-static',d/'neon-compare'],mem=8)
 r.run('witness-neon',[TOOLS/'qemu-aarch64-static',d/'neon-witness'],mem=8)
 for v in [128,256,512]:
  cpu=f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'
  _,actual=r.run('helper-rvv'+str(v),[TOOLS/'qemu-riscv64-static','-cpu',cpu,d/'rvv-compare'],mem=8)
  assert actual==reference
  r.run('witness-rvv'+str(v),[TOOLS/'qemu-riscv64-static','-cpu',cpu,d/'rvv-witness'],mem=8)
 rows=[]
 for line in reference.splitlines():
  a=list(map(int,line.split()));n=a[0];assert len(a)==2*n+2
  rows.append((a[1:n+1],a[n+1:2*n+1],a[-1]))
 assert len(rows)==393
 zl=lambda x:'['+';'.join(map(str,x))+']'
 data=';\n'.join(f'({zl(a)},{zl(b)},{z})' for a,b,z in rows)
 code='''From Coq Require Import ZArith List Bool.
From Flocq.IEEE754 Require Import Binary.
From VektoRvv Require Import RvvModel.
From SimpleC.SL Require Import FloatLib.
Import ListNotations. Local Open Scope Z_scope.
Definition obs (a b : Z) :=
 (match fp32_compare (of32 a) (of32 b) with Some Eq => true | _ => false end) ||
 (Binary.is_nan 24 128 (of32 a) && Binary.is_nan 24 128 (of32 b)).
Definition rows : list (list Z * list Z * Z) := [
'''+data+'''].
Definition chk (t : list Z * list Z * Z) := let '(a,b,r) := t in
 r =? (if forallb (fun p => obs (fst p) (snd p)) (combine a b) then 1 else 0).
Lemma actual_comparator_body_agrees : forallb chk rows = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions actual_comparator_body_agrees.
'''
 (d/'Actual.v').write_text(code)
 extra=['-Q',d,'C33Helper']
 r.coq('helper-model',d/'Actual.v',extra)
 (d/'Audit.v').write_text('Require C33Helper.Actual.\nPrint Assumptions C33Helper.Actual.actual_comparator_body_agrees.\n')
 _,out=r.coq('helper-audit',d/'Audit.v',extra)
 from prove_unit import audit_text
 allow={x.split('#')[0].strip() for x in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if x.split('#')[0].strip()}
 audit_text(out,1,allow)
 r.state['gates']['actual_comparator_body_difftest_and_nonempty_C_witness']=True
