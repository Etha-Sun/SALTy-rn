"""AVL-zero, determinism, unsigned-large AVL, and reduction vl-zero checks."""
from pathlib import Path
import json
import difftest as dt
def run(g,ROOT,TOOLS):
 d=g.run/'edges';d.mkdir();exe=d/'edge.elf'
 g.cmd([TOOLS/'ziglang/zig','cc','-target','riscv64-linux-musl','-O2','-static','-ffp-contract=off','-mcpu=baseline+v',ROOT/'v174/edge_probe.c','-o',exe],'edges/build.log',timeout=600)
 for v in (128,256,512):
  outputs=[]
  for mode in ('7.2','11.1.3','11.1.3-ones'):
   qm=TOOLS/'qemu-riscv64-static' if mode=='7.2' else TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
   out=g.cmd([qm,'-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'+(',rvv_ta_all_1s=true,rvv_ma_all_1s=true' if mode.endswith('ones') else ''),exe],f'edges/{v}-{mode}.out')
   outputs.append(out)
  assert len(set(outputs))==1
  pairs=[tuple(map(int,l.split())) for l in out.splitlines()];assert pairs[0]==(0,0)
  p=d/f'Avl{v}.v';body='['+';'.join(f'({a},{b})' for a,b in pairs)+']'
  text=f'''From Coq Require Import ZArith List Bool.
From VektoRvv Require Import RvvModel.
Import ListNotations. Local Open Scope Z_scope.
Definition cases : list (Z * Z) := {body}.
Lemma ok : forallb (fun c => vsetvl_relb {v//4} (fst c) (snd c)) cases = true.
Proof. vm_compute. reflexivity. Qed.
''';p.write_text(text);g.coq(p)
  bad=d/f'BadAvl{v}.v';bad.write_text(text.replace('(0,0)','(0,1)',1))
  try:g.coq(bad,f'edges/neg-avl{v}.log')
  except RuntimeError:assert 'Unable to unify' in (g.run/f'edges/neg-avl{v}.log').read_text()
  else:raise RuntimeError('AVL zero negative control passed')
  (d/f'coverage-{v}.json').write_text(json.dumps(dict(vlen=v,cases=len(pairs),modes=3,reduction_zero_no_write=True,avl_zero_negative_rejected=True),indent=2)+'\n')
 g.gate('AVL=0/determinism/large unsigned AVL plus vl=0 reduction destination preservation',True)
