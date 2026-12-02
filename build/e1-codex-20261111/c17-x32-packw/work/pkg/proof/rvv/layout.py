from pathlib import Path
import re,json,hashlib
LIB=Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6.6')
def generate(goal,out,vlen):
 header=LIB/f'rvv/rvv_contracts_vlen{vlen}.h';pub=header.read_text()
 pre='''From Coq Require Import ZArith Strings.String Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.
''';records=[]
 for name in sorted(set(re.findall(r'\bUndefStructPred(\w+)\b',Path(goal).read_text()))):
  m=re.search(r'typedef\s+struct\s+'+name+r'\s*\{\s*unsigned\s+int\s+s\[(\d+)\];\s*\}\s*'+name+r'\s*;',pub);assert m,name
  count=int(m[1]);records.append(dict(type=name,count=count))
  pre+=f'''Definition UndefStructPred{name}(p:Z):Assertion := UIntArray.undef_full (&(p # "{name}" ->ₛ "s")) {count}.
Lemma c17_alloc_{name}: forall L:lvalue_expr,
 UndefStructPred{name}(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full(eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s"))){count}.
Proof. intros. unfold UndefStructPred{name}. rewrite eval_addr. entailer_with ltac:(lia). Qed.
Print Assumptions c17_alloc_{name}.
'''
 Path(out).write_text(pre)
 Path(out).with_suffix('.json').write_text(json.dumps(dict(header_sha256=hashlib.sha256(header.read_bytes()).hexdigest(),structs=records),indent=2)+'\n')
 return records
