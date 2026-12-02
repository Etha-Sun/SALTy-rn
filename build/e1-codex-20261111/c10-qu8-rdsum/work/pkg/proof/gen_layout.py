"""Generate QCP local-struct undef predicates from pinned shared-library types.
This creates layout predicates only, not intrinsic contracts or numerical models.
"""
from pathlib import Path
import re,sys
header=Path(sys.argv[1]);dest=Path(sys.argv[2]);text=header.read_text()
rows=re.findall(r'typedef\s+struct\s+(\w+)\s*\{\s*(unsigned char|unsigned short|unsigned int|unsigned long long)\s+s\[(\d+)\];\s*\}\s*(\w+)\s*;',text)
assert rows
out=['From Coq Require Import ZArith String.','From SimpleC.SL Require Import Mem SeparationLogic.','Import Snaive_C_Rules64.','Local Open Scope string_scope.','Local Open Scope sac.']
for tag,cell,n,name in rows:
 assert tag==name
 arr={'unsigned char':'UCharArray','unsigned short':'UShortArray','unsigned int':'UIntArray','unsigned long long':'UInt64Array'}[cell]
 out+=[f'Definition UndefStructPred{name} (p:Z):Assertion :=',f' {arr}.undef_full (&(p # "{name}" ->ₛ "s")) {n}.']
dest.write_text('\n'.join(out)+'\n');print('layout predicates',len(rows))
