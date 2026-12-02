#!/usr/bin/env python3
"""Insert contracts and loop invariant only; preserve lowered C tokens."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
s=a.lowered.read_text();s=s[s.index('void test_neon('):];original=s
contract='''/*@ With (X : list fp32)
  Require batch > 0 && batch % 4 == 0 && input != 0 && output != 0 &&
    sqrt_ok(batch / 4, X) &&
    FloatArray::full(input, batch / 4 + 3, X) *
    FloatArray::undef_full(output, batch / 4)
  Ensure FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
    FloatArray::full(output@pre, batch@pre / 4, sqrt_values(batch@pre / 4, X)) */
'''
s=s[:s.index('{')]+contract+s[s.index('{'):]
inv='''/*@ Inv exists k,
 k == batch@pre / 4 - batch / 4 && 0 <= batch && batch <= batch@pre && batch % 4 == 0 &&
 batch@pre > 0 && batch@pre % 4 == 0 &&
 input == input@pre + k * sizeof(float) &&
 output == output@pre + k * sizeof(float) && sqrt_ok(batch@pre / 4, X) &&
 FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(output@pre, k, sqrt_values(k, X)) *
 FloatArray::undef_full(output, batch / 4) */
'''
anchor='  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
assert s.count(anchor)==1;s=s.replace(anchor,inv+anchor)
needle='qcpo_vld1q_f32(&vx, input);'
assert s.count(needle)==2
s=s.replace(needle,needle[:-1]+' /*@ where base = input@pre, n = batch@pre / 4 + 3, idx = batch@pre / 4 - batch / 4, S = some_all(X) */;')
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(original)
prefix='''/*@ Import Coq Require Import C24.Model */
/*@ Extern Coq (sqrt_values : Z -> list fp32 -> list fp32)
 (sqrt_ok : Z -> list fp32 -> Prop)
 */
/*@ include strategies "c19_array.strategies" */
/*@ include strategies "neon_array.strategies" */
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
(a.out/'kernel.c').write_text('#include "'+str(a.lib.resolve()/'neon/neon_contracts.h')+'"\n'+prefix+s)
