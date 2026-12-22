#!/usr/bin/env python3
"""Insert contracts and loop invariant only; preserve lowered C tokens."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--lowered',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
s=a.lowered.read_text();s=s[s.index('void test_neon('):];original=s
contract='''/*@ With (X Y : list fp32)
  Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && output != 0 &&
    div_len(batch / 4, X, Y) &&
    FloatArray::full(input_a, batch / 4 + 3, X) *
    FloatArray::full(input_b, batch / 4 + 3, Y) *
    FloatArray::undef_full(output, batch / 4)
  Ensure exists (L : list fp32), div_related(batch@pre / 4, X, Y, L) &&
    FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
    FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
    FloatArray::full(output@pre, batch@pre / 4, L) */
'''
s=s[:s.index('{')]+contract+s[s.index('{'):]
inv='''/*@ Inv exists (k : Z) (L : list fp32),
 k == batch@pre / 4 - batch / 4 && 0 <= batch && batch <= batch@pre && batch % 4 == 0 &&
 batch@pre > 0 && batch@pre % 4 == 0 &&
 input_a == input_a@pre + k * sizeof(float) && input_b == input_b@pre + k * sizeof(float) &&
 output == output@pre + k * sizeof(float) && div_len(batch@pre / 4, X, Y) &&
 div_related(k, X, Y, L) &&
 FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(output@pre, k, L) *
 FloatArray::undef_full(output, batch / 4) */
'''
anchor='  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {'
assert s.count(anchor)==1;s=s.replace(anchor,inv+anchor)
for side,model in [('a','X'),('b','Y')]:
 for var in ['va' if side=='a' else 'vb']:
  needle=f'qcpo_vld1q_f32(&{var}, input_{side});'
  assert s.count(needle)==2
  s=s.replace(needle,needle[:-1]+f' /*@ where base = input_{side}@pre, n = batch@pre / 4 + 3, idx = batch@pre / 4 - batch / 4, S = some_all({model}) */;')
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(original)
prefix='''/*@ Import Coq Require Import C23.Model */
/*@ Extern Coq (div_values : Z -> list fp32 -> list fp32 -> list fp32)
 (div_len : Z -> list fp32 -> list fp32 -> Prop)
 (div_related : Z -> list fp32 -> list fp32 -> list fp32 -> Prop)
 */
/*@ include strategies "c23_array.strategies" */
/*@ include strategies "neon_array.strategies" */
struct xnn_f32_default_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
(a.out/'kernel.c').write_text('#include "'+str(a.lib.resolve()/'neon/neon_contracts.h')+'"\n'+prefix+s)
