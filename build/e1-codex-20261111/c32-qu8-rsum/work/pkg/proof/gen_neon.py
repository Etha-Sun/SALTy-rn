"""Add only proof annotations to the tool-generated AArch64 body."""
import re,sys
from pathlib import Path
from paths import LIB
src,dest=map(Path,sys.argv[1:]);dest.mkdir(parents=True,exist_ok=False)
s=src.read_text();s=s[s.index('void test_neon('):];before=s
common='UCharArray::full(input@pre,batch@pre+15,A) * data_at(output@pre,unsigned int,Init)'
mask='cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(1,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,cons(0,nil))))))))))))))))))))))))))))))))'
frame=common+' * UCharArray::full(onemask_table,32,rs_mask)'
contract='''/*@ With (A : list Z) (Init : Z)
Require 0 < batch && input != 0 && output != 0 && params != 0 &&
  UCharArray::full(input,batch+15,A) * data_at(output,unsigned int,Init)
Ensure UCharArray::full(input@pre,batch@pre+15,A) *
  data_at(output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) */
'''
s=s[:s.index('{')]+contract+s[s.index('{'):]
outer=f'''/*@ Inv exists (C : list Z), Zlength(C) == 4 && 0 <= batch && batch <= batch@pre &&
  (batch@pre-batch) % 2048 == 0 && input == input@pre+(batch@pre-batch) &&
  rs_mod(rs_sum(C)) == rs_mod(rs_pref(A,batch@pre-batch)) &&
  {frame} * UIntArray::full(vacc0.s,4,C) */\n'''
s=s.replace('  for (; batch >= 2048;',outer+'  for (; batch >= 2048;',1)
inner=f'''/*@ Inv exists (C : list Z) (W : list Z), Zlength(C) == 4 && Zlength(W) == 8 &&
  2048 <= batch && batch <= batch@pre && (batch@pre-batch) % 2048 == 0 &&
  0 <= current_batch && current_batch <= 2048 && current_batch % 16 == 0 &&
  input == input@pre+(batch@pre-batch)+(2048-current_batch) &&
  rs_mod(rs_sum(C)) == rs_mod(rs_pref(A,batch@pre-batch)) &&
  rs_bound(510*((2048-current_batch)/16),W) &&
  rs_sum(W)+rs_pref(A,batch@pre-batch) == rs_pref(A,batch@pre-batch+2048-current_batch) &&
  {frame} * UIntArray::full(vacc0.s,4,C) * UShortArray::full(vacc16_0.s,8,W) */\n'''
s=s.replace('    for (size_t current_batch',inner+'    for (size_t current_batch',1)
tail=f'''/*@ Inv exists (C : list Z) (W : list Z), Zlength(C) == 4 && Zlength(W) == 8 &&
  0 <= batch && batch < 2048 && batch <= batch@pre % 2048 &&
  (batch@pre % 2048-batch) % 16 == 0 && input == input@pre+(batch@pre-batch) &&
  rs_bound(510*((batch@pre % 2048-batch)/16),W) &&
  rs_mod(rs_sum(C)+rs_sum(W)) == rs_mod(rs_pref(A,batch@pre-batch)) &&
  {frame} * UIntArray::full(vacc0.s,4,C) * UShortArray::full(vacc16.s,8,W) */\n'''
s=s.replace('    for (; batch >= 16;',tail+'    for (; batch >= 16;',1)
for v in ['vt0','vt']:
 needle=f'qcpo_vld1q_u8(&{v}, input);'
 s=s.replace(needle,needle[:-1]+' /*@ where base = input@pre, n = batch@pre+15, idx = batch@pre-batch'+ ('+2048-current_batch' if v=='vt0' else '')+', L = A */;')
s=s.replace('qcpo_vld1q_u8(&vonemask, &onemask_table[16 - batch]);','qcpo_vld1q_u8(&vonemask, &onemask_table[16 - batch]) /*@ where base = onemask_table, n = 32, idx = 16-batch, L = rs_mask */;')
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(before)
header=f'#include "{LIB}/neon/neon_contracts.h"\n'+'''/*@ Import Coq Require Import C32.Reduction */
/*@ Extern Coq (rs_sum : list Z -> Z) (rs_pref : list Z -> Z -> Z)
(rs_mod : Z -> Z) (rs_bound : Z -> list Z -> Prop) (rs_mask : list Z) */
/*@ include strategies "c32.strategies" */
struct xnn_qs8_rsum_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
(dest/'kernel.c').write_text(header+s)
