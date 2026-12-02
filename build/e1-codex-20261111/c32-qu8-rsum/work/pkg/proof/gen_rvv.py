"""Add proof annotations only to the pinned RVV lowering."""
import re,sys
from pathlib import Path
from paths import LIB
src,dest,v=Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]);N=v//4;M=v//32
dest.mkdir(parents=True,exist_ok=False)
s=src.read_text();s=s[s.index('void test_rvv('):];before=s
frame='UCharArray::full(input@pre,batch@pre+15,A) * data_at(output@pre,unsigned int,Init)'
c=f'UIntArray::full(vacc32.s,{M},C)'
cs='rs_mod(Znth(0,C,0)) == rs_mod(rs_pref(A,batch@pre-batch))'
contract=f'''/*@ With (A : list Z) (Init : Z) (vf : Z -> Z)
Require 0 < batch && input != 0 && output != 0 && params != 0 && vsl_ok({N},vf) &&
  UCharArray::full(input,batch+15,A) * data_at(output,unsigned int,Init)
Ensure UCharArray::full(input@pre,batch@pre+15,A) *
  data_at(output@pre,unsigned int,rs_mod(Init+rs_pref(A,batch@pre))) */
'''
s=s[:s.index('{')]+contract+s[s.index('{'):]
outer=f'''/*@ Inv exists (C : list Z), Zlength(C) == {M} && 0 <= batch && batch <= batch@pre &&
input == input@pre+(batch@pre-batch) && {cs} &&
{frame} * {c} */\n'''
s=s.replace('  while (batch >= pinned_chunk_size)',outer+'  while (batch >= pinned_chunk_size)',1)
# Four pending vectors at input - 4*N, followed by the next load group.
ws=' * '.join(f'UShortArray::full(vacc16_{j}.s,{N},W{j})' for j in range(4))
vs=' * '.join(f'UCharArray::full(vt{j}.s,{N},rs_win(batch@pre-batch+(62-iters)*4*{N}+{j*N},{N},A))' for j in range(4))
bounds=' && '.join(f'rs_bound(255*(62-iters),W{j})' for j in range(4))
sumw='+'.join(f'rs_sum(W{j})' for j in range(4))
inner=f'''/*@ Inv exists (C : list Z) (W0 : list Z) (W1 : list Z) (W2 : list Z) (W3 : list Z),
Zlength(C) == {M} && Zlength(W0) == {N} && Zlength(W1) == {N} && Zlength(W2) == {N} && Zlength(W3) == {N} &&
{252*N} <= batch && batch <= batch@pre && 0 < iters && iters <= 62 &&
input == input@pre+(batch@pre-batch)+(63-iters)*4*{N} &&
{bounds} && {cs} &&
{sumw}+rs_pref(A,batch@pre-batch) == rs_pref(A,batch@pre-batch+(62-iters)*4*{N}) &&
{frame} * {c} * {ws} * {vs} */\n'''
s=s.replace('    while (1) {',inner+'    while (1) {',1)
# The remainder loop's pending vector is the one immediately before input.
rem=f'''/*@ Inv exists (C : list Z) (W : list Z), Zlength(C) == {M} && Zlength(W) == {N} &&
0 <= batch && batch < {N} && batch <= batch@pre &&
0 < num_full_vecs && num_full_vecs < 252 && 0 < iters && iters < num_full_vecs &&
num_full_vecs*{N}+batch <= batch@pre &&
input == input@pre+(batch@pre-batch)-iters*{N} &&
rs_bound(255*(num_full_vecs-iters-1),W) &&
rs_mod(Znth(0,C,0)+rs_sum(W)) == rs_mod(rs_pref(A,batch@pre-batch-(iters+1)*{N})) &&
{frame} * {c} * UShortArray::full(vacc16.s,{N},W) *
UCharArray::full(vt.s,{N},rs_win(batch@pre-batch-(iters+1)*{N},{N},A)) */\n'''
# Only the second loop remains without an annotation.
pos=s.index('      while (1) {');s=s[:pos]+rem+s[pos:]
join=f'''/*@ Assert exists (C : list Z),
0 <= batch && batch < {N} && batch <= batch@pre && vsl_ok({N},vf) &&
input == input@pre+(batch@pre-batch) && output == output@pre && params == params@pre &&
vlmax == {N} && pinned_chunk_iters == 252 && pinned_chunk_size == {252*N} && Zlength(C) == {M} &&
rs_mod(Znth(0,C,0)) == rs_mod(rs_pref(A,batch@pre-batch)) &&
{frame} * {c} */
'''
anchor='  // Handle the final fractional vector using VL-predication.'
assert s.count(anchor)==1
s=s.replace(anchor,join+anchor)
s=s.replace('__riscv_vsetvl_e8m2(batch);','__riscv_vsetvl_e8m2(batch) /*@ where vf = vf */;')
# Input loads use their pointer's exact offset as a where hint, preserving the call.
pat=r'qcp_p_vle8_v_u8m2\(&([a-zA-Z0-9_]+), ([^;]*), ([^;,]+)\);'
s=re.sub(pat,lambda m:m[0][:-1]+f' /*@ where b = input@pre, n = batch@pre+15, L = A */;',s)
def tokens(t):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S))
assert tokens(s)==tokens(before)
layout=dest/'layout';layout.mkdir()
text='From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n'
for ty,pred,count in [('vuint8m2_t','UCharArray',N),('vuint16m4_t','UShortArray',N),('vuint32m1_t','UIntArray',M)]:
 text+=f'Definition UndefStructPred{ty} (p : Z) : Assertion := {pred}.undef_full &(p # "{ty}" ->ₛ "s") {count}.\n'
(layout/'Layout.v').write_text(text)
header=f'#include "{LIB}/rvv/rvv_contracts_vlen{v}.h"\n'+'''/*@ Import Coq Require Import C32.Reduction */

/*@ Extern Coq (rs_sum : list Z -> Z) (rs_pref : list Z -> Z -> Z)
(rs_mod : Z -> Z) (rs_bound : Z -> list Z -> Prop) (rs_win : Z -> Z -> list Z -> list Z) */
/*@ include strategies "c32.strategies" */
struct xnn_qs8_rsum_params { char unused; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define NULL ((void *)0)
#define XNN_OOB_READS
'''
header+=f'/*@ Import Coq Require Import C32Layout{v}.Layout */\n'
(dest/'kernel.c').write_text(header+s)
