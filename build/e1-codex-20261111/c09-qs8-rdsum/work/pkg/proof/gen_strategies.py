#!/usr/bin/env python3
from pathlib import Path
P=Path(__file__).resolve().parents[1];D=P/'proof/c/ReadMap'
s='''#include "rdsum_def.h"
id : 1
priority : core(2)
left : rd_mem(?M) at 0
right : CharArray::full(?p, ?n, ?L) at 1
check : infer(0<=n); infer(rd_window(M,p,n));
action : left_erase(0);
         right_erase(1);
         left_add(rd_rest(M,p,n));
         right_add(0<=n);
         right_add(rd_window(M,p,n));
         right_add(L==rd_read(M,p,n));

id : 2
priority : core(0)
left : rd_rest(?M,?p,?n) at 0
       CharArray::full(p,n,rd_read(M,p,n)) at 1
action : left_erase(1);
         left_erase(0);
         left_add(rd_mem(M));
'''
proofs=['pre_process_default. sep_apply (rd_read_open M0 p n ltac:(lia) ltac:(assumption)); cancel. pre_process_default. Intros_p Hx. Intros_p Hw. Intros_p Heq. subst L. entailer!.',
        'pre_process_default. sep_apply (rd_read_close M0 p n); entailer!.']
for k,(A,T) in enumerate([('Int','int'),('UInt','unsigned int'),('UShort','unsigned short'),('UChar','unsigned char'),('Char','char')]):
 start=10+k*10
 entries=[
 (1,f'left : {A}Array::full(?p,?n,?l1) at 0\nright : {A}Array::full(?q,?m,?l2) at 1\ncheck : infer(q==p); infer(n==m);\naction : left_erase(0); right_erase(1); right_add(l1==l2);', 'pre_process_default. Intros. subst. entailer!; pre_process_default; entailer!.'),
 (1,f'left : {A}Array::undef_full(?p,?n) at 0\nright : {A}Array::undef_full(?q,?m) at 1\ncheck : infer(q==p); infer(n==m);\naction : left_erase(0); right_erase(1);','pre_process_default. subst. entailer!; pre_process_default; entailer!.'),
 (2,f'left : {A}Array::full(?p,?n,?l) at 0\nright : {A}Array::undef_full(?q,?m) at 1\ncheck : infer(q==p); infer(0<=m); infer(m<=n);\naction : left_erase(0); left_add({A}Array::undef_full(p,m)); left_add({A}Array::full(pointer_offset(p,m,{T}),n-m,sublist{{Z}}(m,n,l)));',f'pre_process_default. subst q. sep_apply ({A}Array.full_split_to_full p m n l ltac:(lia)). sep_apply {A}Array.full_to_undef_full. unfold Store{A}AsElement.sizeA. entailer!; pre_process_default; entailer!.'),
 (2,f'left : {A}Array::full(?p,?n1,?l1) at 0\n       {A}Array::full(?q,?n2,?l2) at 1\nright : {A}Array::full(p,?n,?l) at 2\ncheck : infer(0<=n1); infer(n1<=n); infer(q==pointer_offset(p,n1,{T})); infer(n==n1+n2);\naction : left_erase(1); left_erase(0); left_add({A}Array::full(p,n,app{{Z}}(l1,l2)));',f'pre_process_default. subst. pose proof ({A}Array.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia)) as E. replace(n1+n2-n1) with n2 in E by lia. unfold Store{A}AsElement.sizeA in E. sep_apply E. entailer!; pre_process_default; entailer!.'),
 (1,f'right : {A}Array::full(?p,?n,?l) at 0\ncheck : infer(n==0);\naction : right_erase(0); right_add(l==nil{{Z}});',f'pre_process_default. Intros. subst. rewrite {A}Array.full_empty. entailer!; pre_process_default; entailer!.'),
 (1,f'right : {A}Array::undef_full(?p,?n) at 0\ncheck : infer(n==0);\naction : right_erase(0);',f'pre_process_default. subst. rewrite {A}Array.undef_full_empty. entailer!; pre_process_default; entailer!.'),
 (2,f'left : {A}Array::full(?p,?n,?l) at 0\nright : {A}Array::full(?q,?m,?l2) at 1\ncheck : infer(q==p); infer(0<=m); infer(m<n);\naction : left_erase(0); left_add({A}Array::full(p,m,sublist{{Z}}(0,m,l))); left_add({A}Array::full(pointer_offset(p,m,{T}),n-m,sublist{{Z}}(m,n,l)));',f'pre_process_default. subst q. sep_apply ({A}Array.full_split_to_full p m n l ltac:(lia)). unfold Store{A}AsElement.sizeA. entailer!; pre_process_default; entailer!.'),
 (1,f'left : {A}Array::full(?p,?n,?l) at 0\ncheck : absense(Zlength{{Z}}(l)==n);\naction : left_add(Zlength{{Z}}(l)==n);',f'pre_process_default. prop_apply {A}Array.full_Zlength. entailer!.'),
 (0,f'left : {A}Array::full(?p,?n,?l) at 0\ncheck : infer(n==0);\naction : left_erase(0); left_add(l==nil{{Z}});',f'pre_process_default. subst n. prop_apply ({A}Array.full_Zlength p 0 l). Intros_p Hlen. assert(l=nil)as ->. {{ destruct l;[reflexivity|rewrite Zlength_cons in Hlen;pose proof(Zlength_nonneg l);lia]. }} rewrite {A}Array.full_empty. entailer!.'),
 (0,f'left : {A}Array::undef_full(?p,?n) at 0\ncheck : infer(n==0);\naction : left_erase(0);',f'pre_process_default. subst n. rewrite {A}Array.undef_full_empty. entailer!.')]
 for j,(priority,rule,pr) in enumerate(entries):
  rid=start+j
  if A=='UInt' and j in (0,1,2,6):
   rule=rule.replace('(?q,?m','(p,?m').replace('infer(q==p); ','')
   pr=pr.replace('subst q. ','')
  if A=='UShort':
   pr=pr.replace('sep_apply E.', 'rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; sep_apply E.')
   pr=pr.replace('entailer!;', 'rewrite ?sizeof_ushort, ?sizeof_char in *; rdsum_norm_addr; entailer!;')
   rule=rule.replace('pointer_offset(p,m,unsigned short)','pointer_offset(p,2*m,char)').replace('pointer_offset(p,n1,unsigned short)','pointer_offset(p,2*n1,char)')
  s+=f'\nid : {rid}\npriority : core({priority})\n'+rule+'\n';proofs.append((rid,pr))
s+='\nid : 100\npriority : core(2)\nleft : IntArray::full(?p,?n1,?l1) at 0\n       IntArray::full(?q,?n2,?l2) at 1\nright : IntArray::full(p,?n,?l) at 2\ncheck : infer(0<n1); infer(0<n2); infer(n1+n2<=n); infer(q==pointer_offset(p,n1,int));\naction : left_erase(1); left_erase(0); left_add(IntArray::full(p,n1+n2,app{Z}(l1,l2)));\n'
proofs.append((100,'pre_process_default. subst q. pose proof(IntArray.full_merge_to_full p n1 (n1+n2) l1 l2 ltac:(lia))as E. replace(n1+n2-n1)with n2 in E by lia. unfold StoreIntAsElement.sizeA in E. sep_apply E. entailer!;pre_process_default;entailer!.'))
s+='\nid : 101\npriority : core(1)\nleft : IntArray::full(?p,?n,?l) at 0\nright : store(p,int,?v) at 1\ncheck : infer(0<n);\naction : right_erase(1); left_erase(0); left_add(IntArray::missing_i(p,0,0,n,l)); right_add(v==Znth{Z}(0,l,0));\nid : 102\npriority : post(3)\nleft : IntArray::missing_i(?p,0,0,?n,?l) at 0\n       store(p,int,?v) at 1\ncheck : infer(0<n);\naction : left_erase(1); left_erase(0); left_add(IntArray::full(p,n,replace_Znth{Z}(0,v,l)));\n'
proofs.append((101,'pre_process_default. cbn [poly_store]. pose proof(IntArray.full_split_to_missing_i p 0 n l 0 ltac:(lia))as E. unfold StoreIntAsElement.storeA,StoreIntAsElement.sizeA in E. rewrite sizeof_int in E. replace(p+0*4)with p in E by lia. sep_apply E. entailer!;pre_process_default;entailer!. Intros_r v. apply_sepcon_adjoint. pre_process_default. subst v. entailer!.'))
proofs.append((102,'pre_process_default. cbn [poly_store]. pose proof(IntArray.missing_i_merge_to_full p 0 n v l ltac:(lia))as E. unfold StoreIntAsElement.storeA,StoreIntAsElement.sizeA in E. rewrite sizeof_int in E. replace(p+0*4)with p in E by lia. sep_apply E. entailer!;pre_process_default;entailer!.'))
(D/'rdsum.strategies').write_text(s)
header='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From Qs8Rdsum Require Import MemoryModel ArrayWindow.
From RdsumStrategies Require Import rdsum_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope string.
Ltac rdsum_norm_addr := repeat match goal with
 | |- context[?p + 2 * ?i * 1] => replace (p+2*i*1) with (p+i*2) by lia
 end.
'''
for rid,pr in [(1,proofs[0]),(2,proofs[1]),*proofs[2:]]:
 header+=f'Lemma rdsum_strategy{rid}_correctness : rdsum_strategy{rid}.\nProof. {pr} Qed.\nPrint Assumptions rdsum_strategy{rid}_correctness.\n'
(D/'rdsum_strategy_proof.v').write_text(header)
