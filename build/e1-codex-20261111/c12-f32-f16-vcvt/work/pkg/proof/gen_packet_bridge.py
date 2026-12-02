#!/usr/bin/env python3
"""Extract the actual QCP store payload; generate a theorem, never an assumption."""
import pathlib,re,argparse
P=pathlib.Path(__file__).resolve().parents[1]
def generate(goal,out):
 text=pathlib.Path(goal).read_text();body=re.search(r'^Definition test_rvv_return_wit_2 :=(.*?)(?=^Definition )',text,re.M|re.S).group(1)
 start=body.index('(UShortArray.full ');start=body.index(' vl (',start)+4
 depth=0;end=start
 for end in range(start,len(body)):
  depth+=(body[end]=='(')-(body[end]==')')
  if depth==0:break
 expr=body[start:end+1];expr=re.sub(r'fp32_of_real \(([^()]+)\)',r'fp32_of_real ((\1)%R)',expr);tails=sorted(set(re.findall(r'\bT(?:_\d+)?\b',expr)),key=lambda x:0 if x=='T' else int(x[2:]))
 header='''From Coq Require Import ZArith List Lia Reals.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C12 Require Import BlockModels KernelModel Packet.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope.
'''
 proof='''
Proof.
 intros.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - unfold rv_vse_u16_list. rewrite Zlength_vgen by lia.
   rewrite c12_bmap_length, Zlength_sublist by lia. lia.
 - intros j Hj. unfold rv_vse_u16_list in Hj. rewrite Zlength_vgen in Hj by lia.
   unfold c12_bmap.
   rewrite (c12_Znth_map _ _ j 0 (of32 0)) by (rewrite Zlength_sublist;lia).
   rewrite Znth_sublist by lia.
   rewrite c12_literal_hi, c12_literal_lo.
   unfold b_block.
   c12_unfold_vectors. repeat progress c12_lane_normalize.
   rewrite (c12_loaded_lane i vl F V j) by assumption || lia.
   replace (j+(i-vl)) with (j+i-vl) by ring.
   reflexivity.
Qed.
Print Assumptions c12_packet_bridge.
'''
 source=header+'Lemma c12_packet_bridge : forall (vl:Z) (V:list Z) '+''.join('('+t+':list Z) 'for t in tails)+'(i:Z) (F:list fp32),\n 0<=vl -> 0<=i-vl -> i<=Zlength F -> c12_loaded i vl F V ->\n '+expr+' = c12_bmap (sublist (i-vl) i F).\n'+proof
 pathlib.Path(out).write_text(source)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('goal');a.add_argument('out');x=a.parse_args();generate(x.goal,x.out)
