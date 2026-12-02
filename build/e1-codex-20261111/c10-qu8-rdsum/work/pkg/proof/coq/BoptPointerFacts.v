From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qu8Rdsum Require Import BoptModel RowFacts.
From BoptVCs Require Import BoptFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition b_valid (M:RDMap):Prop :=forall p,rd_present M p ->0<=p<=18446744073709551615.
Lemma b_mem_valid : forall M,rd_mem M |-- “b_valid M”.
Proof.
 unfold derivable1,coq_prop,rd_mem,b_valid;intros M h[? [? H]]p[v Hp].
 specialize(H p);rewrite Hp in H;destruct H as[HV _].
 unfold isvalidptr_char in HV;change (p>=0 /\ p<=18446744073709551615) in HV;lia.
Qed.
Lemma b_gate_advance8 : forall M base rows channels stride col done remaining k,
 b_valid M ->rd_inputs M base rows channels stride ->
 0<base ->0<=stride ->0<=col<channels ->0<=done ->0<=k<8 ->
 done+remaining=rows -> 8<=remaining ->
 b_gate (remaining-8) k
  ((base+col+(done+k)*stride)+b_u64 (8*stride))
  (base+col+(done+8+k)*stride).
Proof.
 intros M base rows channels stride col done remaining k HV HI HB HS HC HD HK HE HR.
 unfold b_gate;destruct(Z_le_gt_dec (remaining-8) k);[left;lia|right].
 assert (HP:rd_present M (base+(done+8+k)*stride+col)).
 { apply HI;lia. }
 specialize(HV _ HP).
 assert(HI8:0<=8*stride<18446744073709551616) by nia.
 unfold b_u64;rewrite Z.mod_small by assumption;ring.
Qed.
Print Assumptions b_mem_valid.
Print Assumptions b_gate_advance8.
Lemma b_rem_sub8 : forall n,Z.rem n 8=0 ->Z.rem (n-8) 8=0.
Proof.
 intros n H;pose proof(Z.quot_rem n 8 ltac:(lia)) as HQ.
 replace(n-8) with((Z.quot n 8-1)*8) by nia.
 apply Z.rem_mul;lia.
Qed.
Print Assumptions b_rem_sub8.
