(* A relational register can be followed through a fixed FMA history. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From C04Actual Require Import FmaFacts FmaPropagation LaneFacts.
Local Open Scope Z_scope.
Definition reg_observes (X:list Z) (canonical:Z->Z) :=
 reg_range X /\ (forall j, 0<=j<4 -> bits_related (lane j X) (canonical j)) /\
 (forall j, 0<=j<4 -> 0<=canonical j<4294967296).
Lemma reg_observes_self : forall X, reg_range X -> reg_observes X (fun j=>lane j X).
Proof. intros X HX; split; [assumption|]; split; [intros;left;reflexivity|assumption]. Qed.
Lemma reg_observes_fma : forall A B V imm R canonical,
 reg_observes A canonical -> reg_range B -> reg_range V -> 0<=imm<4 ->
 n_vfmaq_laneq_f32_rel A B V imm R ->
 reg_observes R (fun j=>nl_fma (canonical j) (lane j B) (lane imm V)).
Proof.
 intros A B V imm R canonical [HA [HO HC]] HB HV Hi HR.
 split; [exact (fma_laneq_range A B V imm R HA HB HV Hi HR)|].
 split; intros j Hj.
 - exact (fma_laneq_observe A B V imm R (canonical j) j HA HB HV Hi Hj (HC j Hj) (HO j Hj) HR).
 - apply fma_range; auto.
Qed.
Print Assumptions reg_observes_self.
Print Assumptions reg_observes_fma.
