(* Model/contract diagnosis only. No native address-range experiment and no
   claim of differing outputs of two fully defined kernel executions. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic ConAssertion.
From MaxPool Require Import ContractModel InputDomain.
From AddressDomain Require Import address_domain_goal.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Definition rebase_p : Z := 16384.
Definition rebase_d : Z := 18446744073709547520.
Definition rebase_row : Z := 12288.

Lemma address_A_generated_VC : address_A_return_wit_1.
Proof.
  unfold address_A_return_wit_1; right; intros.
  unfold mp_u64, derivable1, andp, coq_prop.
  intros m [HT HE]; split; [reflexivity|exact HE].
Qed.

Lemma empty_heap_exists : exists m:model, emp m.
Proof. exists (ConAssertion.empty_state : model). exact ConAssertion.empty_state_is_empty. Qed.

Lemma address_B_generated_VC_false : ~ address_B_return_wit_1.
Proof.
  intro H. destruct empty_heap_exists as [m Hm].
  unfold address_B_return_wit_1 in H. destruct H as [H|H].
  all: specialize (H rebase_d rebase_p rebase_d rebase_p eq_refl eq_refl
    ltac:(unfold rebase_p; lia) ltac:(unfold rebase_p; lia)
    ltac:(unfold rebase_d; lia) ltac:(unfold rebase_d; lia)).
  all: unfold derivable1, andp, coq_prop in H.
  all: specialize (H m (conj I Hm)); destruct H as [Hbad _].
  all: vm_compute in Hbad; discriminate.
Qed.

Example modulo_address_value : mp_u64 (rebase_p+rebase_d)=rebase_row.
Proof. vm_compute; reflexivity. Qed.
Example raw_address_value : rebase_p+rebase_d=18446744073709563904.
Proof. reflexivity. Qed.
Example raw_address_outside_word : 18446744073709551615 < rebase_p+rebase_d.
Proof. unfold rebase_p,rebase_d; lia. Qed.

Definition wrap_F : MPFloatMap :=
  [(12288,mp_zero);(12292,mp_zero);(12296,mp_zero);(12300,mp_zero)].
(* Nine physical pointer slots also cover A's eager first nine table reads.
   The legacy geometry itself only inspects max(1,K) slots. *)
Definition wrap_PT : MPPtrMap :=
  [(4096,16384);(4104,16384);(4112,16384);(4120,16384);(4128,16384);
   (4136,16384);(4144,16384);(4152,16384);(4160,16384)].
Definition wrap_W : list Z := [65536;65540;65544;65548].

Lemma legacy_pixel_geometry_allows_wrap :
  mp_pixel_readable wrap_F wrap_PT 4096 rebase_d 1 1.
Proof.
  unfold mp_pixel_readable. split.
  - unfold mp_ptr_window. split; [lia|]. split; [change (0<=1); lia|].
    intros j Hj. change (0<=j<1) in Hj. assert (j=0) by lia; subst.
    vm_compute; tauto.
  - intros i Hi. change (0<=i<1) in Hi. assert (i=0) by lia; subst.
    change (mp_window wrap_F 12288 4).
    unfold mp_window; split; [lia|]. split; [lia|].
    intros j Hj. assert (j=0 \/ j=1 \/ j=2 \/ j=3) by lia.
    destruct H as [Hj0 | [Hj1 | [Hj2 | Hj3]]]; subst j; vm_compute; tauto.
Qed.

Lemma legacy_geometry_allows_wrap :
  mp_geometry wrap_F wrap_PT wrap_W 1 1 1 4096 rebase_d 0 0 65536 0.
Proof.
  unfold mp_geometry; split.
  - unfold wrap_W; repeat constructor; simpl; intuition lia.
  - intros pixel Hp. assert (pixel=0) by lia; subst.
    change (mp_pixel_readable wrap_F wrap_PT 4096 rebase_d 1 1 /\
      mp_write_window wrap_W 65536 4).
    split; [exact legacy_pixel_geometry_allows_wrap|].
    unfold mp_write_window; split; [lia|]. split; [lia|].
    intros j Hj. assert (j=0 \/ j=1 \/ j=2 \/ j=3) by lia.
    destruct H as [Hj0 | [Hj1 | [Hj2 | Hj3]]]; subst j; vm_compute; tauto.
Qed.

Print Assumptions address_A_generated_VC.
Print Assumptions address_B_generated_VC_false.
Print Assumptions legacy_geometry_allows_wrap.
Print Assumptions empty_heap_exists.
Print Assumptions modulo_address_value.
Print Assumptions raw_address_value.
Print Assumptions raw_address_outside_word.
Print Assumptions legacy_pixel_geometry_allows_wrap.
