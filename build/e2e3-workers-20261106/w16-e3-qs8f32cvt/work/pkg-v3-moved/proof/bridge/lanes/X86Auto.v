(* Generic proof tactics for the verification conditions that QCP emits for the AVX2 unit (adapted from the tactic set
   of the reviewed E3-22 package). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From SimpleC.SL Require Export Mem SeparationLogic.
From VcvtLanes Require Import AvxLanes X86Model.
From VcvtLanes Require Import Land7.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac vc_unf :=
  try unfold UndefStructPred__m256; try unfold UndefStructPred__m256i;
  try unfold UndefStructPred__m128; try unfold UndefStructPred__m128i.

Ltac vc_pure := first [ assumption | reflexivity | lia | auto ].

Ltac lia_ne := first [ lia | match goal with
  | H : ?a <> ?b |- _ => apply Z.lt_gt_cases in H; destruct H as [H|H]; lia_ne end ].

Ltac non_arith T := lazymatch T with (_ < _) => fail | (_ <= _) => fail | (_ > _) => fail | (_ >= _) => fail | (_ <> _) => fail | (_ = _) => fail | _ => idtac end.

Ltac vc_clr := repeat (match goal with H : ?T |- _ => non_arith T; clear H end).

Ltac vc_dm := repeat match goal with
  | |- context[?x / 4] => let q := fresh "q" in pose proof (Z.div_mod x 4 ltac:(lia)); set (q := x / 4) in *; clearbody q
  | H : context[?x / 4] |- _ => let q := fresh "q" in pose proof (Z.div_mod x 4 ltac:(lia)); set (q := x / 4) in *; clearbody q
  end.

Ltac vc_norm := try (simpl in *; rewrite ?Z.shiftr_div_pow2 in * by lia; simpl in *);
  try change (Z.pow_pos 2 2) with 4 in *.

Ltac vc_arith := vc_clr; try (simpl in *; rewrite ?Z.shiftr_div_pow2 in * by lia; simpl in *); vc_land;
  try change (Z.pow_pos 2 2) with 4 in *; try rewrite ?Z.rem_mod_nonneg in * by lia; vc_dm; lia_ne.

Ltac vc_addr := simpl; try rewrite ?Z.add_0_r; repeat rewrite Z.add_assoc; simpl; try rewrite ?Z.add_0_r.
Ltac vc_addr1 := simpl; try rewrite ?Z.add_0_r; repeat (rewrite <- Z.add_assoc; simpl); try rewrite ?Z.add_0_r.
Ltac vc_fin := first [ solve [ vc_addr; cancel; repeat (solve [ vc_arith ]) ] | solve [ vc_addr1; cancel; repeat (solve [ vc_arith ]) ] ].

Ltac vc_lits := repeat match goal with
  | |- context[Z.quot ?a ?b] =>
      let m := eval vm_compute in (Z.quot a b) in
      match m with | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      (replace (Z.quot a b) with m by reflexivity)
  | |- context[Z.shiftr ?a ?b] =>
      let m := eval vm_compute in (Z.shiftr a b) in
      match m with | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      (replace (Z.shiftr a b) with m by reflexivity)
  end.

Ltac vc_resid := first
  [ solve [ vc_lits; cancel ] | solve [ vc_pure ] | solve [ vc_arith ]
  | solve [ vc_unf; csimpl; cancel; try vc_arith ] | solve [ vc_unf; cancel; try vc_arith ] ].

Ltac vc_exs := first
  [ match goal with |- _ |-- EX _ : Z, _ => idtac end;
    match goal with v : Z |- _ => Exists v; vc_exs end
  | idtac ].

Ltac vc_u2u := repeat match goal with
  | |- ?A |-- ?B =>
    match B with context[UIntArray.undef_full ?p ?n] =>
      match A with context[UIntArray.full p n ?l] =>
        sep_apply (UIntArray.full_to_undef_full p n l) end end end.

Ltac pre_fast := intros; poly_store_unfold; Rename pre_process_pure.

Ltac vc_undef_addr := try unfold UndefStructPred__m128; try csimpl;
  try match goal with |- context[FloatArray.undef_full (?b + (4 + 2) * ?s) ?n] =>
    replace (b + (4 + 2) * s) with (b + 4 * s + 2 * s) by (simpl; lia) end.

Ltac vc_auto := vc_unf; first
  [ solve [ intros; unfold derivable1, andp, coq_prop; intros; split; lia ]
  | solve [ intros; pre_process; subst; vc_u2u; vc_exs; entailer!; try (solve [ vc_fin ]); try vc_resid ]
  | solve [ intros; pre_process; subst; vc_u2u; try csimpl; entailer!;
            first [ solve [ vc_pure ] | solve [ vc_arith ] ] ]
  | solve [ intros; pre_process; subst; vc_u2u; try csimpl; repeat (Exists _); entailer!; try cancel; try vc_arith ] ].
