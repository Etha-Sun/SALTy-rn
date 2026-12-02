(* Tactics of the x86 unit: the generic closer of a verification condition (vc5) and the helpers of the hand proofs. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel RvvArray.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwBlock PackwKern PackwTac PackwX86 PackwX86L PackwX86U.
From PackwRegsX86 Require Import Regs.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Ltac eqring := match goal with |- ?v = _ => is_var v; match goal with H : v = _ |- _ => rewrite H; ring end end.

Ltac fin3 extra := repeat (apply coq_prop_andp_right; [ | first [ assumption | lia | extra ] ]).

Ltac usp := try (unfold UndefStructPred__m256i; csimpl; entailer!).

Ltac vc4 := intros; pre_process; fixsz; try (match goal with H : Zlength _ = ?n |- _ => subst n end); try ksplit; try kbound; try quot2div; try rwnb; try csimpl; try (entailer!); try usp; unfold_names; try (unfold win_ok, bwin_ok in *); try (entailer!); try lia.

(* the residual goals that vc4 leaves, one closer each *)
Ltac vc_const := match goal with | |- (_ <= _)%Z => idtac | |- (_ < _)%Z => idtac | |- (_ = _)%Z => idtac end; vm_compute; first [ reflexivity | discriminate | (intro; discriminate) | lia ].      (* closed arithmetic: shuffle immediates, signed_last_nbits of constants *)
Ltac vc_addr := match goal with |- _ |-- UCharArray.undef_full (?o + _) _ => is_var o; subst o; apply derivable1_refl end.                                                      (* same cell range under two spellings of the address *)
Ltac vc_regundef := apply UIntArray.full_to_undef_full.                                               (* a register that was written is released as an undefined struct *)
Ltac vc_miss_ui :=
  match goal with
  | |- UIntArray.full ?x ?m ?l |-- _ # UInt |-> Znth ?i _ _ ** UIntArray.missing_i _ ?i _ _ _ =>
      sep_apply (UIntArray.full_split_to_missing_i x i m l 0 ltac:(lia)); unfold StoreUIntAsElement.storeA; fixsz; entailer!
  end.
Ltac vc_miss_uc :=
  match goal with
  | |- UCharArray.full ?x ?m ?l |-- _ # UChar |-> Znth ?i _ _ ** UCharArray.missing_i _ ?i _ _ _ =>
      sep_apply (UCharArray.full_split_to_missing_i x i m l 0 ltac:(lia)); unfold StoreUCharAsElement.storeA; fixsz; entailer!
  end.

Ltac vc5 := vc4; try (first [ solve [ vc_const ] | solve [ vc_addr ] | solve [ vc_regundef ] | solve [ vc_miss_ui ] | solve [ vc_miss_uc ] ]).
