(* MpHvxK: tactics of the HVX kernel VCs (over-read slack w = 127 in mp_ctx). *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From HvxLib Require Import HvxExt HvxStructModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpTac MpTac2 MpTac3 MpX86 MpX86Ctx MpHvxCtx.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac hx_sz := try (rewrite x86_sz_char in *); try (rewrite x86_sz_uchar in *).
Ltac hx_sub3 := try (repeat rewrite sub3).
Ltac hx_sub := repeat (match goal with H : ?v = _ |- _ => is_var v; subst v end).
Ltac hx_loop := repeat (first [ solve [ repeat split; lia ] | solve [ cancel ] ]).
Ltac hx_mixed :=
  try (unfold hvx_some_all;
       first [ match goal with |- context [CharArray.mixed_full ?p ?n (map (@Some Z) ?l)] => sep_apply (CharArray.full_to_mixed_full p n l); cancel end
             | match goal with |- context [UCharArray.mixed_full ?p ?n (map (@Some Z) ?l)] => sep_apply (UCharArray.full_to_mixed_full p n l); cancel end ]).
Ltac kh_tac :=
  try (entailer!); hx_sub3; try (unfold UndefStructPredHVX_Vector; csimpl); hx_sub3; try hx_sub; hx_loop; hx_mixed;
  try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Ltac hx_ctx0 := first
  [ match goal with H : mp_ctx _ _ _ _ _ _ _ _ _ _ _ 127 |- _ => pose proof (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ H) as Hctx0 end
  | match goal with H : mp_ctxu _ _ _ _ _ _ _ _ _ _ _ 127 |- _ => pose proof (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ (proj1 H)) as Hctx0 end ].
