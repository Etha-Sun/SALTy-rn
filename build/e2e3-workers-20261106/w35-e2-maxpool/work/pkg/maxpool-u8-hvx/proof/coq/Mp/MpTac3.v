(* Tactics for the chunk-level manual VCs (addresses, carve/uncarve). *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpPtr MpTac MpTac2.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac ctx_K_pose :=
  match goal with
  | H : mp_ctx ?T ?F ?Out ?fb ?K ?io ?is ?st ?oi ?C ?P 0 |- _ =>
      pose proof (ctx_K T F fb K io is st oi C P Out H) as HK0;
      pose proof (ctx_K_le T F fb K io is st oi C P Out H) as HK1
  end.

(* the 64-bit address fact `(i + input_offset) = mp_addr ...` for slot k of pass 0 of pixel p *)
Ltac use_addr_wrap p k :=
  match goal with
  | H : mp_ctx ?T ?F ?Out ?fb ?K ?io ?is ?st ?oi ?C ?P 0 |- _ =>
      exact (addr_wrap T F fb K io is st oi C P Out H p (mp_ent K 0 k) ltac:(lia)
               ltac:(pose proof (ent_range K 0 k (ctx_K T F fb K io is st oi C P Out H) ltac:(lia) ltac:(lia) (or_introl eq_refl)); lia))
  end.

Lemma sizeof_char_Z : sizeof_front_end_type FET_char = 1.
Proof. reflexivity. Qed.

(* address fact for slot k of pass t (needs 9 * t < K among the hypotheses) *)
Ltac use_addr_wrap_t p t k Hn :=
  match goal with
  | H : mp_ctx ?T ?F ?Out ?fb ?K ?io ?is ?st ?oi ?C ?P 0 |- _ =>
      exact (addr_wrap T F fb K io is st oi C P Out H p (mp_ent K t k) ltac:(lia)
               ltac:(pose proof (ent_range K t k (ctx_K T F fb K io is st oi C P Out H) ltac:(lia) ltac:(lia) (or_intror Hn)); lia))
  end.

Lemma sizeof_uchar_Z : sizeof_front_end_type FET_uchar = 1.
Proof. reflexivity. Qed.

(* u8 units: split the context pair into the numeric context and the byte range (the pair itself stays for the conclusion) *)
Ltac ctxu_split :=
  match goal with
  | H : mp_ctxu ?T ?F ?Out ?fb ?K ?io ?is ?st ?oi ?C ?P 0 |- _ =>
      let Hc := fresh "Hcx" in let Hf := fresh "HFx" in pose proof H as (Hc & Hf)
  end.
