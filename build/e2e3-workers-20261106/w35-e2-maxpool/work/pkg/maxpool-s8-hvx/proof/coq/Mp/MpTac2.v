(* Tactics for the manual VCs: unpack mp_ctx, pointer/array shape steps. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpPtr MpTac.
Local Open Scope Z_scope.
Local Open Scope sac.

(* facts from the context predicate: table geometry (Hct) and output geometry (Hcf) *)
Ltac ctx_pose :=
  match goal with
  | H : mp_ctx ?T ?F ?Out ?fb ?K ?io ?is ?st ?oi ?C ?P 0 |- _ =>
      pose proof (ctx_table T F fb K io is st oi C P Out H) as Hct;
      pose proof (ctx_facts T F fb K io is st oi C P Out H) as Hcf;
      destruct Hct as (Hct1 & Hct2 & Hct3 & Hct4);
      destruct Hcf as (Hcf1 & Hcf2 & Hcf3 & Hcf4)
  end.

(* the sizeof(PTR) of the goals is the library's ptr_size_Z *)
Lemma sizeof_ptr_Z : sizeof_front_end_type FET_ptr = ptr_size_Z.
Proof. reflexivity. Qed.

(* the context ghost g of a later-pass VC: the variable bounded by mp_nx in the hypotheses *)
Ltac ghost_of :=
  match goal with
  | H : ?gg < mp_nx _ |- _ => constr:(gg)
  | H : ?gg <= mp_nx _ |- _ => constr:(gg)
  end.
