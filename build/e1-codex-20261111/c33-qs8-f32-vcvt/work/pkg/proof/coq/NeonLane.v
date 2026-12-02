From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition cvt_neon_int (x zp : Z) : Z :=
  s16 (w16 (s16 (w16 (-zp)) + s8 (w8 x))).
Definition cvt_neon_lane (swap : bool) (x zp : Z) (sc : fp32) : Z :=
  let v := nl_scvtf (w32 (cvt_neon_int x zp)) in
  if swap then nl_fmul (bits32 sc) v else nl_fmul v (bits32 sc).
Definition cvt_neon_rel (n : Z) (X : list Z) (zp : Z) (sc : fp32) (Y : list fp32) : Prop :=
  Zlength Y = n /\ forall j, 0 <= j < n ->
    exists swap, Znth j Y (of32 0) = of32 (cvt_neon_lane swap (Znth j X 0) zp sc).
Lemma cvt_neon_rel_nil : forall X zp sc, cvt_neon_rel 0 X zp sc [].
Proof. intros; split; [reflexivity|]; intros; lia. Qed.
Print Assumptions cvt_neon_rel_nil.
