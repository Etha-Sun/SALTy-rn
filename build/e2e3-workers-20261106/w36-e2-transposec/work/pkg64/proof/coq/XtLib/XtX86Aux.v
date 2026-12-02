(* Arithmetic helpers of the x16 SSE2 unit: column groups of the padded input window, bounds of xt_min rows. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86.
Local Open Scope Z_scope.

(* the last column group still lies inside the padded window of 16-byte row loads *)
Lemma xt_last16_grp : forall g bw, 0 <= g -> 8 * g < bw -> 16 * (g + 1) <= xt_last16 2 bw.
Proof.
  intros g bw H0 H1. unfold xt_last16.
  pose proof (Z.div_mod (2 * bw + 15) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (2 * bw + 15) 16 ltac:(lia)).
  assert (g + 1 <= (2 * bw + 15) / 16).
  { apply Z.div_le_lower_bound; lia. }
  nia.
Qed.

Lemma xt_min_bounds : forall a b, 0 <= a -> 0 <= b -> 0 <= xt_min a b /\ xt_min a b <= a /\ xt_min a b <= b.
Proof. intros a b Ha Hb. unfold xt_min. destruct (b <? a) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.

Lemma xt_min_id2 : forall a b, b <= a -> xt_min a b = b.
Proof. intros. unfold xt_min. destruct (b <? a) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia]. Qed.
Lemma xt_min_id : forall a b, a <= b -> xt_min a b = a.
Proof. intros. unfold xt_min. destruct (b <? a) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity]. Qed.

Lemma xt_rem8_step : forall a, 0 <= a -> Z.rem a 8 = 0 -> Z.rem (a + 8) 8 = 0.
Proof.
  intros a Ha H. rewrite Z.rem_mod_nonneg in * by lia.
  replace (a + 8) with (a + 1 * 8) by lia. rewrite Z.mod_add by lia. exact H.
Qed.

(* unsigned_last_nbits in hypotheses: collapse nested wraps, then drop the wrap where the argument is in range *)
From XtLib Require Import XtRvvUl XtRvvAuto2.
From SimpleC.SL Require Export Mem SeparationLogic.
Ltac vc_ulin0 := repeat (rewrite xt_ul_addul in * || rewrite xt_ul_add1 in * || rewrite xt_ul_add2 in * || rewrite xt_ul_add3 in * || rewrite xt_ul_ul in *).
Ltac vc_ulin := vc_ulin0.
Ltac vc_ulinA := try (repeat rewrite <- Z.add_assoc in *); vc_ulin0.
Ltac vc_ulsm :=
  repeat match goal with
  | H : context [unsigned_last_nbits ?e 64] |- _ => rewrite (xt_ul_small e ltac:(split; lia)) in H
  | |- context [unsigned_last_nbits ?e 64] => rewrite (xt_ul_small e ltac:(split; lia))
  end.

(* fact sets for the nonlinear products; BH, BW, IS are read off the input window UCharArray.full _ (xt_nin_rows BH IS (xt_last16 2 BW)) _,
   the group g and the row counter b off the heap term xt_part .. (8 * g) (BH - b) *)
From XtLib Require Import XtRvvStride.
Require Import Logic.LogicGenerator.demo932.Interface.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac fx_l8 k :=
  match goal with |- context [UCharArray.full _ (xt_nin_rows ?BH ?IS (xt_last16 2 ?BW)) _] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (8 * ?G) (BH - ?b)] =>
    pose proof (xt_last16_ge 2 BW ltac:(lia) ltac:(lia));
    pose proof (xt_last16_grp G BW ltac:(lia) ltac:(lia));
    pose proof (xt_mono_mul (BH - b + k) (BH - 1) IS ltac:(lia) ltac:(lia));
    pose proof (Z.mul_nonneg_nonneg (BH - b + k) IS ltac:(lia) ltac:(lia))
  end end.
Ltac fx_t r :=
  match goal with |- context [UCharArray.full _ (xt_nin_rows ?BH ?IS (xt_last16 2 ?BW)) _] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (8 * ?G) (BH - ?b)] =>
    pose proof (xt_last16_ge 2 BW ltac:(lia) ltac:(lia));
    pose proof (xt_last16_grp G BW ltac:(lia) ltac:(lia));
    pose proof (xt_min_bounds r (b - 1) ltac:(lia) ltac:(lia));
    pose proof (xt_mono_mul (BH - b + xt_min r (b - 1)) (BH - 1) IS ltac:(lia) ltac:(lia));
    pose proof (Z.mul_nonneg_nonneg (BH - b + xt_min r (b - 1)) IS ltac:(lia) ltac:(lia));
    pose proof (Z.mul_nonneg_nonneg (xt_min r (b - 1)) IS ltac:(lia) ltac:(lia))
  end end.

(* witnesses of the existentials of the register cuts: read the contents of the register cells off the left-hand side *)
Require Import Coq.Strings.String.
Local Open Scope sac.
Local Open Scope string_scope.
Ltac exw v := match goal with |- context [UIntArray.full ?p 4 ?T] => let q := constr:(&( &( v ) ->ₛ "s")) in constr_eq p q; Exists T end.
Ltac exg := match goal with |- context [xt_part _ _ _ _ _ _ _ _ (8 * ?G) _] => Exists G end.
Ltac exregs :=
  exw "v1_7"; exw "v1_6"; exw "v1_5"; exw "v1_4"; exw "v1_3"; exw "v1_2"; exw "v1_1"; exw "v1_0";
  exw "v2_7"; exw "v2_6"; exw "v2_5"; exw "v2_4"; exw "v2_3"; exw "v2_2"; exw "v2_1"; exw "v2_0";
  exw "v3_7"; exw "v3_6"; exw "v3_5"; exw "v3_4"; exw "v3_3"; exw "v3_2"; exw "v3_1"; exw "v3_0";
  exw "v0_7"; exw "v0_6"; exw "v0_5"; exw "v0_4"; exw "v0_3"; exw "v0_2"; exw "v0_1"; exw "v0_0"; exg.

(* closers of the register cuts *)
From XtLib Require Import XtRvvAuto3 XtX86Chain XtX86Chain2 XtX86Col4 XtX86Net XtX86Col XtX86Col2 XtX86Col3 XtX86Col5 XtMemE.
From X86Lib Require Import X86Lib.
From CommonLib Require Import CommonLib.
Lemma Zlength_xt_s4 : forall R, Zlength (xt_s4 R) = 4.
Proof. intros. unfold xt_s4. apply Zlength_le_bytes_u. lia. Qed.
Lemma Zlength_xt_s2 : forall R, Zlength (xt_s2 R) = 2.
Proof. intros. unfold xt_s2. apply Zlength_le_bytes_u. lia. Qed.
Ltac zl_data := first [ rewrite Zlength_x86_store_bytes_u by lia | rewrite Zlength_xt_s4 | rewrite Zlength_xt_s2 | rewrite Zlength_le_bytes_u by lia ].
(* wraps around subtraction, and the non-negativity of the geometry products *)
Lemma xt_ul_subl : forall a b, unsigned_last_nbits (unsigned_last_nbits a 64 - b) 64 = unsigned_last_nbits (a - b) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Zminus_mod_idemp_l. reflexivity. Qed.
Lemma xt_ul_subr : forall a b, unsigned_last_nbits (a - unsigned_last_nbits b 64) 64 = unsigned_last_nbits (a - b) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Zminus_mod_idemp_r. reflexivity. Qed.
Ltac vc_ulsub := repeat (rewrite xt_ul_subl in * || rewrite xt_ul_subr in *).
Ltac cl_nf :=
  try (match goal with H : context [xt_nout 2 ?BW ?BH ?OS] |- _ =>
         pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia)) end);
  try (match goal with H : context [xt_nin_rows ?BH ?IS _] |- _ =>
         pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)) end).
Ltac cl_nf2 := try (match goal with H : context [xt_last16 2 ?BW] |- _ => pose proof (xt_last16_ge 2 BW ltac:(lia) ltac:(lia)) end).
Ltac cl_pre := cl_nf; cl_nf2; unfold xt_nout, xt_nin_rows in *; vc_ulsub; vc_ulin; vc_ulsm.

Ltac zl_chain := repeat (rewrite Zlength_xt_put || rewrite Zlength_xt_part); lia.

Ltac bdfacts :=
  match goal with |- context [xt_nout 2 ?BW ?BH ?OS] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (8 * ?G) _] =>
  match goal with H : ?w = BW - 8 * G |- _ =>
    pose proof (xt_al_bound G w 0 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 1 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 2 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 3 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 4 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 5 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 6 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound G w 7 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
  end end end.

Ltac cl_carve :=
  cl_pre;
  match goal with |- UCharArray.full ?p ?n ?S |-- UCharArray.full _ ?a _ ** (UCharArray.undef_full ?o ?m ** _) =>
    let Ho := fresh "Ho" in assert (Ho : o = p + a) by lia; rewrite Ho;
    apply (xt_split3r p n S a m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(zl_chain))
  end.
Ltac cl_join :=
  match goal with |- UCharArray.full ?o ?m ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) =>
    apply (xt_join3b p n S a m V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(zl_chain) ltac:(zl_data; lia))
  end.

Ltac vc_minid := repeat match goal with
  | H : context [xt_min ?a ?b] |- _ => first [ rewrite (xt_min_id a b ltac:(lia)) in H | rewrite (xt_min_id2 a b ltac:(lia)) in H ]
  | |- context [xt_min ?a ?b] => first [ rewrite (xt_min_id a b ltac:(lia)) | rewrite (xt_min_id2 a b ltac:(lia)) ]
  end.



Ltac cl_rows :=
  intros ?r ?Hr ?k ?Hk;
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) as Hrr by lia;
  destruct Hrr as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
  first [ (exfalso; lia) | (cbv [xt_Tsel]; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite loadb_xb by assumption; f_equal; try vc_minid; vc_ulin; vc_ulsm; lia) ].
Ltac cl_colok :=
  cl_pre;
  match goal with |- xt_colok ?IN ?IS (8 * ?G + ?C) ?IR ?N (?f1 (?f2 (?f3 ?T0 ?T1) (?f4 ?T2 ?T3)) (?f5 (?f6 ?T4 ?T5) (?f7 ?T6 ?T7))) = 1 =>
    apply (xt_colok_L IN IS G IR N C T0 T1 T2 T3 T4 T5 T6 T7); [ assumption | lia | lia | cl_rows ]
  end.



Ltac cl_sub := repeat (match goal with H : ?x = x86_mm_cvtsi128_si32 _ |- _ => is_var x; subst x end); try unfold xt_s4, xt_s2.
Ltac cl_join2 :=
  cl_sub;
  match goal with |- UCharArray.full ?o ?m ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) =>
    eapply derivable1_trans; [ | apply (xt_join3b p n S a m V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(zl_chain) ltac:(zl_data; lia)) ];
    try (match goal with |- context [UCharArray.undef_full ?x (?k - ?k)] => replace (k - k) with 0 by lia; rewrite (UCharArray.undef_full_empty x) end);
    entailer_with ltac:(lia)
  end.

(* the alias selects: decide the conditions of xt_al *)
Ltac alx :=
  unfold xt_al in *;
  repeat match goal with
  | |- context [Z.ltb ?c ?w] => first [ rewrite (proj2 (Z.ltb_lt c w) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge c w) ltac:(lia)) ]
  | H : context [Z.ltb ?c ?w] |- _ => first [ rewrite (proj2 (Z.ltb_lt c w) ltac:(lia)) in H | rewrite (proj2 (Z.ltb_ge c w) ltac:(lia)) in H ]
  end;
  cbv iota.

(* the stored bytes of a register are the column data (needs the colok fact of the register in the context) *)
Ltac rw_stores :=
  repeat first
   [ (match goal with |- context [x86_store_bytes_u ?R 16] => match goal with H : xt_colok ?IN ?IS ?jc ?ir 8 R = 1 |- _ => rewrite (xt_store16 IN IS jc ir R H) end end)
   | (match goal with |- context [x86_store_bytes_u ?R 8] => match goal with H : xt_colok ?IN ?IS ?jc ?ir ?n R = 1 |- _ => rewrite (xt_store8 IN IS jc ir n R ltac:(lia) H) end end)
   | (match goal with |- context [xt_s4 ?R] => match goal with H : xt_colok ?IN ?IS ?jc ?ir ?n R = 1 |- _ => rewrite (xt_store4 IN IS jc ir n R ltac:(lia) H) end end)
   | (match goal with |- context [xt_s2 ?R] => match goal with H : xt_colok ?IN ?IS ?jc ?ir ?n R = 1 |- _ => rewrite (xt_store2 IN IS jc ir n R ltac:(lia) H) end end) ].

(* collapse the chain of the eight stores of a strip of n rows *)
Ltac cl_chain8 n :=
  rw_stores;
  match goal with |- UCharArray.full ?p ?nn (xt_put _ _ _) |-- UCharArray.full ?p ?nn (xt_part 2 8 ?IN ?OLD ?BW ?BH ?IS ?OS (8 * ?g) ?IR2) =>
  match goal with |- context [xt_put _ (_ + xt_al 7 ?w OS + 2 * ?irow) _] =>
    erewrite (xt_chain8 IN OLD BW BH IS OS g w irow n _ _ _ _ _ _ _ _);
    [ (let Hir := fresh "Hir" in assert (Hir : irow + n = IR2) by lia; rewrite Hir; apply derivable1_refl) | .. ]
  end end;
  try first [ reflexivity | assumption | lia ].

(* loop-back into a loop invariant: the right-hand side also asks for the variables of the previous state; they are provided by explicit values *)
Ltac exold :=
  match goal with |- context [UCharArray.full ?PI (xt_nin_rows ?BH ?IS (xt_last16 2 ?BW)) _] =>
  match goal with |- context [UCharArray.full ?PO (xt_nout 2 BW BH ?OS) _] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (8 * ?G) _] =>
  match goal with Hw : ?w = BW - 8 * G |- _ =>
  match goal with Hor : ?orst = unsigned_last_nbits (8 * OS - xt_rd BH 2 * 2) 64 |- _ =>
  match goal with Hir : ?irst = unsigned_last_nbits (16 - xt_rd BH 8 * IS) 64 |- _ =>
  match goal with H16 : ?t16 = 16 |- _ =>
  match goal with H8 : ?t8 = 8 |- _ =>
    Exists G;
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 7 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 6 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 5 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 4 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 3 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 2 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 1 w OS + 0) 64);
    Exists (unsigned_last_nbits (PO + 8 * G * OS + xt_al 0 w OS + 0) 64);
    Exists (unsigned_last_nbits (PI + 16 * G) 64);
    Exists w; Exists G; Exists orst; Exists irst; Exists t16; Exists t16; Exists t8; Exists t8
  end end end end end end end end.

Ltac cl_ptr :=
  match goal with H : ?o = unsigned_last_nbits _ 64 |- ?o = unsigned_last_nbits _ 64 => rewrite H; f_equal; lia end.
Ltac cl_mod8 :=
  match goal with |- Z.rem (?BH - (?bh - 8)) 8 = 0 =>
    replace (BH - (bh - 8)) with ((BH - bh) + 8) by lia; apply xt_rem8_step; [ lia | assumption ]
  end.

Ltac sbst := repeat match goal with H : ?x = ?e |- _ => is_var x; subst x end.
