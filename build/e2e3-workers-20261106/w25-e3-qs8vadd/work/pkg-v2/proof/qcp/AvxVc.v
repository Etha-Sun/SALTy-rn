(* Tactics and heap lemmas shared by the generated proofs of the verification conditions of the AVX2 unit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export NeonRefl NeonVc NeonEnt CharRange Land7 AvxLists AvxModel AvxKernelDefs AvxStep AvxTailParts ElemBridge AvxBlocks AvxBlocks16.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma ud256 : forall n : string,
  UndefStructPred__m256i (eval_addr_expr (RE_addr_of (LE_var n))) |--
  UIntArray.undef_full &(( &( n ) )->ₛ "s") 8.
Proof. intros n. unfold UndefStructPred__m256i. csimpl. apply derivable1_refl. Qed.

Lemma ud128 : forall n : string,
  UndefStructPred__m128i (eval_addr_expr (RE_addr_of (LE_var n))) |--
  UIntArray.undef_full &(( &( n ) )->ₛ "s") 4.
Proof. intros n. unfold UndefStructPred__m128i. csimpl. apply derivable1_refl. Qed.

Lemma alias_addr : forall (n ty f : string),
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of (LE_var n))) (FET_alias ty)) f)) =
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var n)) f)).
Proof. intros n ty f. csimpl. reflexivity. Qed.

Lemma ud1 : forall p, CharArray.undef_full p 1 |-- p # Char |->_.
Proof.
  intros p. change 1 with (0 + 1).
  rewrite (CharArray.undef_full_unfold p 0 nil) by lia.
  unfold CharArray.undef_seg.
  change (Z.to_nat (0 + 1 - 1)) with O. simpl store_undef_array_rec.
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | apply derivable1_andp_elim2 ] | ].
  rewrite logic_equiv_sepcon_emp. rewrite Z.mul_0_l, Z.add_0_r. apply derivable1_refl.
Qed.

Lemma char1_full : forall p v, p # Char |-> v |-- CharArray.full p 1 (v :: nil).
Proof.
  intros p v. rewrite (CharArray.full_unfold p 1 nil v).
  unfold CharArray.seg. simpl store_array_rec.
  rewrite Z.mul_0_l, Z.add_0_r.
  rewrite <- (logic_equiv_sepcon_emp (p # Char |-> v)) at 1.
  apply derivable1_sepcon_mono; [ apply derivable1_refl | ].
  apply _derivable1_andp_intros; [ apply _derivable1_andp_intros; apply dump_pure; reflexivity | apply derivable1_refl ].
Qed.

Lemma sgn_last8 : forall x, signed_last_nbits x 8 = sgn 8 x.
Proof. intros x. unfold signed_last_nbits, sgn, swrap.
 change (2^8) with 256. change (2^(8-1)) with 128.
 pose proof (Z.div_mod x 256) as D1. pose proof (Z.div_mod (x+128) 256) as D2.
 pose proof (Z.mod_pos_bound x 256) as B1. pose proof (Z.mod_pos_bound (x+128) 256) as B2.
 destruct (Coqlib.zlt (x mod 256) 128); lia.
Qed.

Ltac rexpL R t :=
  lazymatch t with
  | ?a ** ?b => let a' := rexpL R a in let b' := rexpL R b in constr:(a' ** b')
  | UndefStructPred__m256i (eval_addr_expr (RE_addr_of (LE_var ?n))) =>
    let l := constr:(ud256 n) in lazymatch type of l with _ |-- ?b => b end
  | UndefStructPred__m128i (eval_addr_expr (RE_addr_of (LE_var ?n))) =>
    let l := constr:(ud128 n) in lazymatch type of l with _ |-- ?b => b end
  | CharArray.undef_full ?p 1 =>
    lazymatch R with context[CharArray.undef_full p 1] => t | _ => let l := constr:(ud1 p) in lazymatch type of l with _ |-- ?b => b end end
  | UIntArray.full ?p ?n ?l =>
    lazymatch R with context[UIntArray.undef_full p n] => constr:(UIntArray.undef_full p n) | _ => t end
  | ?P (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of (LE_var ?n))) (FET_alias ?ty)) ?f))) =>
    constr:(P (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var n)) f))))
  | ?x => x
  end.

Ltac rleafmono :=
  lazymatch goal with
  | |- (_ ** _) |-- (_ ** _) => apply derivable1_sepcon_mono; [ rleafmono | rleafmono ]
  | |- ?a |-- ?a => apply derivable1_refl
  | |- _ => first [ rewrite alias_addr; apply derivable1_refl | apply ud1 | apply ud256 | apply ud128 | apply UIntArray.full_to_undef_full ]
  end.

Ltac rspatial :=
  lazymatch goal with
  | |- ?L |-- ?R => let L' := rexpL R L in apply (derivable1_trans L L' R); [ rleafmono | rcancel ]
  end.

Lemma mod_add_c : forall k c a, 0 < a -> Z.modulo k a = 0 -> Z.modulo c a = 0 -> Z.modulo (k + c) a = 0.
Proof. intros. rewrite Z.add_mod by lia. rewrite H0, H1. reflexivity. Qed.

Lemma mod_mul_div : forall k a b, 0 < a -> 0 < b -> Z.modulo k (a * b) = 0 -> Z.modulo k b = 0.
Proof. intros. apply Z.mod_divide in H1; [ | lia]. destruct H1 as [z Hz]. subst k. apply Z.mod_divide; [lia|]. exists (z * a). lia. Qed.

Ltac hmods := repeat match goal with H : context[Z.rem ?x ?y] |- _ => rewrite (Z.rem_mod_nonneg x y) in H by lia end.

Ltac rmodz :=
  lazymatch goal with
  | |- Z.modulo (?a + ?b) ?c = 0 => apply mod_add_c; [ lia | rmodz | vm_compute; reflexivity ]
  | |- _ => first [ assumption | (vm_compute; reflexivity) | (apply (mod_mul_div _ 2 _); [ lia | lia | assumption ]) ]
  end.

Lemma sz_char : sizeof(CHAR) = 1.
Proof. reflexivity. Qed.

Ltac rsz_h := repeat match goal with H : context[sizeof(CHAR)] |- _ => rewrite sz_char in H end.

Ltac rmodg := lazymatch goal with |- Z.rem _ _ = 0 => rsz_h; rewrite ?sz_char; hmods; rewrite Z.rem_mod_nonneg by lia; rmodz end.

Ltac rrng pa pb kk A B :=
  prop_apply (char_full_range pa (8 * kk) A); Intros_p HrA;
  prop_apply (char_full_range pb (8 * kk) B); Intros_p HrB.

Ltac apref16 :=
  match goal with H : Zlength _ = 8 * ?KK |- context[sublist ?I (?I + 8) _] =>
    multimatch goal with |- context[sublist ?J (?J + 8) _] =>
      assert_fails (constr_eq I J);
      eapply pref16x with (kk := KK) (i := I) (j := J); [ first [ assumption | (split; assumption) ] .. | lia | lia | lia | lia | reflexivity | assumption ]
    end
  end.
Ltac apref8 :=
  match goal with H : Zlength _ = 8 * ?KK |- context[sublist ?I (?I + 8) _] =>
    eapply pref8x with (kk := KK) (i := I); [ first [ assumption | (split; assumption) ] .. | lia | lia | lia | reflexivity | assumption ]
  end.

Lemma room8 : forall k kk, 0 <= k -> Z.rem k 8 = 0 -> k + 1 <= 8 * kk -> k + 8 <= 8 * kk.
Proof. intros k kk H0 H1 H2. rewrite Z.rem_mod_nonneg in H1 by lia. apply Z.mod_divide in H1; [ | lia ]. destruct H1 as [q Hq]. lia. Qed.

Ltac apref_t lem m :=
  match goal with F : Z.land ?bb m = m, H : Zlength _ = 8 * ?KK |- av_pref _ _ _ _ _ _ _ _ _ _ _ =>
    eapply lem with (kk := KK) (b := bb); [ first [ assumption | (split; assumption) | (split; lia) | lia | reflexivity | (apply room8; [ lia | assumption | lia ]) | (rewrite ?(tv4_t _ _), ?(tv4_f _ _) by lia; reflexivity) ] .. ]
  end.

Ltac apref_last :=
  match goal with H0 : ?r = avx_extract_epi8 _ _, F : Z.land ?bb 1 = 1, HZ : Zlength _ = 8 * ?KK, Hp : av_pref _ _ _ _ _ _ _ _ _ ?kp ?L0
    |- av_pref _ _ _ _ _ _ _ _ _ _ (@app Z ?L0 (@cons Z (signed_last_nbits ?r 8) (@nil Z))) =>
    rewrite H0, sgn_last8;
    eapply pref_last with (kk := KK) (b := bb) (K' := kp); [ first [ assumption | (split; lia) | lia | (apply room8; [ lia | assumption | lia ]) ] .. ]
  end.

Ltac rroom := match goal with H : Z.rem ?k 8 = 0, H0 : 0 <= ?k |- _ =>
  let q := fresh "q" in let Hd := fresh "Hd" in
  rewrite Z.rem_mod_nonneg in H by lia;
  assert (Hd : (8 | k)) by (apply Z.mod_divide; [ lia | exact H ]); destruct Hd as [q Hq]; lia end.

Lemma flag_sz : forall b m, Z.land b (m * sizeof(CHAR)) = Z.land b m.
Proof. intros. rewrite sz_char, Z.mul_1_r. reflexivity. Qed.

Ltac rfhyps := repeat match goal with H : context[Z.land ?b (?m * sizeof(CHAR))] |- _ => rewrite (flag_sz b m) in H end.
Ltac rbatch b bp := try match goal with H : b = bp - ?k |- _ => rewrite <- H in * end.

Ltac rland := rfhyps; match goal with Hb : ?b = ?bp - ?k |- _ => rbatch b bp;
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & LC4 & LC5 & LC6 & F4 & F2 & F1);
  destruct F4 as [F4|F4]; destruct F2 as [F2|F2]; destruct F1 as [F1|F1]; lia end.

Ltac rpure :=
  lazymatch goal with
  | |- av_pref _ _ _ _ _ _ _ _ _ _ _ => first [ assumption | solve [ rsz_h; apref16 ] | solve [ rsz_h; apref8 ] | solve [ unfold av_pref; reflexivity ]
      | solve [ apref_t pref4 constr:(4%Z) ] | solve [ apref_t pref2 constr:(2%Z) ] | solve [ apref_last ] ]
  | |- Z.rem _ _ = 0 => first [ assumption | solve [ rmodg ] ]
  | |- _ => first [ assumption | solve [ vc_arith ] | solve [ rroom ] | solve [ rland ]
      | solve [ unfold signed_last_nbits; vm_compute; first [ (intro; discriminate) | reflexivity ] ] ]
  end.

Ltac rundef1 :=
  lazymatch goal with
  | |- ?L |-- ?R =>
    match L with context[CharArray.undef_full ?p1 ?n1] =>
    match R with context[CharArray.undef_full ?p2 ?n2] =>
      (first [ constr_eq p1 p2 | replace p1 with p2 by (rsz_h; rewrite ?sz_char; lia) ]);
      (first [ constr_eq n1 n2 | replace n1 with n2 by (rsz_h; rewrite ?sz_char; first [ lia | (match goal with Hb : ?b = ?bp - ?k |- _ => rewrite <- Hb; lia end) ]) ])
    end end
  end.

Ltac runf := cbv [av_out8 avx_block8 avx_out8 avx_vacc8 av_params p_bias p_am p_bm p_shift p_ozp p_omin p_omax].
Ltac rsp p := first [ rspatial | ( runf; rspatial ) | ( rundef1; rchain0 p; first [ rcancel | rspatial ] )
  | ( rchain0 p; first [ rcancel | rspatial ] )
  | ( match goal with |- context[CharArray.undef_full ?p0 ?n0] =>
        first [ constr_eq n0 1 | replace n0 with 1 by (rewrite ?sz_char; lia) ] end; rspatial ) ].

Ltac rempc := repeat first [ rewrite logic_equiv_sepcon_emp | ( rewrite (logic_equiv_sepcon_comm emp _); rewrite logic_equiv_sepcon_emp ) ].

Ltac rchar1 o := match goal with |- context[o # Char |-> ?v] => sep_apply (char1_full o v) end.

Ltac rz00 := repeat (match goal with |- context[CharArray.undef_full ?p 0] =>
  rewrite (CharArray.undef_full_empty p) end); rempc.

Ltac rz0 :=repeat (match goal with |- context[CharArray.undef_full ?p (?b - ?c)] =>
  replace (b - c) with 0 by (rewrite ?sz_char; lia);
  rewrite (CharArray.undef_full_empty p) end); rempc.

Ltac rpeel :=
  lazymatch goal with
  | |- _ |-- “ _ ” => apply dump_pure; rpure
  | |- _ |-- (fun _ => _) => apply dump_pure; rpure
  | |- _ |-- _ && _ => apply _derivable1_andp_intros; [ rpeel | rpeel ]
  | |- _ => rsp ident:(output_pre)
  end.

Ltac rvc := first [ intros; rpeel | ( left; intros; rpeel ) | ( right; intros; rpeel ) ].

Ltac rwit2 L k := eapply (derivable1s_exp_r _ _ L); cbv beta; eapply (derivable1s_exp_r _ _ k); cbv beta.
Ltac rdisj t := first [ t | (apply orp_l; rdisj t) | (apply orp_r; rdisj t) ].

Ltac rcase7 := match goal with H : 0 < ?b, H2 : ?b < 8 * sizeof(CHAR) |- _ =>
  rewrite sz_char in H2;
  assert (b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) as Hc by lia;
  destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]] end.

Ltac rcontra := exfalso; rewrite ?sz_char in *;
  first
  [ match goal with Hb : ?b = ?c, H1 : Z.land ?b ?m = ?x, H2 : Z.land ?b ?m = ?y |- _ =>
      rewrite Hb in H1, H2; vm_compute in H1, H2; congruence end
  | match goal with Hb : ?b = ?c, H1 : Z.land ?b ?m = ?x, H2 : Z.land ?b ?m <> ?y |- _ =>
      rewrite Hb in H1, H2; vm_compute in H1, H2; congruence end ].

Lemma full_nil_eq : forall p, CharArray.full p 0 (@nil Z) --||-- emp.
Proof.
  intros p. rewrite CharArray.full_empty. split;
  [ apply derivable1_andp_elim2 | apply _derivable1_andp_intros; [ apply dump_pure; reflexivity | apply derivable1_refl ] ].
Qed.


Lemma tail1_sz : forall b, 1 <= b <= 7 -> Z.land b (1 * sizeof(CHAR)) <> 0 -> b - Z.land b 6 = 1 /\ Z.land b 1 = 1.
Proof.
  intros b H1 H2. rewrite sz_char in H2.
  assert (b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; subst; first [ (split; reflexivity) | (vm_compute in H2; congruence) ].
Qed.


Ltac rfl b bp :=
  rfhyps; rbatch b bp;
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & LC4 & LC5 & LC6 & F4 & F2 & F1);
  destruct F4 as [F4|F4]; try (exfalso; lia);
  destruct F2 as [F2|F2]; try (exfalso; lia);
  destruct F1 as [F1|F1]; try (exfalso; lia);
  rewrite ?LC3 in *; rewrite ?F4, ?F2, ?F1 in *.

Ltac rtv := repeat (match goal with
  | |- context[av_tv4 ?V ?b] => first [ rewrite (tv4_t V b) by lia | rewrite (tv4_f V b) by lia ]
  | |- context[av_tv ?V ?b] => first [ rewrite (tv_t V b) by lia | rewrite (tv_f V b) by lia ] end).

Ltac body7 b bp ia ib kk A B :=
  rfl b bp; rrng ia ib kk A B;
  first [
    (match goal with H : av_pref _ _ _ _ _ _ _ _ _ ?k ?L |- context[CharArray.full ?o 4 ?X] => rwit2 (@app Z L X) k end)
  | (match goal with H : av_pref _ _ _ _ _ _ _ _ _ ?k ?L |- context[CharArray.full ?o 2 ?X] => rwit2 (@app Z L X) k end)
  | (match goal with H : av_pref _ _ _ _ _ _ _ _ _ ?k ?L |- _ => rwit2 L k; rewrite ?Z.add_0_r, ?Z.sub_0_r end) ];
  rtv; rz0; rpeel.

Ltac body8 b bp ia ib kk A B :=
  rfl b bp; rrng ia ib kk A B;
  first [
    ( match goal with
      | H : av_pref _ _ _ _ _ _ _ _ _ _ ?L, H2 : b = bp - ?k |- context[CharArray.full ?o 2 ?X] =>
          rwit2 (@app Z L X) k
      end; rewrite ?Z.add_assoc )
  | ( match goal with
      | H : av_pref _ _ _ _ _ _ _ _ _ _ ?L, H2 : b = bp - ?k |- _ =>
          rwit2 L k
      end; rewrite ?Z.add_assoc, ?Z.add_0_r, ?Z.sub_0_r in * ) ];
  rtv; rz0; rpeel.

Ltac body11a b bp ia ib kk A B L2 k2 :=
  rrng ia ib kk A B; rbatch b bp;
  match goal with |- context[CharArray.full ?o 8 ?X] => rwit2 (@app Z L2 X) (k2 + 8) end;
  rtv; rpeel.

Ltac body11b b bp ia ib kk A B o L2 k2 rv :=
  rrng ia ib kk A B;
  rwit2 (@app Z L2 (@cons Z (signed_last_nbits rv 8) (@nil Z))) (k2 + Z.land b 6 + 1);
  rfl b bp; rchar1 o; rtv; rz00; rpeel.

Ltac body11c b bp ia ib kk A B L2 k2 :=
  rrng ia ib kk A B;
  rwit2 L2 (k2 + Z.land b 6);
  rfl b bp; rtv; rz0; rpeel.

