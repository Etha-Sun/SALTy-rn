(* Tactics and lemmas for the x86 wrapper VCs (loads, stores, tails) of the maxpool units. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
Import Snaive_C_Rules64.
From Mp Require Import MpModel MpModel2 MpX86 MpX86Rel MpX86Cell MpX86St MpX86StU MpX86Byte.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac x86_sz := try (rewrite x86_sz_char in *); try (rewrite x86_sz_uchar in *).

Ltac x86_bits :=
  match goal with H : 0 < ?c, H2 : ?c < 16 |- _ =>
    pose proof (bits_cases c ltac:(lia)) as (B8 & B4 & B2 & B1 & Bs & B8' & B4' & B2' & B1');
    destruct B8; destruct B4; destruct B2; destruct B1
  end.

Ltac x86_loop := repeat first
  [ solve [ lia ] | solve [ x86_bits; lia ] | solve [ cancel ]
  | solve [ apply UIntArray.full_to_undef_full ]
  | solve [ unfold some_all; apply CharArray.full_to_mixed_full ]
  | solve [ unfold some_all; apply UCharArray.full_to_mixed_full ]
  | solve [ x86_sz; lia ]
  | solve [ subst; rewrite ?Z.mul_1_r; cancel ]
  | solve [ rewrite ?Z.mul_0_l, ?Z.mul_1_r, ?Z.add_0_r in *; assumption ] ].

Ltac x86_k :=
  first
  [ solve [ apply ch_load_ret; [ assumption | lia | lia ] ]
  | solve [ apply uc_load_ret; [ assumption | lia | lia ] ]
  | solve [ apply ch_pad_start ] | solve [ apply uc_pad_start ]
  | solve [ apply ch_pad_mixed; lia ] | solve [ apply uc_pad_mixed; lia ]
  | solve [ apply ch_step_expose; lia ] | solve [ apply uc_step_expose; lia ]
  | solve [ apply ch_step_merge; lia ] | solve [ apply uc_step_merge; lia ] ].

Ltac x86_fin :=
  match goal with
  | |- CharArray.mixed_full _ _ _ ** _ |-- EX R : list Z, _ =>
      match goal with H : x86_mm_loadu_si128_mix_rel 0 _ ?R2 |- _ => Exists R2 end;
      sep_apply (CharArray.mixed_full_to_undef_full _ _ _);
      entailer!;
      match goal with H : x86_mm_loadu_si128_mix_rel 0 ?S ?R |- mp_tail_rel ?T ?i ?c ?R2 =>
        apply (rel_to_tail_rel T i c R2); [ lia | lia | lia | lia | exact H ] end
  | |- UCharArray.mixed_full _ _ _ ** _ |-- EX R : list Z, _ =>
      match goal with H : x86_mm_loadu_si128_mix_rel 0 _ ?R2 |- _ => Exists R2 end;
      sep_apply (UCharArray.mixed_full_to_undef_full _ _ _);
      entailer!;
      match goal with H : x86_mm_loadu_si128_mix_rel 0 ?S ?R |- mp_tail_rel ?T ?i ?c ?R2 =>
        apply (rel_to_tail_rel T i c R2); [ lia | lia | lia | lia | exact H ] end
  end.

Ltac x86_gen0 :=
  try (match goal with H : mp_tail_rel _ _ _ ?R |- _ => Exists R end);
  try (entailer!);
  try (unfold UndefStructPred__m128i; csimpl);
  x86_loop.

Ltac x86_len :=
  try (match goal with
       | |- ?L |-- _ =>
         match L with
         | context [CharArray.full ?b ?n ?T] => is_var T; prop_apply (CharArray.full_Zlength b n T); Intros
         | context [UCharArray.full ?b ?n ?T] => is_var T; prop_apply (UCharArray.full_Zlength b n T); Intros
         end
       end).

Ltac x86_lit :=
  try (match goal with H : ?k = ?c |- _ => is_var c; match k with Zpos _ => subst c | Z0 => subst c | Zneg _ => subst c end end).

Lemma sub16_one : forall x : Z, 16 - x - 1 = 15 - x. Proof. intros. lia. Qed.

Ltac x86_norm :=
  match goal with H : 0 < ?c, H2 : ?c < 16 |- _ =>
    try (replace (c - 1 + 1) with c in * by lia);
    try (replace (c - 2 + 1) with (c - 1) in * by lia);
    try (replace (c - 3 + 1) with (c - 2) in * by lia);
    try (replace (c - 4 + 1) with (c - 3) in * by lia);
    try (replace (c - 5 + 1) with (c - 4) in * by lia);
    try (replace (c - 6 + 1) with (c - 5) in * by lia);
    try (replace (c - 7 + 1) with (c - 6) in * by lia);
    try (replace (c - 8 + 1) with (c - 7) in * by lia);
    try (replace (c - 9 + 1) with (c - 8) in * by lia);
    try (replace (c - 10 + 1) with (c - 9) in * by lia);
    try (replace (c - 11 + 1) with (c - 10) in * by lia);
    try (replace (c - 12 + 1) with (c - 11) in * by lia);
    try (replace (c - 13 + 1) with (c - 12) in * by lia);
    try (replace (c - 14 + 1) with (c - 13) in * by lia);
    try (replace (c - 15 + 1) with (c - 14) in * by lia);
    try (rewrite !sub16_one in *)
  end.

Ltac x86_pure :=
  repeat first
  [ solve [ lia ] | solve [ apply sublist_empty_t; lia ]
  | solve [ rewrite ?Z.add_0_r, ?Z.sub_0_r; cancel ]
  | solve [ rewrite ?Z.mul_0_l, ?Z.add_0_r in *; assumption ]
  | solve [ match goal with H : x86_mm_loadu_si128_mix_rel 0 _ ?R |- mp_tail_rel ?T ?i ?c ?R =>
         apply (rel_to_tail_rel T i c R); [ lia | lia | lia | lia | exact H ] end ] ].

Ltac x86_merge :=
  eapply derivable1_trans;
  [ first [ solve [ apply ch_step_merge1; lia ] | solve [ apply uc_step_merge1; lia ] ]
  | entailer!; x86_pure ].

Ltac x86_exp :=
  match goal with
  | |- _ |-- ?R =>
    match R with
    | context [CharArray.full ?b ?k (sublist 0 ?k ?T)] =>
      match R with
      | context [?x # Char |-> Znth ?k T 0] =>
        match goal with H : Zlength T = ?n |- _ => sep_apply (ch_expose b n T k x ltac:(lia) ltac:(lia)) end
      end
    | context [UCharArray.full ?b ?k (sublist 0 ?k ?T)] =>
      match R with
      | context [?x # UChar |-> Znth ?k T 0] =>
        match goal with H : Zlength T = ?n |- _ => sep_apply (uc_expose b n T k x ltac:(lia) ltac:(lia)) end
      end
    end
  end;
  x86_norm;
  repeat (match goal with H : ?v = _ + _ |- _ => is_var v; subst v end);
  repeat match goal with |- context [Zpos ?a - Zpos ?b] =>
    let v := eval compute in (Zpos a - Zpos b) in replace (Zpos a - Zpos b) with v by reflexivity end;
  try (sep_apply ch_full0); try (sep_apply uc_full0);
  entailer!; x86_pure.

Ltac x86_land := repeat (match goal with H : Z.land ?c ?k = ?v |- _ => progress rewrite H in |- * end).

Ltac x86_st1 :=
  x86_bits; x86_land;
  try (rewrite tail_bytes_s in *); try (rewrite tail_bytes_zero_s in *); try (rewrite tail_bytes_u in *); try (rewrite tail_bytes_zero_u in *);
  entailer!;
  first [ solve [ exfalso; lia ] | solve [ rewrite tail_bytes_zero_s; reflexivity ] | solve [ rewrite tail_bytes_zero_u; reflexivity ] | solve [ rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r; cancel ] | solve [ rewrite ?uc_full0_iff, ?ch_full0_iff, ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r; cancel ] | solve [ rewrite ?uc_full0_iff, ?ch_full0_iff, ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r; entailer! ] | solve [ apply tinv_unpackhi; [ assumption | lia ] ] | solve [ apply tinv_id; assumption ] | solve [ lia ] | solve [ reflexivity ] | cancel ].

Ltac x86_sub := repeat (match goal with H : ?v = _ |- _ => is_var v; subst v end).

Ltac x86_stclose :=
  repeat first
  [ solve [ lia ] | solve [ x86_bits; lia ]
  | solve [ apply ch_undef_conv; x86_bits; lia ]
  | solve [ apply uc_undef_conv; x86_bits; lia ]
  | solve [ apply uc_full_conv; [ x86_bits; lia | x86_bits; lia | f_equal; x86_bits; lia ] ]
  | solve [ apply ch_full_conv; [ x86_bits; lia | x86_bits; lia | f_equal; x86_bits; lia ] ]
  | solve [ eapply tinv_srli64'; [ eassumption | x86_bits; lia | x86_bits; lia ] ]
  | solve [ eapply tinv_srli32'; [ eassumption | x86_bits; lia | x86_bits; lia ] ]
  | solve [ match goal with Htin2 : mp_tinv ?W ?V ?c ?S |- mp_tinv ?W ?V ?c ?S2 => first [ apply (tinv_keep W V c S S2 Htin2); first [ lia | x86_bits; lia ] | apply (tinv_ge W V c S S2 Htin2); first [ lia | x86_bits; lia ] ] end ]
  | solve [ cancel ] ].

(* a taken store of k = 4 or 2 bytes: rewrite the right-hand tail array and the stored bytes, then close *)
Ltac x86_stk k :=
  first [ ( 
  x86_sub;
  match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
    match goal with |- _ |-- ?R => match R with context [CharArray.full ?op ?S2 (mp_tail_bytes 1 ?V ?S2)] =>
      rewrite (tail_split_iff_s op V S k S2 ltac:(x86_bits; lia) ltac:(lia) ltac:(x86_bits; lia));
      first [ rewrite (store4_s W V c S Htin ltac:(x86_bits; lia)) | rewrite (store2_s W V c S Htin ltac:(x86_bits; lia)) ]
    end end
  end;
  entailer!; x86_stclose )
        | ( 
  x86_sub;
  match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
    match goal with |- _ |-- ?R => match R with context [UCharArray.full ?op ?S2 (mp_tail_bytes 0 ?V ?S2)] =>
      rewrite (tail_split_iff_u op V S k S2 ltac:(x86_bits; lia) ltac:(lia) ltac:(x86_bits; lia));
      first [ rewrite (store4_u W V c S Htin ltac:(x86_bits; lia)) | rewrite (store2_u W V c S Htin ltac:(x86_bits; lia)) | rewrite (store2_u' W V c S Htin ltac:(x86_bits; lia)) ]
    end end
  end;
  entailer!; x86_stclose ) ].

Ltac x86_exW := try (match goal with H : mp_tinv ?W _ _ _ |- context [EX W0 : list Z, _] => Exists W end).

Ltac x86_skeep :=
  x86_exW; x86_land; rewrite ?Z.add_0_r in |- *; entailer!; x86_stclose.

Ltac x86_s1 :=
  first [ ( 
  x86_sub; x86_bits;
  first [ solve [ exfalso; lia ]
        | ( match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
              replace (signed_last_nbits (x86_mm_cvtsi128_si32 W) 8) with (s8 (bsel V S)) by (symmetry; apply (store1_s' W V c S Htin ltac:(lia)));
              first [ match goal with |- (CharArray.full ?op _ _ ** _) ** CharArray.undef_full _ (?m - _ - 1) |-- _ =>
                sep_apply (st_last_s op V S c m ltac:(lia) ltac:(lia)) end
                    | match goal with |- CharArray.full ?op _ _ ** (_ ** CharArray.undef_full _ (?m - _ - 1)) |-- _ =>
                sep_apply (st_last_s' op V S c m ltac:(lia) ltac:(lia)) end ]
            end;
            entailer!; x86_stclose ) ] )
        | ( 
  x86_sub; x86_bits;
  first [ solve [ exfalso; lia ]
        | ( match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
              replace (unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 8) with (bsel V S) by (symmetry; apply (store1_u W V c S Htin ltac:(lia)));
              first [ match goal with |- (UCharArray.full ?op _ _ ** _) ** UCharArray.undef_full _ (?m - _ - 1) |-- _ =>
                sep_apply (st_last_u op V S c m ltac:(lia) ltac:(lia)) end
                    | match goal with |- UCharArray.full ?op _ _ ** (_ ** UCharArray.undef_full _ (?m - _ - 1)) |-- _ =>
                sep_apply (st_last_u' op V S c m ltac:(lia) ltac:(lia)) end ]
            end;
            entailer!; x86_stclose ) ] ) ].

Ltac x86_s2 :=
  first [ ( 
  x86_sub; x86_bits;
  first [ solve [ exfalso; lia ]
        | ( match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
              match goal with |- CharArray.full ?op _ _ ** CharArray.undef_full _ (?m - _) |-- _ =>
                sep_apply (st_keep_s op V S c m ltac:(lia)) end
            end;
            entailer!; x86_stclose ) ] )
        | ( 
  x86_sub; x86_bits;
  first [ solve [ exfalso; lia ]
        | ( match goal with Htin : mp_tinv ?W ?V ?c ?S |- _ =>
              match goal with |- UCharArray.full ?op _ _ ** UCharArray.undef_full _ (?m - _) |-- _ =>
                sep_apply (st_keep_u op V S c m ltac:(lia)) end
            end;
            entailer!; x86_stclose ) ] ) ].

Ltac x86_sexp :=
  first [ ( 
  x86_sub;
  match goal with |- ?L |-- _ => match L with context [CharArray.undef_full ?p ?n] => sep_apply (ch_undef_split p n ltac:(x86_bits; lia)) end end;
  x86_exW; entailer!; x86_stclose )
        | ( 
  x86_sub;
  match goal with |- ?L |-- _ => match L with context [UCharArray.undef_full ?p ?n] => sep_apply (uc_undef_split p n ltac:(x86_bits; lia)) end end;
  x86_exW; entailer!; x86_stclose ) ].

Ltac x86_k1 :=
  repeat (match goal with H : context [Z.land ?c (8 * 1)] |- _ => replace (Z.land c (8 * 1)) with (Z.land c 8) in H by reflexivity end);
  try (match goal with |- context [Z.land ?c (8 * 1)] => replace (Z.land c (8 * 1)) with (Z.land c 8) by reflexivity end);
  repeat (match goal with H : context [Z.land ?c (4 * 1)] |- _ => replace (Z.land c (4 * 1)) with (Z.land c 4) in H by reflexivity end);
  try (match goal with |- context [Z.land ?c (4 * 1)] => replace (Z.land c (4 * 1)) with (Z.land c 4) by reflexivity end);
  repeat (match goal with H : context [Z.land ?c (2 * 1)] |- _ => replace (Z.land c (2 * 1)) with (Z.land c 2) in H by reflexivity end);
  try (match goal with |- context [Z.land ?c (2 * 1)] => replace (Z.land c (2 * 1)) with (Z.land c 2) by reflexivity end);
  repeat (match goal with H : context [Z.land ?c (1 * 1)] |- _ => replace (Z.land c (1 * 1)) with (Z.land c 1) in H by reflexivity end);
  try (match goal with |- context [Z.land ?c (1 * 1)] => replace (Z.land c (1 * 1)) with (Z.land c 1) by reflexivity end).

Ltac x86_gen1 :=
  intros; x86_sz; x86_k1; x86_lit;
  first
  [ solve [ x86_merge ]
  | solve [ x86_exp ]
  | solve [ entailer!; apply set1_sl8 ]
  | solve [ x86_st1 ]
  | solve [ x86_stk 4 ]
  | solve [ x86_stk 2 ]
  | solve [ x86_s1 ]
  | solve [ x86_s2 ]
  | solve [ x86_sexp ]
  | solve [ x86_skeep ]
  | solve [ x86_len; sep_apply ch_pad_start; entailer!; x86_pure ]
  | solve [ x86_len; sep_apply uc_pad_start; entailer!; x86_pure ]
  | solve [ x86_len; sep_apply ch_pad_mixed; try lia; entailer! ]
  | solve [ x86_len; sep_apply uc_pad_mixed; try lia; entailer! ]
  | solve [ x86_norm; x86_len; entailer!; x86_pure ]
  | solve [ x86_len; entailer!; x86_pure ]
  | solve [ entailer!; x86_pure ]
  | ( pre_process; x86_len; first [ solve [ x86_k ] | solve [ x86_fin ] | x86_gen0 ] ) ].

Ltac x86_gen :=
  first [ solve [ right; x86_gen1 ] | solve [ left; x86_gen1 ] | solve [ x86_gen1 ] | x86_gen1 ].
