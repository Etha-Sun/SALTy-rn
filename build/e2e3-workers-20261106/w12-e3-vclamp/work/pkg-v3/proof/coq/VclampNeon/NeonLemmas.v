(* Lane algebra of the NEON vclamp proofs: pack8 / lane8 identities, array element ranges, index shifts. *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampNeon.NeonModel.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Import ListNotations.

(* ---- byte lanes ---- *)
Lemma shiftr8_cons : forall a R, 0 <= a < 256 -> Z.shiftr (a + 256 * R) 8 = R.
Proof.
  intros. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  rewrite (Z.mul_comm 256 R), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma ulast8_range : forall x, 0 <= unsigned_last_nbits x 8 < 256.
Proof. intros. pose proof (unsigned_Lastnbits_range x 8). change (2 ^ 8) with 256 in H. lia. Qed.

Lemma lane8s_cons0 : forall a R, lane8s (unsigned_last_nbits a 8 + 256 * R) 0 = signed_last_nbits a 8.
Proof.
  intros. unfold lane8s. rewrite Z.mul_0_r, Z.shiftr_0_r.
  unfold signed_last_nbits, unsigned_last_nbits. change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
  rewrite (Z.mul_comm 256 R), Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma lane8u_cons0 : forall a R, lane8u (unsigned_last_nbits a 8 + 256 * R) 0 = unsigned_last_nbits a 8.
Proof.
  intros. unfold lane8u. rewrite Z.mul_0_r, Z.shiftr_0_r.
  unfold unsigned_last_nbits. change (2 ^ 8) with 256.
  rewrite (Z.mul_comm 256 R), Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma lane8s_consS : forall a R k, 0 < k -> lane8s (unsigned_last_nbits a 8 + 256 * R) k = lane8s R (k - 1).
Proof.
  intros. unfold lane8s.
  replace (8 * k) with (8 + 8 * (k - 1)) by lia.
  rewrite <- Z.shiftr_shiftr by lia. rewrite shiftr8_cons by (apply ulast8_range). reflexivity.
Qed.

Lemma lane8u_consS : forall a R k, 0 < k -> lane8u (unsigned_last_nbits a 8 + 256 * R) k = lane8u R (k - 1).
Proof.
  intros. unfold lane8u.
  replace (8 * k) with (8 + 8 * (k - 1)) by lia.
  rewrite <- Z.shiftr_shiftr by lia. rewrite shiftr8_cons by (apply ulast8_range). reflexivity.
Qed.

Lemma lane8s_last0 : forall a, lane8s (unsigned_last_nbits a 8) 0 = signed_last_nbits a 8.
Proof.
  intros. pose proof (lane8s_cons0 a 0) as H. rewrite Z.mul_0_r, Z.add_0_r in H. exact H.
Qed.
Lemma lane8u_last0 : forall a, lane8u (unsigned_last_nbits a 8) 0 = unsigned_last_nbits a 8.
Proof.
  intros. pose proof (lane8u_cons0 a 0) as H. rewrite Z.mul_0_r, Z.add_0_r in H. exact H.
Qed.

Ltac lane8_pack := unfold pack8; repeat first [ rewrite lane8s_consS by lia; simpl Z.sub | rewrite lane8u_consS by lia; simpl Z.sub ];
  first [ rewrite lane8s_cons0 | rewrite lane8u_cons0 | rewrite lane8s_last0 | rewrite lane8u_last0 ]; reflexivity.

Section pack.
Variables m0 m1 m2 m3 m4 m5 m6 m7 : Z.
Lemma lane8s_pack8_0 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 0 = signed_last_nbits m0 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_1 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 1 = signed_last_nbits m1 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_2 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 2 = signed_last_nbits m2 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_3 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 3 = signed_last_nbits m3 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_4 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 4 = signed_last_nbits m4 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_5 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 5 = signed_last_nbits m5 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_6 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 6 = signed_last_nbits m6 8. Proof. lane8_pack. Qed.
Lemma lane8s_pack8_7 : lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 7 = signed_last_nbits m7 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_0 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 0 = unsigned_last_nbits m0 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_1 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 1 = unsigned_last_nbits m1 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_2 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 2 = unsigned_last_nbits m2 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_3 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 3 = unsigned_last_nbits m3 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_4 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 4 = unsigned_last_nbits m4 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_5 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 5 = unsigned_last_nbits m5 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_6 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 6 = unsigned_last_nbits m6 8. Proof. lane8_pack. Qed.
Lemma lane8u_pack8_7 : lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 7 = unsigned_last_nbits m7 8. Proof. lane8_pack. Qed.
End pack.

Lemma sb_id : forall x, -128 <= x <= 127 -> signed_last_nbits x 8 = x.
Proof. intros. apply signed_last_nbits_eq; [lia|]. change (2 ^ (8 - 1)) with 128. lia. Qed.

Lemma ub_id : forall x, 0 <= x <= 255 -> unsigned_last_nbits x 8 = x.
Proof. intros. apply unsigned_last_nbits_eq. change (2 ^ 8) with 256. lia. Qed.

Lemma sb_range : forall x, -128 <= signed_last_nbits x 8 <= 127.
Proof. intros. pose proof (signed_Lastnbits_range x 8). change (2 ^ (8 - 1)) with 128 in H. lia. Qed.

Lemma ub_range : forall x, 0 <= unsigned_last_nbits x 8 <= 255.
Proof. intros. pose proof (ulast8_range x). lia. Qed.

Lemma sb_ub : forall x, signed_last_nbits (unsigned_last_nbits x 8) 8 = signed_last_nbits x 8.
Proof.
  intros. unfold signed_last_nbits, unsigned_last_nbits. change (2 ^ 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma lane8s_lane8u : forall w k, signed_last_nbits (lane8u w k) 8 = lane8s w k.
Proof.
  intros. unfold lane8u, lane8s, unsigned_last_nbits, signed_last_nbits. change (2 ^ 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma lane8u_range : forall w k, 0 <= lane8u w k <= 255.
Proof. intros. unfold lane8u. apply ub_range. Qed.
Lemma lane8s_range : forall w k, -128 <= lane8s w k <= 127.
Proof. intros. unfold lane8s. apply sb_range. Qed.

(* ext8 (vext_s8/u8 a b n): lane j of the result is lane (j+n) of a:b *)
Lemma ext_byte_lt : forall a b n k, k + n < 8 -> ext_byte a b n k = lane8u a (k + n).
Proof. intros. unfold ext_byte. replace (k + n <? 8) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. Qed.

Lemma ext_byte_ge : forall a b n k, 8 <= k + n -> ext_byte a b n k = lane8u b (k + n - 8).
Proof. intros. unfold ext_byte. replace (k + n <? 8) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.

Lemma ext8_lane_s : forall a b n j, 0 <= j < 8 -> 0 <= n -> j + n < 8 ->
  lane8s (ext8 a b n) j = lane8s a (j + n).
Proof.
  intros. unfold ext8.
  assert (Hj : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  destruct Hj as [?|[?|[?|[?|[?|[?|[?|?]]]]]]]; subst j;
    first [ rewrite lane8s_pack8_0 | rewrite lane8s_pack8_1 | rewrite lane8s_pack8_2 | rewrite lane8s_pack8_3
          | rewrite lane8s_pack8_4 | rewrite lane8s_pack8_5 | rewrite lane8s_pack8_6 | rewrite lane8s_pack8_7 ];
    rewrite ext_byte_lt by lia; rewrite lane8s_lane8u; reflexivity.
Qed.

(* ---- generic helper: element ranges of a char array ---- *)
Lemma CharArray_seg_range_pure : forall (l : list Z) x lo hi,
  CharArray.seg x lo hi l |-- “ Forall (fun v => -128 <= v <= 127) l ”.
Proof.
  induction l; intros; unfold CharArray.seg; simpl.
  - entailer!.
  - unfold StoreCharAsElement.storeA.
    prop_apply (store_char_range (x + lo * 1) a). Intros.
    pose proof (IHl x (lo + 1) hi) as IH. unfold CharArray.seg in IH.
    prop_apply IH. Intros.
    entailer!.
Qed.

Lemma CharArray_full_range_pure : forall (l : list Z) x n,
  CharArray.full x n l |-- “ Forall (fun v => -128 <= v <= 127) l ”.
Proof.
  intros. sep_apply (CharArray.full_to_seg x n l). apply CharArray_seg_range_pure.
Qed.

Lemma CharArray_full_range : forall (l : list Z) x n,
  CharArray.full x n l |-- “ Forall (fun v => -128 <= v <= 127) l ” && CharArray.full x n l.
Proof.
  intros. prop_apply (CharArray_full_range_pure l x n). Intros. entailer!.
Qed.

Lemma Znth_char_range : forall (l : list Z) i, Forall (fun v => -128 <= v <= 127) l -> -128 <= Znth i l 0 <= 127.
Proof.
  intros. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (List.length l)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

(* ---- index normalisation of witnesses ---- *)
Lemma idxE : forall (L : list Z) input input_pre n j,
  Znth (Z.quot (input + n * sizeof(CHAR) - input_pre) sizeof(CHAR) + j) L 0
  = Znth (Z.quot (input - input_pre) sizeof(CHAR) + (n + j)) L 0.
Proof.
  intros. rewrite sizeof_char. rewrite !Z.quot_1_r. f_equal. lia.
Qed.

Lemma idxS : forall x y, Z.quot (x - y) sizeof(CHAR) = x - y.
Proof.
  intros. rewrite sizeof_char. apply Z.quot_1_r.
Qed.

Lemma idxQ : forall x y q, x = y + q * sizeof(CHAR) -> Z.quot (x - y) sizeof(CHAR) = q.
Proof.
  intros. rewrite sizeof_char in *. rewrite Z.quot_1_r. lia.
Qed.

(* ---- generic lane of pack8 ---- *)
Lemma lane8s_pack8_gen : forall (f : Z -> Z) j, 0 <= j < 8 -> (forall i, 0 <= i < 8 -> -128 <= f i <= 127) ->
  lane8s (pack8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)) j = f j.
Proof.
  intros f j Hj Hr.
  assert (H : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  destruct H as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst j;
    first [ rewrite lane8s_pack8_0 | rewrite lane8s_pack8_1 | rewrite lane8s_pack8_2 | rewrite lane8s_pack8_3
          | rewrite lane8s_pack8_4 | rewrite lane8s_pack8_5 | rewrite lane8s_pack8_6 | rewrite lane8s_pack8_7 ];
    apply sb_id; apply Hr; lia.
Qed.

Lemma lane8u_pack8_gen : forall (f : Z -> Z) j, 0 <= j < 8 -> (forall i, 0 <= i < 8 -> 0 <= f i <= 255) ->
  lane8u (pack8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)) j = f j.
Proof.
  intros f j Hj Hr.
  assert (H : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  destruct H as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst j;
    first [ rewrite lane8u_pack8_0 | rewrite lane8u_pack8_1 | rewrite lane8u_pack8_2 | rewrite lane8u_pack8_3
          | rewrite lane8u_pack8_4 | rewrite lane8u_pack8_5 | rewrite lane8u_pack8_6 | rewrite lane8u_pack8_7 ];
    apply ub_id; apply Hr; lia.
Qed.

(* ---- the 8-lane tail of the NEON kernels: min -> max, lane j = clampmM of the loaded byte ---- *)
Lemma tail8_s : forall (L : list Z) B lo hi r r2 r3 r4 r5,
  (forall i, -128 <= Znth i L 0 <= 127) -> -128 <= lo <= 127 -> -128 <= hi <= 127 ->
  r = pack8 (Znth (B + 0) L 0) (Znth (B + 1) L 0) (Znth (B + 2) L 0) (Znth (B + 3) L 0)
            (Znth (B + 4) L 0) (Znth (B + 5) L 0) (Znth (B + 6) L 0) (Znth (B + 7) L 0) ->
  r2 = pack8 hi hi hi hi hi hi hi hi ->
  r3 = pack8 (s8_min (lane8s r 0) (lane8s r2 0)) (s8_min (lane8s r 1) (lane8s r2 1))
             (s8_min (lane8s r 2) (lane8s r2 2)) (s8_min (lane8s r 3) (lane8s r2 3))
             (s8_min (lane8s r 4) (lane8s r2 4)) (s8_min (lane8s r 5) (lane8s r2 5))
             (s8_min (lane8s r 6) (lane8s r2 6)) (s8_min (lane8s r 7) (lane8s r2 7)) ->
  r4 = pack8 lo lo lo lo lo lo lo lo ->
  r5 = pack8 (s8_max (lane8s r3 0) (lane8s r4 0)) (s8_max (lane8s r3 1) (lane8s r4 1))
             (s8_max (lane8s r3 2) (lane8s r4 2)) (s8_max (lane8s r3 3) (lane8s r4 3))
             (s8_max (lane8s r3 4) (lane8s r4 4)) (s8_max (lane8s r3 5) (lane8s r4 5))
             (s8_max (lane8s r3 6) (lane8s r4 6)) (s8_max (lane8s r3 7) (lane8s r4 7)) ->
  forall j, 0 <= j < 8 -> lane8s r5 j = clampmM (Znth (B + j) L 0) lo hi.
Proof.
  intros L B lo hi r r2 r3 r4 r5 HL Hlo Hhi Hr Hr2 Hr3 Hr4 Hr5 j Hj.
  assert (H1 : forall i, 0 <= i < 8 -> lane8s r i = Znth (B + i) L 0).
  { intros i Hi. rewrite Hr. pose proof (lane8s_pack8_gen (fun i => Znth (B + i) L 0) i Hi (fun k _ => HL (B + k))) as H.
    cbv beta in H. exact H. }
  assert (H2 : forall i, 0 <= i < 8 -> lane8s r2 i = hi).
  { intros i Hi. rewrite Hr2. pose proof (lane8s_pack8_gen (fun _ => hi) i Hi (fun k _ => Hhi)) as H.
    cbv beta in H. exact H. }
  assert (H4 : forall i, 0 <= i < 8 -> lane8s r4 i = lo).
  { intros i Hi. rewrite Hr4. pose proof (lane8s_pack8_gen (fun _ => lo) i Hi (fun k _ => Hlo)) as H.
    cbv beta in H. exact H. }
  assert (H3 : forall i, 0 <= i < 8 -> lane8s r3 i = Z.min (Znth (B + i) L 0) hi).
  { intros i Hi. rewrite Hr3.
    pose proof (lane8s_pack8_gen (fun i => s8_min (lane8s r i) (lane8s r2 i)) i Hi) as H. cbv beta in H.
    rewrite H.
    - unfold s8_min. rewrite H1, H2 by lia. reflexivity.
    - intros k Hk. unfold s8_min. rewrite H1, H2 by lia. pose proof (HL (B + k)). lia. }
  rewrite Hr5.
  pose proof (lane8s_pack8_gen (fun i => s8_max (lane8s r3 i) (lane8s r4 i)) j Hj) as H. cbv beta in H.
  rewrite H.
  - unfold s8_max, clampmM. rewrite H3, H4 by lia. reflexivity.
  - intros k Hk. unfold s8_max. rewrite H3, H4 by lia. pose proof (HL (B + k)). lia.
Qed.

Lemma tail8_u : forall (L : list Z) B lo hi r r2 r3 r4 r5,
  (forall i, 0 <= Znth i L 0 <= 255) -> 0 <= lo <= 255 -> 0 <= hi <= 255 ->
  r = pack8 (Znth (B + 0) L 0) (Znth (B + 1) L 0) (Znth (B + 2) L 0) (Znth (B + 3) L 0)
            (Znth (B + 4) L 0) (Znth (B + 5) L 0) (Znth (B + 6) L 0) (Znth (B + 7) L 0) ->
  r2 = pack8 hi hi hi hi hi hi hi hi ->
  r3 = pack8 (u8_min (lane8u r 0) (lane8u r2 0)) (u8_min (lane8u r 1) (lane8u r2 1))
             (u8_min (lane8u r 2) (lane8u r2 2)) (u8_min (lane8u r 3) (lane8u r2 3))
             (u8_min (lane8u r 4) (lane8u r2 4)) (u8_min (lane8u r 5) (lane8u r2 5))
             (u8_min (lane8u r 6) (lane8u r2 6)) (u8_min (lane8u r 7) (lane8u r2 7)) ->
  r4 = pack8 lo lo lo lo lo lo lo lo ->
  r5 = pack8 (u8_max (lane8u r3 0) (lane8u r4 0)) (u8_max (lane8u r3 1) (lane8u r4 1))
             (u8_max (lane8u r3 2) (lane8u r4 2)) (u8_max (lane8u r3 3) (lane8u r4 3))
             (u8_max (lane8u r3 4) (lane8u r4 4)) (u8_max (lane8u r3 5) (lane8u r4 5))
             (u8_max (lane8u r3 6) (lane8u r4 6)) (u8_max (lane8u r3 7) (lane8u r4 7)) ->
  forall j, 0 <= j < 8 -> lane8u r5 j = clampmM (Znth (B + j) L 0) lo hi.
Proof.
  intros L B lo hi r r2 r3 r4 r5 HL Hlo Hhi Hr Hr2 Hr3 Hr4 Hr5 j Hj.
  assert (H1 : forall i, 0 <= i < 8 -> lane8u r i = Znth (B + i) L 0).
  { intros i Hi. rewrite Hr. pose proof (lane8u_pack8_gen (fun i => Znth (B + i) L 0) i Hi (fun k _ => HL (B + k))) as H.
    cbv beta in H. exact H. }
  assert (H2 : forall i, 0 <= i < 8 -> lane8u r2 i = hi).
  { intros i Hi. rewrite Hr2. pose proof (lane8u_pack8_gen (fun _ => hi) i Hi (fun k _ => Hhi)) as H.
    cbv beta in H. exact H. }
  assert (H4 : forall i, 0 <= i < 8 -> lane8u r4 i = lo).
  { intros i Hi. rewrite Hr4. pose proof (lane8u_pack8_gen (fun _ => lo) i Hi (fun k _ => Hlo)) as H.
    cbv beta in H. exact H. }
  assert (H3 : forall i, 0 <= i < 8 -> lane8u r3 i = Z.min (Znth (B + i) L 0) hi).
  { intros i Hi. rewrite Hr3.
    pose proof (lane8u_pack8_gen (fun i => u8_min (lane8u r i) (lane8u r2 i)) i Hi) as H. cbv beta in H.
    rewrite H.
    - unfold u8_min. rewrite H1, H2 by lia. reflexivity.
    - intros k Hk. unfold u8_min. rewrite H1, H2 by lia. pose proof (HL (B + k)). lia. }
  rewrite Hr5.
  pose proof (lane8u_pack8_gen (fun i => u8_max (lane8u r3 i) (lane8u r4 i)) j Hj) as H. cbv beta in H.
  rewrite H.
  - unfold u8_max, clampmM. rewrite H3, H4 by lia. reflexivity.
  - intros k Hk. unfold u8_max. rewrite H3, H4 by lia. pose proof (HL (B + k)). lia.
Qed.

(* ---- vlistN of lanes = vgen ---- *)
Lemma vlist8_lanes_s : forall r (g : Z -> Z), (forall j, 0 <= j < 8 -> lane8s r j = g j) ->
  vlist8 (lane8s r 0) (lane8s r 1) (lane8s r 2) (lane8s r 3) (lane8s r 4) (lane8s r 5) (lane8s r 6) (lane8s r 7) = vgen g 8.
Proof.
  intros r g H. assert (E : vgen g 8 = [g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7]) by reflexivity. rewrite E. unfold vlist8.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)), (H 2 ltac:(lia)), (H 3 ltac:(lia)), (H 4 ltac:(lia)), (H 5 ltac:(lia)), (H 6 ltac:(lia)), (H 7 ltac:(lia)); reflexivity.
Qed.

Lemma vlist8_lanes_u : forall r (g : Z -> Z), (forall j, 0 <= j < 8 -> lane8u r j = g j) ->
  vlist8 (lane8u r 0) (lane8u r 1) (lane8u r 2) (lane8u r 3) (lane8u r 4) (lane8u r 5) (lane8u r 6) (lane8u r 7) = vgen g 8.
Proof.
  intros r g H. assert (E : vgen g 8 = [g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7]) by reflexivity. rewrite E. unfold vlist8.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)), (H 2 ltac:(lia)), (H 3 ltac:(lia)), (H 4 ltac:(lia)), (H 5 ltac:(lia)), (H 6 ltac:(lia)), (H 7 ltac:(lia)); reflexivity.
Qed.

Lemma vlist4_lanes_s : forall r (g : Z -> Z), (forall j, 0 <= j < 4 -> lane8s r j = g j) ->
  vlist4 (lane8s r 0) (lane8s r 1) (lane8s r 2) (lane8s r 3) = vgen g 4.
Proof.
  intros r g H. assert (E : vgen g 4 = [g 0; g 1; g 2; g 3]) by reflexivity. rewrite E. unfold vlist4.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)), (H 2 ltac:(lia)), (H 3 ltac:(lia)); reflexivity.
Qed.

Lemma vlist4_lanes_u : forall r (g : Z -> Z), (forall j, 0 <= j < 4 -> lane8u r j = g j) ->
  vlist4 (lane8u r 0) (lane8u r 1) (lane8u r 2) (lane8u r 3) = vgen g 4.
Proof.
  intros r g H. assert (E : vgen g 4 = [g 0; g 1; g 2; g 3]) by reflexivity. rewrite E. unfold vlist4.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)), (H 2 ltac:(lia)), (H 3 ltac:(lia)); reflexivity.
Qed.

Lemma vlist2_lanes_s : forall r (g : Z -> Z), (forall j, 0 <= j < 2 -> lane8s r j = g j) ->
  vlist2 (lane8s r 0) (lane8s r 1) = vgen g 2.
Proof.
  intros r g H. assert (E : vgen g 2 = [g 0; g 1]) by reflexivity. rewrite E. unfold vlist2.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)); reflexivity.
Qed.

Lemma vlist2_lanes_u : forall r (g : Z -> Z), (forall j, 0 <= j < 2 -> lane8u r j = g j) ->
  vlist2 (lane8u r 0) (lane8u r 1) = vgen g 2.
Proof.
  intros r g H. assert (E : vgen g 2 = [g 0; g 1]) by reflexivity. rewrite E. unfold vlist2.
  rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia)); reflexivity.
Qed.

Lemma vlist1_lanes_s : forall r (g : Z -> Z), (forall j, 0 <= j < 1 -> lane8s r j = g j) ->
  vlist1 (lane8s r 0) = vgen g 1.
Proof.
  intros r g H. assert (E : vgen g 1 = [g 0]) by reflexivity. rewrite E. unfold vlist1.
  rewrite (H 0 ltac:(lia)); reflexivity.
Qed.

Lemma vlist1_lanes_u : forall r (g : Z -> Z), (forall j, 0 <= j < 1 -> lane8u r j = g j) ->
  vlist1 (lane8u r 0) = vgen g 1.
Proof.
  intros r g H. assert (E : vgen g 1 = [g 0]) by reflexivity. rewrite E. unfold vlist1.
  rewrite (H 0 ltac:(lia)); reflexivity.
Qed.

(* ---- tail dispatch on the low three bits of batch ---- *)
Lemma land_pat_000 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 = 0 -> Z.land b 2 = 0 -> Z.land b 1 = 0 -> False.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_001 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 = 0 -> Z.land b 2 = 0 -> Z.land b 1 <> 0 -> b = 1.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_010 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 = 0 -> Z.land b 2 <> 0 -> Z.land b 1 = 0 -> b = 2.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_011 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 = 0 -> Z.land b 2 <> 0 -> Z.land b 1 <> 0 -> b = 3.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_100 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 <> 0 -> Z.land b 2 = 0 -> Z.land b 1 = 0 -> b = 4.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_101 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 <> 0 -> Z.land b 2 = 0 -> Z.land b 1 <> 0 -> b = 5.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_110 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 <> 0 -> Z.land b 2 <> 0 -> Z.land b 1 = 0 -> b = 6.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.

Lemma land_pat_111 : forall b, 0 <= b < 8 -> b <> 0 -> Z.land b 4 <> 0 -> Z.land b 2 <> 0 -> Z.land b 1 <> 0 -> b = 7.
Proof.
  intros b Hb H0 H4 H2 H1.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
    first [ reflexivity | exfalso; first [ apply H0; reflexivity | vm_compute in H4, H2, H1; congruence ] ].
Qed.


Lemma merge2 : forall output_pre output K b (l1 l2 : list Z), 0 <= K -> 0 <= b ->
  output = output_pre + K * sizeof(CHAR) ->
  CharArray.full output b l2 ** CharArray.full output_pre K l1
  |-- CharArray.full output_pre (K + b) (l1 ++ l2).
Proof.
  intros output_pre output K b l1 l2 HK Hb Ho.
  pose proof (CharArray.full_merge_to_full output_pre K (K + b) l1 l2) as H1.
  replace (K + b - K) with b in H1 by lia.
  replace output with (output_pre + K * sizeof(CHAR)) by lia.
  rewrite (logic_equiv_sepcon_comm (CharArray.full (output_pre + K * sizeof(CHAR)) b l2) (CharArray.full output_pre K l1)).
  apply H1. lia.
Qed.

Lemma merge_out : forall output_pre output K a b (l1 l2 : list Z), 0 <= K -> 0 <= a -> 0 <= b ->
  output = output_pre + K * sizeof(CHAR) ->
  CharArray.full output_pre (K + a) l1 ** CharArray.full (output + a * sizeof(CHAR)) b l2
  |-- CharArray.full output_pre (K + a + b) (l1 ++ l2).
Proof.
  intros output_pre output K a b l1 l2 HK Ha Hb Ho.
  pose proof (CharArray.full_merge_to_full output_pre (K + a) (K + a + b) l1 l2) as H1.
  replace (K + a + b - (K + a)) with b in H1 by lia.
  replace (output + a * sizeof(CHAR)) with (output_pre + (K + a) * sizeof(CHAR)) by (rewrite Ho, sizeof_char; lia).
  apply H1. lia.
Qed.

Lemma land4_ge : forall b, 0 <= b < 8 -> Z.land b 4 <> 0 -> 4 <= b.
Proof.
  intros b Hb H.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b; first [ lia | exfalso; apply H; reflexivity ].
Qed.

Lemma land2_ge : forall b, 0 <= b < 8 -> Z.land b 2 <> 0 -> 2 <= b.
Proof.
  intros b Hb H.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b; first [ lia | exfalso; apply H; reflexivity ].
Qed.

Lemma land_bits : forall b, 0 <= b < 8 ->
  (Z.land b 4 = 0 \/ Z.land b 4 = 4) /\ (Z.land b 2 = 0 \/ Z.land b 2 = 2) /\ (Z.land b 1 = 0 \/ Z.land b 1 = 1) /\
  b = Z.land b 4 + Z.land b 2 + Z.land b 1.
Proof.
  intros b Hb.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b; vm_compute; repeat split; auto.
Qed.

Lemma land1_ge : forall b, 0 <= b < 8 -> Z.land b 1 <> 0 -> 1 <= b.
Proof.
  intros b Hb H.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b; first [ lia | exfalso; apply H; reflexivity ].
Qed.
