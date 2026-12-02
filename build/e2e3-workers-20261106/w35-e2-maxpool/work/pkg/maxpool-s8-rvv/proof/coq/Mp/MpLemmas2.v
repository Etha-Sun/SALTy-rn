(* MpLemmas2: lengths and step lemmas of the output-state functions of MpModel. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2 MpLemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma mp_gen_zero_L : forall f, mp_gen 0 f = [].
Proof. reflexivity. Qed.

(* QCP's casts to 8 bits are the model's normalisations *)
From compcert.lib Require Import Coqlib.
From SimpleC.SL Require Import IntLib.
Lemma sl8_nv : forall x, signed_last_nbits x 8 = mp_nv 1 x.
Proof.
  intros x. unfold mp_nv. simpl. unfold signed_last_nbits, mp_s8.
  change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
  destruct (zlt (x mod 256) 128) as [H|H]; destruct (Z.ltb_spec (x mod 256) 128); lia.
Qed.
Lemma ul8_nv : forall x, unsigned_last_nbits x 8 = mp_nv 0 x.
Proof.
  intros x. unfold mp_nv. simpl. unfold unsigned_last_nbits, mp_u8.
  change (2 ^ 8) with 256. reflexivity.
Qed.

Section StateLemmas.
Variables (sg : Z) (T F : list Z) (fb K ioff istride step oinc lo hi C P : Z) (Out : list Z).
Hypothesis Hctx : mp_ctx T F Out fb K ioff istride step oinc C P 0.

Lemma ctx_facts : 0 < P /\ 0 < C /\ 0 <= oinc /\ (P - 1) * oinc + C <= Zlength Out.
Proof. unfold mp_ctx in Hctx. lia. Qed.

Lemma row_length : forall p, Zlength (mp_row sg T F fb K ioff istride step lo hi C p) = C.
Proof.
  intros p. unfold mp_row. apply mp_gen_length. destruct ctx_facts. lia.
Qed.

Lemma run_length : forall n, (Z.of_nat n <= P)%Z ->
  Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out n) = Zlength Out.
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  induction n as [|m IH]; intros Hn; simpl; [reflexivity|].
  assert (Hm : (Z.of_nat m <= P)%Z) by lia.
  rewrite mp_write_length; [apply IH; exact Hm| |].
  - nia.
  - rewrite row_length. assert (Z.of_nat m * oinc <= (P - 1) * oinc) by nia. lia.
Qed.

Lemma runz_length : forall p, 0 <= p <= P -> Zlength (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) = Zlength Out.
Proof.
  intros p Hp. unfold mp_runz. apply run_length. lia.
Qed.

Lemma runz_S : forall p, 0 <= p ->
  mp_runz sg T F fb K ioff istride step oinc lo hi C Out (p + 1) =
  mp_write (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) (p * oinc)
    (mp_row sg T F fb K ioff istride step lo hi C p).
Proof.
  intros p Hp. unfold mp_runz.
  replace (Z.to_nat (p + 1)) with (S (Z.to_nat p)) by lia.
  simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma runz_0 : mp_runz sg T F fb K ioff istride step oinc lo hi C Out 0 = Out.
Proof. reflexivity. Qed.

Lemma base_length : forall p t, 0 <= p < P -> Zlength (mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) = Zlength Out.
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t Hp. unfold mp_base.
  assert (HR : Zlength (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) = Zlength Out) by (apply runz_length; lia).
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  destruct (t =? 0); [exact HR|].
  rewrite mp_write_length; [exact HR| nia |]. rewrite HR, mp_gen_length by lia. lia.
Qed.

Lemma state_length : forall p t c0, 0 <= p < P -> 0 <= c0 <= C ->
  Zlength (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t c0) = Zlength Out.
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t c0 Hp Hc. unfold mp_state.
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  rewrite mp_write_length; [apply base_length; lia| nia |]. rewrite base_length by lia. rewrite mp_gen_length by lia. lia.
Qed.

Lemma state_0_0 : forall p, 0 <= p < P ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p 0 0 = mp_runz sg T F fb K ioff istride step oinc lo hi C Out p.
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p Hp. unfold mp_state, mp_base. simpl. rewrite mp_gen_zero_L.
  apply mp_write_nil. rewrite runz_length by lia.
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia. nia.
Qed.

Lemma state_step : forall p t d n, 0 <= p < P -> 0 <= d -> 0 <= n -> d + n <= C ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p t (d + n) =
  sublist 0 (p * oinc + d) (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t d) ++
  mp_gen n (fun k => mp_accz sg T F fb K ioff istride step lo hi p (d + k) t) ++
  sublist (p * oinc + d + n) (Zlength Out) (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t d).
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t d n Hp Hd Hn Hdn.
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hb : Zlength (mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) = Zlength Out) by (apply base_length; lia).
  set (base := mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) in *.
  set (acc := fun ch => mp_accz sg T F fb K ioff istride step lo hi p ch t).
  assert (HS : Zlength (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t d) = Zlength Out)
    by (apply state_length; lia).
  assert (HS2 : Zlength (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t (d + n)) = Zlength Out)
    by (apply state_length; lia).
  set (S := mp_state sg T F fb K ioff istride step oinc lo hi C Out p t d) in *.
  assert (HSdef : S = mp_write base (p * oinc) (mp_gen d acc)) by reflexivity.
  assert (HS2def : mp_state sg T F fb K ioff istride step oinc lo hi C Out p t (d + n) = mp_write base (p * oinc) (mp_gen (d + n) acc)) by reflexivity.
  rewrite HS2def.
  assert (Hpos : p * oinc + d + n <= Zlength Out) by nia.
  apply mp_list_ext.
  - rewrite <- HS2def, HS2. rewrite !Zlength_app, !Zlength_sublist, mp_gen_length by lia. lia.
  - intros j Hj. rewrite <- HS2def in Hj. rewrite HS2 in Hj.
    rewrite mp_write_nth by (try rewrite mp_gen_length; lia).
    rewrite mp_gen_length by lia.
    destruct (Z.ltb_spec j (p * oinc)).
    + rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
      rewrite Znth_sublist by lia.
      rewrite HSdef, mp_write_nth by (try rewrite mp_gen_length; lia). rewrite mp_gen_length by lia.
      destruct (Z.ltb_spec (j + 0) (p * oinc)); [f_equal; lia | lia].
    + destruct (Z.ltb_spec j (p * oinc + (d + n))).
      * destruct (Z.ltb_spec j (p * oinc + d)).
        -- rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
           rewrite Znth_sublist by lia.
           rewrite HSdef, mp_write_nth by (try rewrite mp_gen_length; lia). rewrite mp_gen_length by lia.
           destruct (Z.ltb_spec (j + 0) (p * oinc)); [lia|].
           destruct (Z.ltb_spec (j + 0) (p * oinc + d)); [|lia].
           rewrite !mp_gen_nth by lia. f_equal. lia.
        -- rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
           rewrite Zlength_sublist by lia.
           rewrite app_Znth1 by (rewrite mp_gen_length; lia).
           rewrite !mp_gen_nth by lia. unfold acc. f_equal. lia.
      * rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
        rewrite Zlength_sublist by lia.
        rewrite app_Znth2 by (rewrite mp_gen_length; lia).
        rewrite mp_gen_length by lia.
        rewrite Znth_sublist by lia.
        rewrite HSdef, mp_write_nth by (try rewrite mp_gen_length; lia). rewrite mp_gen_length by lia.
        replace (p * oinc + d - 0) with (p * oinc + d) by lia.
        replace (j - (p * oinc + d) - n + (p * oinc + d + n)) with j by lia.
        destruct (Z.ltb_spec j (p * oinc)); [lia|].
        destruct (Z.ltb_spec j (p * oinc + d)); [lia|].
        reflexivity.
Qed.

(* overwriting a complete row at the pixel offset makes the base of the pass irrelevant *)
Lemma base_write_same : forall p t f, 0 <= p < P ->
  mp_write (mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) (p * oinc) (mp_gen C f) =
  mp_write (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) (p * oinc) (mp_gen C f).
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t f Hp. unfold mp_base.
  assert (HR : Zlength (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) = Zlength Out) by (apply runz_length; lia).
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  destruct (t =? 0); [reflexivity|].
  apply mp_write_write; [nia | rewrite mp_gen_length by lia; rewrite HR; nia | rewrite !mp_gen_length by lia; reflexivity].
Qed.

Lemma state_t_0 : forall p t, 0 <= p < P -> 1 <= t ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p t 0 =
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p (t - 1) C.
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t Hp Ht.
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  assert (E1 : mp_state sg T F fb K ioff istride step oinc lo hi C Out p t 0 =
               mp_base sg T F fb K ioff istride step oinc lo hi C Out p t).
  { unfold mp_state. rewrite mp_gen_zero_L. apply mp_write_nil. rewrite base_length by lia. nia. }
  assert (E2 : mp_state sg T F fb K ioff istride step oinc lo hi C Out p (t - 1) C =
               mp_write (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) (p * oinc)
                 (mp_gen C (fun ch => mp_accz sg T F fb K ioff istride step lo hi p ch (t - 1)))).
  { unfold mp_state. apply base_write_same; lia. }
  rewrite E1, E2. unfold mp_base.
  destruct (t =? 0) eqn:E; [apply Z.eqb_eq in E; lia|]. reflexivity.
Qed.

Lemma state_end : forall p, 0 <= p < P ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p (mp_nx K) C =
  mp_runz sg T F fb K ioff istride step oinc lo hi C Out (p + 1).
Proof.
  intros p Hp. rewrite runz_S by lia. unfold mp_state. rewrite base_write_same by lia.
  try (unfold mp_row, mp_pix; reflexivity).
Qed.

Lemma state_t_0' : forall p t, 0 <= p < P -> 0 <= t ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p (t + 1) 0 =
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p t C.
Proof.
  intros p t Hp Ht. rewrite (state_t_0 p (t + 1) Hp ltac:(lia)). f_equal. lia.
Qed.

Lemma ctx_K : 0 <= K.
Proof. unfold mp_ctx in Hctx. lia. Qed.

Lemma ctx_K_le : K <= 4611686018427387904.
Proof. unfold mp_ctx, mp_two62 in Hctx. lia. Qed.

Lemma rows_inst : forall p e, 0 <= p < P -> 0 <= e < mp_kn K ->
  fb <= mp_addr T ioff istride step p e /\ mp_addr T ioff istride step p e + C <= fb + Zlength F.
Proof.
  intros p e Hp He. unfold mp_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  pose proof (H22 p e Hp He) as R. lia.
Qed.

Lemma ctx_table : 0 <= step /\ mp_kn K <= Zlength T /\ 1 <= Zlength T /\
  (forall p e, 0 <= p < P -> 0 <= e < mp_kn K -> 0 <= p * step + e < Zlength T).
Proof.
  unfold mp_ctx in Hctx. unfold mp_kn in *.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21).
  assert (Hps : 0 <= (P - 1) * step) by nia.
  assert (Hk : 1 <= Z.max K 1) by lia.
  split; [lia|]. split; [nia|]. split; [nia|].
  intros p e Hp He. assert (p * step <= (P - 1) * step) by nia. lia.
Qed.

Lemma Forall_Znth_L : forall (Q : Z -> Prop) (l : list Z) i, Forall Q l -> 0 <= i < Zlength l -> Q (Znth i l 0).
Proof.
  intros Q l i HF Hi. unfold Znth. rewrite Forall_forall in HF. apply HF. apply nth_In.
  rewrite Zlength_correct in Hi. lia.
Qed.

(* the table entries are below 2^62 (mp_ctx) *)
Lemma ctx_T_bound : forall i, 0 <= i < Zlength T -> 0 <= Znth i T 0 < mp_two62.
Proof.
  intros i Hi. unfold mp_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  exact (Forall_Znth_L (fun x => 0 <= x < mp_two62) T i H16 Hi).
Qed.

(* the 64-bit address arithmetic `(uintptr_t) iK + input_offset` does not wrap *)
Lemma addr_wrap : forall p e, 0 <= p < P -> 0 <= e < mp_kn K ->
  unsigned_last_nbits (unsigned_last_nbits (Znth (mp_mul step p + e) T 0) 64 + (ioff + mp_mul istride p)) 64 =
  mp_addr T ioff istride step p e.
Proof.
  intros p e Hp He.
  destruct (ctx_table) as (Ct1 & Ct2 & Ct3 & Ct4).
  assert (Hi : 0 <= mp_mul step p + e < Zlength T).
  { unfold mp_mul. pose proof (Ct4 p e Hp He). rewrite Z.mul_comm. lia. }
  pose proof (ctx_T_bound _ Hi) as HT.
  assert (Hd : ioff + mp_mul istride p < mp_two62 /\ 0 <= ioff + mp_mul istride p).
  { unfold mp_ctx in Hctx.
    destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
    unfold mp_mul. assert (p * istride <= (P - 1) * istride) by nia. assert (0 <= p * istride) by nia.
    split; lia. }
  unfold mp_addr. unfold mp_two62 in *.
  assert (Hq : mp_mul step p = p * step) by (unfold mp_mul; ring). rewrite Hq in *.
  assert (Hq2 : mp_mul istride p = p * istride) by (unfold mp_mul; ring). rewrite Hq2 in *.
  rewrite (unsigned_last_nbits_eq (Znth (p * step + e) T 0) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  rewrite (unsigned_last_nbits_eq (Znth (p * step + e) T 0 + (ioff + p * istride)) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  lia.
Qed.

(* a position that has not been written yet in pass t holds the result of pass t-1 *)
Lemma state_prev : forall p t d ch, 0 <= p < P -> 1 <= t -> 0 <= d <= ch -> ch < C ->
  Znth (p * oinc + ch) (mp_state sg T F fb K ioff istride step oinc lo hi C Out p t d) 0 =
  mp_accz sg T F fb K ioff istride step lo hi p ch (t - 1).
Proof.
  destruct ctx_facts as (HP & HC & Ho & HO).
  intros p t d ch Hp Ht Hd Hch.
  assert (Hm : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hm0 : 0 <= p * oinc) by nia.
  assert (HB : Zlength (mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) = Zlength Out) by (apply base_length; lia).
  assert (HG : Zlength (mp_gen d (fun ch0 => mp_accz sg T F fb K ioff istride step lo hi p ch0 t)) = d) by (apply mp_gen_length; lia).
  unfold mp_state.
  rewrite mp_write_nth by (rewrite ?HB, ?HG; lia).
  rewrite HG.
  destruct (Z.ltb_spec (p * oinc + ch) (p * oinc)); [lia|].
  destruct (Z.ltb_spec (p * oinc + ch) (p * oinc + d)); [lia|].
  unfold mp_base.
  destruct (Z.eqb_spec t 0); [lia|].
  assert (HR : Zlength (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) = Zlength Out) by (apply runz_length; lia).
  assert (HG2 : Zlength (mp_gen C (fun ch0 => mp_accz sg T F fb K ioff istride step lo hi p ch0 (t - 1))) = C) by (apply mp_gen_length; lia).
  rewrite mp_write_nth by (rewrite ?HR, ?HG2; lia).
  rewrite HG2.
  destruct (Z.ltb_spec (p * oinc + ch) (p * oinc)); [lia|].
  destruct (Z.ltb_spec (p * oinc + ch) (p * oinc + C)); [|lia].
  rewrite mp_gen_nth by lia.
  f_equal. lia.
Qed.

End StateLemmas.

(* the entry of a slot lies in the pixel's window of entries *)
Lemma ent_range : forall K t j, 0 <= K -> 0 <= t -> 0 <= j -> (t = 0 \/ 9 * t < K) ->
  0 <= mp_ent K t j < mp_kn K.
Proof.
  intros K t j HK Ht Hj Htk. unfold mp_ent, mp_kn.
  destruct (Z.ltb_spec (9 * t + j) K); destruct Htk as [Hx|Hx]; subst; lia.
Qed.

Lemma nx_bound : forall K g, 0 <= g -> g < mp_nx K -> 9 * (g + 1) < K.
Proof.
  intros K g Hg H. unfold mp_nx in H.
  destruct (Z.leb_spec 0 ((K - 1) / 9)); [|lia].
  pose proof (Z.div_mod (K - 1) 9 ltac:(lia)).
  pose proof (Z.mod_pos_bound (K - 1) 9 ltac:(lia)).
  assert ((K - 1) / 9 >= g + 1) by (rewrite Z.max_r in H by lia; lia).
  nia.
Qed.

Lemma nx_from_k : forall K g, 0 <= g -> 9 * g + 9 < K -> g < mp_nx K.
Proof.
  intros K g Hg H. unfold mp_nx.
  pose proof (Z.div_mod (K - 1) 9 ltac:(lia)).
  pose proof (Z.mod_pos_bound (K - 1) 9 ltac:(lia)).
  assert ((K - 1) / 9 >= g + 1) by nia.
  rewrite Z.max_r by lia. lia.
Qed.

(* cursor / entry arithmetic of the later passes (t = G + 1, remaining count k = K - 9 - 9 * G > 0) *)
Lemma cur_prev : forall K G J, 0 <= G -> 1 <= J <= 8 -> J < K - 9 - 9 * G ->
  mp_cur K (G + 1) (J - 1) = 9 * (G + 1) + J.
Proof. intros. unfold mp_cur. lia. Qed.

Lemma cur_pass_end : forall K G, 0 <= G -> 0 < K - 9 - 9 * G ->
  mp_cur K G 8 = 9 * (G + 1).
Proof. intros. unfold mp_cur. lia. Qed.

Lemma cur_pass0_slot0 : forall K G, 0 <= G -> 0 < K - 9 - 9 * G ->
  mp_cur K (G + 1) 0 = 9 * (G + 1) + 1.
Proof. intros. unfold mp_cur. lia. Qed.

Lemma cur_taken : forall K G J, 0 <= G -> 0 <= J <= 8 -> J < K - 9 - 9 * G ->
  mp_cur K (G + 1) J = 9 * (G + 1) + J + 1.
Proof. intros. unfold mp_cur. lia. Qed.

Lemma ent_taken : forall K G J, 0 <= G -> 0 <= J <= 8 -> J < K - 9 - 9 * G ->
  mp_ent K (G + 1) J = 9 * (G + 1) + J.
Proof.
  intros. unfold mp_ent. destruct (Z.ltb_spec (9 * (G + 1) + J) K); lia.
Qed.

Lemma cur_else : forall K G J, 0 <= G -> 1 <= J <= 8 -> K - 9 - 9 * G <= J ->
  mp_cur K (G + 1) (J - 1) = mp_cur K (G + 1) J.
Proof. intros. unfold mp_cur. lia. Qed.

Lemma ent_else : forall K G J, 0 <= G -> 1 <= J <= 8 -> K - 9 - 9 * G <= J ->
  mp_ent K (G + 1) 0 = mp_ent K (G + 1) J.
Proof.
  intros. unfold mp_ent.
  destruct (Z.ltb_spec (9 * (G + 1) + 0) K), (Z.ltb_spec (9 * (G + 1) + J) K); lia.
Qed.

Lemma ent_slot0 : forall K G, 0 <= G -> 0 < K - 9 - 9 * G ->
  mp_ent K (G + 1) 0 = 9 * (G + 1).
Proof. intros. unfold mp_ent. destruct (Z.ltb_spec (9 * (G + 1) + 0) K); lia. Qed.
