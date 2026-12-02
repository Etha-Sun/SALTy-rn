(* The 16-vshuff transpose network of the HVX K helper (impl/x8-packw-x8c8-gemm-goi-hvx.c, KC main loop multiple of 8x128)
   packs 8 rows of 128 bytes into 1024 bytes: out[64*kb + 8*r + j] = v_r[8*kb + j] (kb < 16, r < 8, j < 8).
   Proof: vshuff is a data independent permutation (naturality under [map W]); the network is evaluated once on index tags. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition lo2 (p : list Z * list Z) : list Z := fst p.
Definition hi2 (p : list Z * list Z) : list Z := snd p.

(* the network exactly as written in the source; result: the vectors a4_0 .. a4_7 *)
Definition net (v0 v1 v2 v3 v4 v5 v6 v7 : list Z) : list (list Z) :=
  let p1_0 := hvx_vshuff v1 v0 8 in let p1_2 := hvx_vshuff v3 v2 8 in
  let p1_4 := hvx_vshuff v5 v4 8 in let p1_6 := hvx_vshuff v7 v6 8 in
  let a1_0 := lo2 p1_0 in let a1_1 := hi2 p1_0 in let a1_2 := lo2 p1_2 in let a1_3 := hi2 p1_2 in
  let a1_4 := lo2 p1_4 in let a1_5 := hi2 p1_4 in let a1_6 := lo2 p1_6 in let a1_7 := hi2 p1_6 in
  let p2_0 := hvx_vshuff a1_2 a1_0 16 in let p2_1 := hvx_vshuff a1_3 a1_1 16 in
  let p2_4 := hvx_vshuff a1_6 a1_4 16 in let p2_5 := hvx_vshuff a1_7 a1_5 16 in
  let a2_0 := lo2 p2_0 in let a2_2 := hi2 p2_0 in let a2_1 := lo2 p2_1 in let a2_3 := hi2 p2_1 in
  let a2_4 := lo2 p2_4 in let a2_6 := hi2 p2_4 in let a2_5 := lo2 p2_5 in let a2_7 := hi2 p2_5 in
  let p3_0 := hvx_vshuff a2_4 a2_0 32 in let p3_1 := hvx_vshuff a2_5 a2_1 32 in
  let p3_2 := hvx_vshuff a2_6 a2_2 32 in let p3_3 := hvx_vshuff a2_7 a2_3 32 in
  let a3_0 := lo2 p3_0 in let a3_4 := hi2 p3_0 in let a3_1 := lo2 p3_1 in let a3_5 := hi2 p3_1 in
  let a3_2 := lo2 p3_2 in let a3_6 := hi2 p3_2 in let a3_3 := lo2 p3_3 in let a3_7 := hi2 p3_3 in
  let p4_0 := hvx_vshuff a3_1 a3_0 64 in let p4_2 := hvx_vshuff a3_3 a3_2 64 in
  let p4_4 := hvx_vshuff a3_5 a3_4 64 in let p4_6 := hvx_vshuff a3_7 a3_6 64 in
  [lo2 p4_0; hi2 p4_0; lo2 p4_2; hi2 p4_2; lo2 p4_4; hi2 p4_4; lo2 p4_6; hi2 p4_6].

(* the 1024 output bytes: a4_0 at out+0, a4_2 at 128, a4_4 at 256, a4_6 at 384, a4_1 at 512, a4_3 at 640, a4_5 at 768, a4_7 at 896 *)
Definition net_out (v0 v1 v2 v3 v4 v5 v6 v7 : list Z) : list Z :=
  match net v0 v1 v2 v3 v4 v5 v6 v7 with
  | [a0; a1; a2; a3; a4; a5; a6; a7] => a0 ++ a2 ++ a4 ++ a6 ++ a1 ++ a3 ++ a5 ++ a7
  | _ => []
  end.

Lemma Znth_map_W : forall (W : Z -> Z) (l : list Z) k, 0 <= k < Zlength l -> Znth k (map W l) 0 = W (Znth k l 0).
Proof.
  intros W l k Hk. unfold Znth.
  assert (Hl : (Z.to_nat k < length l)%nat) by (rewrite Zlength_correct in Hk; lia).
  rewrite (nth_indep (map W l) 0 (W 0)) by (rewrite length_map; exact Hl).
  apply (map_nth W l 0 (Z.to_nat k)).
Qed.

Lemma Zlength_map_Z : forall (W : Z -> Z) (l : list Z), Zlength (map W l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma map_hgen : forall (W : Z -> Z) n (f f' : Z -> Z), 0 <= n -> (forall k, 0 <= k < n -> f' k = W (f k)) ->
  hgen n f' = map W (hgen n f).
Proof.
  intros W n f f' Hn H. apply list_ext_Znth.
  - rewrite Zlength_map_Z, !Zlength_hgen by lia. reflexivity.
  - intros i Hi. rewrite Zlength_hgen in Hi by lia.
    rewrite Znth_hgen by lia. rewrite Znth_map_W by (rewrite Zlength_hgen; lia).
    rewrite Znth_hgen by lia. apply H. lia.
Qed.

Definition idx_ok (off : Z) : bool :=
  forallb (fun k => if Z.land k off =? 0 then k + off <? 128 else off <=? k) (Zseq 0 128).

Lemma idx_ok_spec : forall off, idx_ok off = true -> forall k, 0 <= k < 128 ->
  (Z.land k off = 0 -> k + off < 128) /\ (Z.land k off <> 0 -> off <= k).
Proof.
  intros off H k Hk. unfold idx_ok in H. rewrite forallb_forall in H.
  assert (Hin : In k (Zseq 0 128)).
  { assert (Hn : (Z.to_nat k < length (Zseq 0 (Z.to_nat 128)))%nat) by (rewrite Zseq_length; lia).
    pose proof (nth_In (Zseq 0 (Z.to_nat 128)) 0 Hn) as Hi.
    rewrite Zseq_nth in Hi by lia.
    replace (0 + Z.of_nat (Z.to_nat k)) with k in Hi by lia. exact Hi. }
  specialize (H k Hin).
  destruct (Z.land k off =? 0) eqn:E.
  - apply Z.eqb_eq in E. apply Z.ltb_lt in H. split; [ intros _; exact H | intros C; congruence ].
  - apply Z.eqb_neq in E. apply Z.leb_le in H. split; [ intros C; congruence | intros _; exact H ].
Qed.

Lemma stage_nat : forall (W : Z -> Z) off a b, 0 < off -> idx_ok off = true -> Zlength a = 128 -> Zlength b = 128 ->
  hvx_vshuff_stage off (map W a, map W b) =
  (map W (fst (hvx_vshuff_stage off (a, b))), map W (snd (hvx_vshuff_stage off (a, b)))).
Proof.
  intros W off a b Hpos Hok Ha Hb. unfold hvx_vshuff_stage. cbn [fst snd].
  f_equal.
  - apply map_hgen with (f := fun k => if Z.land k off =? 0 then Znth k a 0 else Znth (k - off) b 0); [ lia | ].
    intros k Hk. pose proof (idx_ok_spec off Hok k Hk) as [H1 H2].
    destruct (Z.land k off =? 0) eqn:E.
    + apply Z.eqb_eq in E. apply Znth_map_W. lia.
    + apply Z.eqb_neq in E. apply Znth_map_W. specialize (H2 E). lia.
  - apply map_hgen with (f := fun k => if Z.land k off =? 0 then Znth (k + off) a 0 else Znth k b 0); [ lia | ].
    intros k Hk. pose proof (idx_ok_spec off Hok k Hk) as [H1 H2].
    destruct (Z.land k off =? 0) eqn:E.
    + apply Z.eqb_eq in E. apply Znth_map_W. specialize (H1 E). lia.
    + apply Z.eqb_neq in E. apply Znth_map_W. lia.
Qed.

Lemma vshuff_nat : forall (W : Z -> Z) u v rt, Zlength u = 128 -> Zlength v = 128 ->
  hvx_vshuff (map W u) (map W v) rt = (map W (fst (hvx_vshuff u v rt)), map W (snd (hvx_vshuff u v rt))).
Proof.
  intros W u v rt Hu Hv. unfold hvx_vshuff, hvx_vshuff_offsets.
  assert (Hok : forall off, In off [1; 2; 4; 8; 16; 32; 64] -> 0 < off /\ idx_ok off = true).
  { intros off Hin. simpl in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; (split; [ lia | vm_compute; reflexivity ]). }
  assert (Hinv : forall (offs : list Z) (a b : list Z), (forall off, In off offs -> 0 < off /\ idx_ok off = true) -> Zlength a = 128 -> Zlength b = 128 ->
    fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) offs (map W a, map W b) =
    (map W (fst (fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) offs (a, b))),
     map W (snd (fold_left (fun p off => if Z.land rt off =? 0 then p else hvx_vshuff_stage off p) offs (a, b))))).
  { induction offs as [|off offs IH]; intros a b Ho Ha Hb; simpl; [ reflexivity | ].
    destruct (Z.land rt off =? 0).
    - apply IH; [ intros o Hin; apply Ho; right; exact Hin | exact Ha | exact Hb ].
    - rewrite stage_nat by (try (apply Ho; left; reflexivity); auto).
      pose proof (Zlength_hvx_vshuff_stage off (a, b)) as [Ha' Hb'].
      destruct (hvx_vshuff_stage off (a, b)) as [a' b'] eqn:E. cbn [fst snd] in *.
      apply IH; [ intros o Hin; apply Ho; right; exact Hin | exact Ha' | exact Hb' ]. }
  apply Hinv; [ exact Hok | exact Hv | exact Hu ].
Qed.

Lemma Zlength_vshuff_fst : forall u v rt, Zlength u = 128 -> Zlength v = 128 -> Zlength (fst (hvx_vshuff u v rt)) = 128.
Proof. intros. apply Zlength_hvx_vshuff; assumption. Qed.
Lemma Zlength_vshuff_snd : forall u v rt, Zlength u = 128 -> Zlength v = 128 -> Zlength (snd (hvx_vshuff u v rt)) = 128.
Proof. intros. apply Zlength_hvx_vshuff; assumption. Qed.

Definition net_out' (v0 v1 v2 v3 v4 v5 v6 v7 : list Z) : list Z :=
  let l := net v0 v1 v2 v3 v4 v5 v6 v7 in
  nth 0 l [] ++ nth 2 l [] ++ nth 4 l [] ++ nth 6 l [] ++ nth 1 l [] ++ nth 3 l [] ++ nth 5 l [] ++ nth 7 l [].

Lemma net_nat : forall (W : Z -> Z) v0 v1 v2 v3 v4 v5 v6 v7,
  Zlength v0 = 128 -> Zlength v1 = 128 -> Zlength v2 = 128 -> Zlength v3 = 128 ->
  Zlength v4 = 128 -> Zlength v5 = 128 -> Zlength v6 = 128 -> Zlength v7 = 128 ->
  net (map W v0) (map W v1) (map W v2) (map W v3) (map W v4) (map W v5) (map W v6) (map W v7) =
  map (map W) (net v0 v1 v2 v3 v4 v5 v6 v7).
Proof.
  intros W v0 v1 v2 v3 v4 v5 v6 v7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold net, lo2, hi2. cbv zeta.
  repeat (rewrite vshuff_nat by (repeat first [ assumption | apply Zlength_vshuff_fst | apply Zlength_vshuff_snd ]); cbn [fst snd]).
  reflexivity.
Qed.

Definition tagv (r : Z) : list Z := hgen 128 (fun i => 128 * r + i).
Lemma Zlength_tagv : forall r, Zlength (tagv r) = 128.
Proof. intros. unfold tagv. apply Zlength_hgen. lia. Qed.

(* the network on index tags: output byte p comes from row (p mod 64)/8, byte 8*(p/64) + p mod 8 *)
Lemma net_tags :
  net_out' (tagv 0) (tagv 1) (tagv 2) (tagv 3) (tagv 4) (tagv 5) (tagv 6) (tagv 7) =
  hgen 1024 (fun p => 128 * ((p mod 64) / 8) + (8 * (p / 64) + p mod 8)).
Proof. vm_compute. reflexivity. Qed.

Theorem net_pack : forall (F : Z -> Z -> Z) v0 v1 v2 v3 v4 v5 v6 v7,
  Zlength v0 = 128 -> Zlength v1 = 128 -> Zlength v2 = 128 -> Zlength v3 = 128 ->
  Zlength v4 = 128 -> Zlength v5 = 128 -> Zlength v6 = 128 -> Zlength v7 = 128 ->
  (forall r i, 0 <= r < 8 -> 0 <= i < 128 -> F r i = Znth i (match r with 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7 end) 0) ->
  net_out' v0 v1 v2 v3 v4 v5 v6 v7 = hgen 1024 (fun p => F ((p mod 64) / 8) (8 * (p / 64) + p mod 8)).
Proof.
  intros F v0 v1 v2 v3 v4 v5 v6 v7 H0 H1 H2 H3 H4 H5 H6 H7 HF.
  set (W := fun t : Z => F (t / 128) (t mod 128)).
  assert (Hv : forall r (v : list Z), 0 <= r < 8 -> Zlength v = 128 -> (forall i, 0 <= i < 128 -> F r i = Znth i v 0) -> v = map W (tagv r)).
  { intros r v Hr Hl Hf. apply list_ext_Znth.
    - rewrite Zlength_map_Z, Zlength_tagv. exact Hl.
    - intros i Hi. rewrite Hl in Hi. rewrite Znth_map_W by (rewrite Zlength_tagv; lia).
      unfold tagv. rewrite Znth_hgen by lia. unfold W.
      replace ((128 * r + i) / 128) with r by (apply Z.div_unique with (r := i); lia).
      replace ((128 * r + i) mod 128) with i by (apply Z.mod_unique with (q := r); lia).
      symmetry. apply Hf. lia. }
  rewrite (Hv 0 v0), (Hv 1 v1), (Hv 2 v2), (Hv 3 v3), (Hv 4 v4), (Hv 5 v5), (Hv 6 v6), (Hv 7 v7).
  all: try (first [ assumption | lia | (intros i Hi; rewrite HF by lia; reflexivity) ]).
  assert (Hnat : net_out' (map W (tagv 0)) (map W (tagv 1)) (map W (tagv 2)) (map W (tagv 3)) (map W (tagv 4)) (map W (tagv 5)) (map W (tagv 6)) (map W (tagv 7))
    = map W (net_out' (tagv 0) (tagv 1) (tagv 2) (tagv 3) (tagv 4) (tagv 5) (tagv 6) (tagv 7))).
  { unfold net_out'. rewrite net_nat by apply Zlength_tagv.
    set (l := net (tagv 0) (tagv 1) (tagv 2) (tagv 3) (tagv 4) (tagv 5) (tagv 6) (tagv 7)).
    assert (Hn : forall i, nth i (map (map W) l) [] = map W (nth i l [])) by (intros i; apply (map_nth (map W) l [] i)).
    rewrite !Hn. rewrite !map_app. reflexivity. }
  rewrite Hnat, net_tags.
  symmetry. apply map_hgen with (f := fun p => 128 * ((p mod 64) / 8) + (8 * (p / 64) + p mod 8)); [ lia | ].
  intros p Hp. unfold W.
  assert (Hr : 0 <= (p mod 64) / 8 < 8) by (pose proof (Z.mod_pos_bound p 64 ltac:(lia)); split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (Hj : 0 <= 8 * (p / 64) + p mod 8 < 128).
  { pose proof (Z.mod_pos_bound p 8 ltac:(lia)). assert (0 <= p / 64 < 16) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]). lia. }
  replace ((128 * ((p mod 64) / 8) + (8 * (p / 64) + p mod 8)) / 128) with ((p mod 64) / 8) by (apply Z.div_unique with (r := 8 * (p / 64) + p mod 8); lia).
  replace ((128 * ((p mod 64) / 8) + (8 * (p / 64) + p mod 8)) mod 128) with (8 * (p / 64) + p mod 8) by (apply Z.mod_unique with (q := (p mod 64) / 8); lia).
  reflexivity.
Qed.
