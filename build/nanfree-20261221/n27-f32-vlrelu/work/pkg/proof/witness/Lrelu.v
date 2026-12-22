(* Non-emptiness witnesses of the lrelu contracts: shared concrete memory layout.
   The slope cell (the QCP-opaque address params->scalar.slope, replaced by the variable ps = 8) is 8..12 and holds a NaN
   (0x7fc00001), the input (n floats, all the negative quiet NaN 0xffc12345, so the multiplied branch is selected) is
   12..12+4n, every output region lies after the input and is undefined (Noninit).  There is no NaN-free hypothesis. *)
Import ListNotations.

Definition xnan : fp32 := of32 4290847557.  (* 0xffc12345 *)
Definition snan : fp32 := of32 2143289345.  (* 0x7fc00001 *)
Lemma witness_has_nan : isnan32 (bits32 xnan) = true /\ isnan32 (bits32 snan) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma fp_range : forall f, 0 <= bits_of_fp32 f <= 4294967295.
Proof.
  intros f. pose proof (bits_of_float_value_range f (bits_of_fp32 f) eq_refl) as H.
  replace Int.max_unsigned with 4294967295 in H by reflexivity. exact H.
Qed.
Lemma xnan_range : 0 <= bits_of_fp32 xnan <= 4294967295. Proof. apply fp_range. Qed.
Lemma snan_range : 0 <= bits_of_fp32 snan <= 4294967295. Proof. apply fp_range. Qed.

Lemma addr_big : addr_max_unsigned >= 100000.
Proof. vm_compute. discriminate. Qed.

Definition ZS (n : Z) : list fp32 := repeat xnan (Z.to_nat n).

Lemma zs_len : forall n, 0 <= n -> Zlength (ZS n) = n.
Proof. intros n H. unfold ZS. rewrite Zlength_correct, repeat_length. apply Z2Nat.id; exact H. Qed.

Lemma zs_forall : forall n, Forall (fun f => 0 <= bits_of_fp32 f <= 4294967295) (ZS n).
Proof.
  intro n. unfold ZS. apply Forall_forall. intros f Hf. apply repeat_spec in Hf. subst f. exact xnan_range.
Qed.

Definition M0 (n : Z) : Z -> mem_var :=
  fun p => if Z.ltb p 12 then mem_of [snan] 8 p else if Z.ltb p (12 + 4 * n) then mem_of (ZS n) 12 p else Noninit.

Lemma slope_ok : forall n, store_float 8 snan (stt (M0 n) 8 12).
Proof.
  intro n.
  assert (Hc : cells (mem_of [snan] 8) 8 [snan]).
  { apply mem_of_cells; [lia | reflexivity | | ].
    - cbn [Zlength Zlength_aux]. vm_compute. discriminate.
    - constructor; [ exact snan_range | constructor ]. }
  assert (Hc2 : cells (M0 n) 8 [snan]).
  { eapply cells_range; [ | exact Hc]. intros p Hp. cbn [Zlength Zlength_aux] in Hp.
    unfold M0. assert (Z.ltb p 12 = true) by (apply Z.ltb_lt; lia). rewrite H. reflexivity. }
  destruct Hc2 as [Hcell _].
  apply store_float_cell; [lia | exact Hcell].
Qed.

Lemma input_ok : forall n q, 0 <= n -> n <= 1000 -> q = 12 + 4 * n -> FloatArray.full 12 n (ZS n) (stt (M0 n) 12 q).
Proof.
  intros n q Hn Hn2 Hq. pose proof addr_big.
  eapply float_full; [ symmetry; apply zs_len; exact Hn | exact Hq | lia | reflexivity | lia | apply zs_forall | ].
  intros p Hp. unfold M0.
  assert (E1 : Z.ltb p 12 = false) by (apply Z.ltb_ge; lia).
  assert (E2 : Z.ltb p (12 + 4 * n) = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2. reflexivity.
Qed.

Lemma output_ok : forall n x len q, 0 <= n -> 0 <= len -> 12 + 4 * n <= x -> x mod 4 = 0 -> x + 4 * len <= 1000 -> q = x + 4 * len ->
  FloatArray.undef_full x len (stt (M0 n) x q).
Proof.
  intros n x len q Hn Hl Hx Hm Hmax Hq. pose proof addr_big.
  eapply undef_full_of; [ exact Hl | exact Hq | lia | exact Hm | lia | ].
  intros p Hp. unfold M0.
  assert (E1 : Z.ltb p 12 = false) by (apply Z.ltb_ge; lia).
  assert (E2 : Z.ltb p (12 + 4 * n) = false) by (apply Z.ltb_ge; lia).
  rewrite E1, E2. reflexivity.
Qed.
