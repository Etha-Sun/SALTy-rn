(* Final lane-level theorem: on the init image of xnn_init_qs8_add_minmax_scalar_params and int8 inputs,
   the NEON ld64-u32 kernel model and the AVX2 mul32-ld64-u16 kernel model write the same bytes. *)
Require Import ZArith List Lia.
Require Import LaneBase.
Require ElemBridge AvxBlocks AvxBlocks16 AvxRun NeonBlocks NeonRun.
Import ListNotations.
Open Scope Z_scope.

Definition round8n (n : nat) : nat := ((n + 7) / 8 * 8)%nat.

Definition good_params (p : ElemBridge.params) : Prop :=
  ElemBridge.init_image p /\ -128 <= ElemBridge.p_omin p <= 127 /\ -128 <= ElemBridge.p_omax p <= 127 /\
  -(2^15) <= ElemBridge.p_ozp p < 2^15.

Lemma map2_ext_i8 : forall (f g : Z -> Z -> Z) l m,
  (forall x y, AvxBlocks.i8 x -> AvxBlocks.i8 y -> f x y = g x y) ->
  Forall AvxBlocks.i8 l -> Forall AvxBlocks.i8 m -> map2 f l m = map2 g l m.
Proof.
  intros f g l. induction l as [|x l IH]; intros m H Fl Fm; [reflexivity|].
  destruct m as [|y m]; [reflexivity|].
  inversion Fl; subst. inversion Fm; subst. simpl. rewrite (H x y) by assumption.
  rewrite (IH m) by assumption. reflexivity.
Qed.

Lemma Forall_firstn_le : forall (P : Z -> Prop) (l : list Z) n m, (n <= m)%nat ->
  Forall P (firstn m l) -> Forall P (firstn n l).
Proof.
  intros P l n m H F.
  assert (E : firstn n l = firstn n (firstn m l)).
  { rewrite firstn_firstn. replace (Nat.min n m) with n by lia. reflexivity. }
  rewrite E. apply AvxBlocks16.Forall_firstn. exact F.
Qed.

Theorem neon_avx_run_eq : forall n p a b,
  good_params p ->
  (round8n n <= length a)%nat -> (round8n n <= length b)%nat ->
  Forall AvxBlocks.i8 (firstn (round8n n) a) -> Forall AvxBlocks.i8 (firstn (round8n n) b) ->
  NeonRun.neon_run p n n a b = AvxRun.avx_run p n n a b.
Proof.
  intros n p a b (Hi & Hmin & Hmax & Hz) Ha Hb Fa Fb.
  assert (Hs : 12 <= ElemBridge.p_shift p <= 30) by (destruct Hi as (H & _); exact H).
  assert (Hap : AvxBlocks.avx_params_ok p) by (unfold AvxBlocks.avx_params_ok, AvxBlocks.i8; repeat split; lia).
  assert (Hnp : NeonBlocks.neon_params_ok p) by exact (conj Hi (conj Hmin (conj Hmax Hz))).
  assert (Hle : (n <= round8n n)%nat).
  { pose proof (Nat.div_mod_eq (n + 7) 8) as E. pose proof (Nat.mod_upper_bound (n + 7) 8 ltac:(discriminate)) as U.
    unfold round8n. set (q := ((n + 7) / 8)%nat) in *. set (r := ((n + 7) mod 8)%nat) in *. clearbody q r. lia. }
  assert (Fa' : Forall AvxBlocks.i8 (firstn n a)) by (eapply Forall_firstn_le; [exact Hle | exact Fa]).
  assert (Fb' : Forall AvxBlocks.i8 (firstn n b)) by (eapply Forall_firstn_le; [exact Hle | exact Fb]).
  rewrite NeonRun.neon_run_lanes by (first [lia | unfold NeonRun.nround8, round8n in *; assumption]).
  rewrite AvxRun.avx_run_lanes by (first [lia | assumption | unfold AvxRun.round8, round8n in *; assumption]).
  rewrite <- !AvxRun.map2_firstn.
  apply map2_ext_i8; [|exact Fa'|exact Fb'].
  intros x y Hx Hy.
  destruct Hap as (A1 & A2 & A3 & A4).
  rewrite (AvxBlocks.avx_lane_ok p x y A1 A2 A3 A4).
  rewrite (NeonBlocks.neon_lane_ok p x y Hnp) by (first [exact Hx | exact Hy]).
  apply ElemBridge.neon_avx_elem_eq; [exact Hi | exact Hx | exact Hy].
Qed.

Print Assumptions neon_avx_run_eq.
