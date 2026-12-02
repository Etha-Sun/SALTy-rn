(* Lane-level core of xnn_x8_lut_ukernel__avx2_u128: 16-stage pshufb/xor chain computes T[x]. *)
Require Import ZArith List Lia Bool.
Require Import Coq.btauto.Btauto.
Import ListNotations.
Open Scope Z_scope.

Definition u8 (x : Z) : Z := x mod 256.
Definition s8 (x : Z) : Z := if x >=? 128 then x - 256 else x.

(* _mm_shuffle_epi8 on one lane: index byte i selects t[i&15], bit 7 set gives 0 *)
Definition pshufb_byte (t : Z -> Z) (i : Z) : Z :=
  if i >=? 128 then 0 else t (i mod 16).
(* _mm_sub_epi8 / _mm_subs_epi8 on one lane (unsigned bytes as 0..255) *)
Definition sub8 (a b : Z) : Z := u8 (a - b).
Definition subs8 (a b : Z) : Z := u8 (Z.max (-128) (Z.min 127 (s8 a - s8 b))).

(* vtab T k lo: lane lo of vtable_k (the 16-byte pattern broadcast to both halves) *)
Definition vt (T : Z -> Z) (h lo : Z) : Z := T (16 * h + lo).
Definition vtab (T : Z -> Z) (k lo : Z) : Z :=
  match k with
  | 0 => vt T 0 lo
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => Z.lxor (vt T (k-1) lo) (vt T k lo)
  | _ => Z.lxor (Z.lxor (vt T (k-1) lo) (vt T k lo)) (match k - 8 with
            | 0 => vt T 0 lo
            | j => Z.lxor (vt T (j-1) lo) (vt T j lo) end)
  end.

Fixpoint stages (T : Z -> Z) (n : nat) (k x acc : Z) : Z :=
  match n with
  | O => acc
  | S n' =>
      let x' := if k <=? 8 then sub8 x 16 else subs8 x 16 in
      stages T n' (k + 1) x' (Z.lxor acc (pshufb_byte (vtab T k) x'))
  end.

Definition avx2_lane (T : Z -> Z) (x : Z) : Z :=
  stages T 15%nat 1 x (pshufb_byte (vtab T 0) x).

Ltac close_xor :=
  apply Z.bits_inj'; intros ?b ?Hb; rewrite ?Z.lxor_spec; rewrite ?Z.bits_0; btauto.

Lemma avx2_lane_correct_nat : forall T (n : nat), (n < 256)%nat ->
  avx2_lane T (Z.of_nat n) = T (Z.of_nat n).
Proof.
  intros T n Hn.
  do 256 (destruct n as [|n]; [ unfold avx2_lane; cbv -[Z.lxor]; close_xor | ]).
  lia.
Qed.

Theorem avx2_lane_correct : forall T x, 0 <= x < 256 -> avx2_lane T x = T x.
Proof.
  intros T x Hx.
  replace x with (Z.of_nat (Z.to_nat x)) by lia.
  apply avx2_lane_correct_nat. lia.
Qed.
