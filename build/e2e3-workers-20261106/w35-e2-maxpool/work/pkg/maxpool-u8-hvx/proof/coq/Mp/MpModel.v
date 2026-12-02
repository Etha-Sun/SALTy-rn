(* MpModel: the functional model of the 9p max-pooling kernels (s8 and u8 variants, all ISAs).

   Everything is stated over Z-valued bytes.  `sg` selects the variant: sg = 1 signed bytes (s8), otherwise unsigned (u8);
   `nv sg x` normalises a stored byte into the value range of the variant.

   Geometry (all in bytes = elements, since the data are bytes):
     T      the pointer table (addresses as Z)         F  the source array (bytes), base address fb
     K      kernel_elements                            C  channels
     ioff   input_offset                               istride  input_pixel_stride
     step   input_increment / (size of a pointer)            oinc output_increment
   Pixel p of the table starts at entry p*step; the pointer of slot j of pass t is entry 9*t+j of the pixel if that
   entry exists (9*t+j < K), else the first entry of the pass (9*t): this is the `j < kernel_elements ? *i++ : i0`
   pattern of the kernels (pass 0) and the `j < k` pattern of the later passes (k = K - 9*t). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition mp_u8 (z : Z) : Z := z mod 256.
Definition mp_s8 (z : Z) : Z := let m := z mod 256 in if m <? 128 then m else m - 256.
Definition mp_nv (sg : Z) (z : Z) : Z := if sg =? 1 then mp_s8 z else mp_u8 z.

Definition mp_gen (n : Z) (f : Z -> Z) : list Z := map f (Zseq 0 (Z.to_nat n)).

(* entries consumed per pixel: Kn = max(K,1) *)
Definition mp_kn (K : Z) : Z := Z.max K 1.
(* number of passes after the first one *)
Definition mp_nx (K : Z) : Z := Z.max 0 ((K - 1) / 9).
(* entry (within the pixel) used by slot j of pass t *)
Definition mp_ent (K t j : Z) : Z := if 9 * t + j <? K then 9 * t + j else 9 * t.
(* cursor (entries consumed in the pixel) after slot j of pass t has been read *)
Definition mp_cur (K t j : Z) : Z := Z.max 1 (Z.min K (9 * t + j + 1)).

(* address of the row of entry e of pixel p (without the channel offset) *)
Definition mp_addr (T : list Z) (ioff istride step p e : Z) : Z :=
  Znth (p * step + e) T 0 + ioff + p * istride.
Definition mp_byte (sg : Z) (F : list Z) (fb a : Z) : Z := mp_nv sg (Znth (a - fb) F 0).

Definition mp_slot (sg : Z) (T F : list Z) (fb K ioff istride step p t j ch : Z) : Z :=
  mp_byte sg F fb (mp_addr T ioff istride step p (mp_ent K t j) + ch).

(* the fixed max tree of the kernels *)
Definition mp_tree (v : Z -> Z) : Z :=
  Z.max (Z.max (Z.max (v 2) (v 3)) (Z.max (v 4) (v 5)))
        (Z.max (Z.max (Z.max (v 0) (v 1)) (v 8)) (Z.max (v 6) (v 7))).

Definition mp_acc0 (sg : Z) (T F : list Z) (fb K ioff istride step lo hi p ch : Z) : Z :=
  Z.min (Z.max (mp_tree (fun j => mp_slot sg T F fb K ioff istride step p 0 j ch)) lo) hi.
Definition mp_accn (sg : Z) (T F : list Z) (fb K ioff istride step hi p t ch prev : Z) : Z :=
  Z.min (Z.max prev (mp_tree (fun j => mp_slot sg T F fb K ioff istride step p t j ch))) hi.

(* value of channel ch of pixel p after passes 0..n *)
Fixpoint mp_acc (sg : Z) (T F : list Z) (fb K ioff istride step lo hi p ch : Z) (n : nat) : Z :=
  match n with
  | O => mp_acc0 sg T F fb K ioff istride step lo hi p ch
  | S m => mp_accn sg T F fb K ioff istride step hi p (Z.of_nat n) ch (mp_acc sg T F fb K ioff istride step lo hi p ch m)
  end.
Definition mp_accz (sg : Z) (T F : list Z) (fb K ioff istride step lo hi p ch t : Z) : Z :=
  mp_acc sg T F fb K ioff istride step lo hi p ch (Z.to_nat t).
Definition mp_pix (sg : Z) (T F : list Z) (fb K ioff istride step lo hi p ch : Z) : Z :=
  mp_accz sg T F fb K ioff istride step lo hi p ch (mp_nx K).
Definition mp_row (sg : Z) (T F : list Z) (fb K ioff istride step lo hi C p : Z) : list Z :=
  mp_gen C (fun ch => mp_pix sg T F fb K ioff istride step lo hi p ch).

(* writing a row into the output array *)
Definition mp_write (A : list Z) (off : Z) (R : list Z) : list Z :=
  sublist 0 off A ++ R ++ sublist (off + Zlength R) (Zlength A) A.

(* output array after the first n pixels *)
Fixpoint mp_run (sg : Z) (T F : list Z) (fb K ioff istride step oinc lo hi C : Z) (Out : list Z) (n : nat) : list Z :=
  match n with
  | O => Out
  | S m => mp_write (mp_run sg T F fb K ioff istride step oinc lo hi C Out m) (Z.of_nat m * oinc)
             (mp_row sg T F fb K ioff istride step lo hi C (Z.of_nat m))
  end.
Definition mp_runz (sg : Z) (T F : list Z) (fb K ioff istride step oinc lo hi C : Z) (Out : list Z) (p : Z) : list Z :=
  mp_run sg T F fb K ioff istride step oinc lo hi C Out (Z.to_nat p).

(* output array inside pixel p: after the passes < t are complete and the first c0 channels of pass t are done *)
Definition mp_base (sg : Z) (T F : list Z) (fb K ioff istride step oinc lo hi C : Z) (Out : list Z) (p t : Z) : list Z :=
  if t =? 0 then mp_runz sg T F fb K ioff istride step oinc lo hi C Out p
  else mp_write (mp_runz sg T F fb K ioff istride step oinc lo hi C Out p) (p * oinc)
         (mp_gen C (fun ch => mp_accz sg T F fb K ioff istride step lo hi p ch (t - 1))).
Definition mp_state (sg : Z) (T F : list Z) (fb K ioff istride step oinc lo hi C : Z) (Out : list Z) (p t c0 : Z) : list Z :=
  mp_write (mp_base sg T F fb K ioff istride step oinc lo hi C Out p t) (p * oinc)
    (mp_gen c0 (fun ch => mp_accz sg T F fb K ioff istride step lo hi p ch t)).

(* the geometry the kernels need (the same for every ISA; w is the extra readable slack after each row window) *)
Definition mp_rows_ok (T F : list Z) (fb K ioff istride step C w P : Z) : Prop :=
  forall p e, 0 <= p < P -> 0 <= e < mp_kn K ->
    fb <= mp_addr T ioff istride step p e /\ mp_addr T ioff istride step p e + C + w <= fb + Zlength F.
