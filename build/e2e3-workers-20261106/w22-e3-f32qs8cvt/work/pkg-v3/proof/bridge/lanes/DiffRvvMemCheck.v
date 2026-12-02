(* Faithfulness evidence (NOT proof of the instructions) for the memory / vsetvl contracts of the RVV QCP model:
   vle32_list and vse8_list (RvvLists.v) agree with the real __riscv_vle32_v_f32m2 / __riscv_vse8_v_i8mf2 under qemu at
   VLEN 128/256/512 (sources end exactly at an inaccessible page; stores: lanes beyond vl keep a sentinel / destination ends
   at an inaccessible page), on random words incl. NaN payloads, +-0, denormals.  vsetvl: every observed (N, avl, vl) satisfies
   vsetvl_rel (the three-section RVV 1.0 relation of Vsetvl.v, N = VLMAX lanes); qemu is one deterministic refinement of
   that relation, which is all a test can show. *)
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase RvvLanes RvvLists Vsetvl DiffRvvMemData.
Local Open Scope Z_scope.

Definition leqb (x y : list Z) : bool := if list_eq_dec Z.eq_dec x y then true else false.

Definition vsetvl_relb (n a v : Z) : bool :=
  orb (andb (a <=? n) (v =? a))
      (orb (andb (andb (n <? a) (a <? 2 * n)) (andb (a <=? 2 * v) (v <=? n)))
           (andb (2 * n <=? a) (v =? n))).

Lemma vsetvl_relb_sound : forall n a v, vsetvl_relb n a v = true -> vsetvl_rel n a v.
Proof.
  intros n a v H. unfold vsetvl_relb in H.
  repeat rewrite ?orb_true_iff, ?andb_true_iff, ?Z.leb_le, ?Z.ltb_lt, ?Z.eqb_eq in H.
  unfold vsetvl_rel. lia.
Qed.

Lemma lok_vsetvl : forallb (fun t => let '(n, a, v) := t in vsetvl_relb n a v) ldata_vsetvl = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lok_vsetvl_rel : Forall (fun t => let '(n, a, v) := t in vsetvl_rel n a v) ldata_vsetvl.
Proof.
  apply Forall_forall. intros [[n a] v] Hin.
  apply vsetvl_relb_sound.
  pose proof lok_vsetvl as H. rewrite forallb_forall in H. exact (H _ Hin).
Qed.

Definition lchk_vle32 (t : list Z * list Z) : bool :=
  let '(src, r) := t in leqb (vle32_list (Z.of_nat (length src)) (map of32 src)) r.
Lemma lok_vle32 : forallb lchk_vle32 ldata_vle32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_vse8 (t : list Z * list Z) : bool :=
  let '(reg, buf) := t in leqb (vse8_list (Z.of_nat (length reg)) reg ++ repeat (-34) 4) buf.
Lemma lok_vse8 : forallb lchk_vse8 ldata_vse8 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_vse8g (t : list Z * list Z) : bool :=
  let '(reg, buf) := t in leqb (vse8_list (Z.of_nat (length reg)) reg) buf.
Lemma lok_vse8g : forallb lchk_vse8g ldata_vse8g = true.
Proof. vm_compute. reflexivity. Qed.
