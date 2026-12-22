(* Shared RVV 1.0 lane model for f32 contracts (contract library, namespace RvvLib).
   A vector register is a struct with an unsigned-int array field `s` holding the 32-bit lane patterns.
   Every function here is checked against the real instruction by contracts/rvv/difftest (QEMU riscv64,
   VLEN 128/256/512).  Environment: frm = RNE.
     rvv_fmax a b  : vfmax.vv / one step of vfredmax: only-NaN operand ignored, both NaN -> canonical NaN
                     0x7fc00000, else the larger value with +0 > -0.
     vsetvl_rel    : RVV 1.0 section 6.3 three-segment relation (N = VLMAX of the chosen LMUL).
     vsl_ok N vf   : vf is a deterministic legal vsetvl function (vl depends only on AVL for fixed vtype). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From RmaxF32 Require Import LaneBase Core.
Local Open Scope Z_scope.

Definition canon_nan : Z := 2143289344.

Definition rvv_fmax (a b : Z) : Z :=
  if isnanb a then (if isnanb b then canon_nan else b)
  else if isnanb b then a
  else kmax a b.

Lemma rvv_fmax_nn : forall a b, isnanb a = false -> isnanb b = false -> rvv_fmax a b = kmax a b.
Proof. intros a b Ha Hb. unfold rvv_fmax. rewrite Ha, Hb. reflexivity. Qed.

(* vle32.v: the first vl lanes are the loaded values *)
Definition vle32_list (vl : Z) (L : list fp32) : list Z := vgen vl (fun j => bits32 (Znth j L fz)).

(* vfmax.vv, tail undisturbed: lanes < vl get rvv_fmax(M[j], Y[j]), the other lanes keep M[j] *)
Definition vfmax_tu_list (vl : Z) (M Y : list Z) : list Z :=
  vgen (Zlength M) (fun j => if j <? vl then rvv_fmax (Znth j M 0) (Znth j Y 0) else Znth j M 0).

(* vfredmax.vs: element 0 of the result = rvv_fmax folded over the scalar element and V[0..vl) *)
Definition vredmax_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rvv_fmax (sublist 0 vl V) init.

Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

Definition vsl_ok (N : Z) (vf : Z -> Z) : Prop := forall a, 0 < a -> vsetvl_rel N a (vf a).
Definition vsl_app (vf : Z -> Z) (a : Z) : Z := vf a.

Lemma vsetvl_rel_bounds : forall N avl vl, 0 < N -> 0 < avl -> vsetvl_rel N avl vl -> 1 <= vl /\ vl <= avl /\ vl <= N.
Proof. intros N avl vl HN Ha H. unfold vsetvl_rel in H. lia. Qed.

Lemma vsl_ok_bounds : forall N vf a, 0 < N -> vsl_ok N vf -> 0 < a -> 1 <= vf a /\ vf a <= a /\ vf a <= N.
Proof. intros N vf a HN Hv Ha. eapply vsetvl_rel_bounds; eauto. Qed.
