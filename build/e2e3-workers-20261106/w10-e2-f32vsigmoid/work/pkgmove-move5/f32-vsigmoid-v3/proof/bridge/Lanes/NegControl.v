(* Negative controls: deliberately wrong models must FAIL the difftest data (so DiffCheck is not vacuous). *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase AvxLanes RvvLanes DiffData DiffCheck.
Local Open Scope Z_scope.

Lemma neg_sub_swapped : forallb (fun t => let '(a, b, c, r) := t in ok_arith (avx_sub_ps (of32 b) (of32 a)) r) data_sub_ps = false.
Proof. vm_compute. reflexivity. Qed.
Lemma neg_blend_swapped : forallb (fun t => let '(a, b, c, r) := t in Z.eqb (bits32 (avx_blendv_ps (of32 b) (of32 a) (of32 c))) r) data_blendv_ps = false.
Proof. vm_compute. reflexivity. Qed.
Lemma neg_rsub_as_sub : forallb (fun t => let '(a, b, c, r) := t in ok_arith (rvv_vfsub_vf (of32 a) (of32 b)) r) data_vfrsub_vf = false.
Proof. vm_compute. reflexivity. Qed.
Lemma neg_mslt_unsigned : forallb (fun t => let '(a, b, c, r) := t in Z.eqb (if Z.ltb a b then 1 else 0) r) data_vmslt_vx = false.
Proof. vm_compute. reflexivity. Qed.
Lemma neg_cmp_le : forallb (fun t => let '(a, b, c, r) := t in Z.eqb (bits32 (match fp32_compare (of32 a) (of32 b) with Some Datatypes.Gt => of32 0 | _ => of32 4294967295 end)) r) data_cmp_lt_os = false.
Proof. vm_compute. reflexivity. Qed.
