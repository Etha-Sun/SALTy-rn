(* Cross-check W06 (RVV side) against the unified library.  Package functions: vsetvl_rel, lut_list (LutSpec.v). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From XCC Require Import XCHelp.
Require LutSpec.LutSpec.
Local Open Scope Z_scope.

(* vsetvl_rel: identical text, so equivalent (the library's contract uses the vf-parameterised form; see vsetvl_rel_of_vsl) *)
Lemma xc_W06rvv_vsetvl_rel : forall N avl vl,
  LutSpec.LutSpec.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. unfold LutSpec.LutSpec.vsetvl_rel, vsetvl_rel. tauto. Qed.

(* lut_list on the first vl index lanes = the library gather (contract: app(lut_list(TB, sublist(0, vl, X)), T)) *)
Lemma xc_W06rvv_lut_list : forall TB X vl,
  0 <= vl <= Zlength X ->
  LutSpec.LutSpec.lut_list TB (sublist 0 vl X) = rv_vluxei8_list vl TB X.
Proof.
  intros TB X vl H. apply list_ext.
  - unfold LutSpec.LutSpec.lut_list. rewrite Zlength_map_Z, Zlength_sublist0_Z by lia.
    rewrite Zlength_vluxei8 by lia. reflexivity.
  - intros i Hi. unfold LutSpec.LutSpec.lut_list in Hi |- *.
    rewrite Zlength_map_Z in Hi. rewrite Zlength_sublist0_Z in Hi by lia.
    rewrite (Znth_map_Z (fun x => Znth x TB 0) (sublist 0 vl X) i 0 0)
      by (rewrite Zlength_sublist0_Z by lia; lia).
    unfold rv_vluxei8_list. rewrite Znth_vgen by lia. rewrite Znth_sublist0_Z by lia. reflexivity.
Qed.

(* shape lemmas for the u8m8 load/store contracts of W06 (contracts/rvv.h):
   load  Ensure app(sublist(0, vl, L), T)   vs library rv_vle_u8_list vl L (shape (B) with a0 == base)
   store Ensure full(a0, vl, sublist(0, vl, V))  vs library rv_vse_u8_list vl V (exact-vl undef form) *)
Lemma xc_W06rvv_vle8_shape : forall L vl, 0 <= vl <= Zlength L -> sublist 0 vl L = rv_vle_u8_list vl L.
Proof.
  intros L vl H. apply list_ext.
  - rewrite Zlength_sublist0_Z by lia. unfold rv_vle_u8_list. rewrite Zlength_vgen by lia. reflexivity.
  - intros i Hi. rewrite Zlength_sublist0_Z in Hi by lia. unfold rv_vle_u8_list.
    rewrite Znth_vgen by lia. apply Znth_sublist0_Z; lia.
Qed.

Lemma xc_W06rvv_vse8_shape : forall V vl, 0 <= vl <= Zlength V -> sublist 0 vl V = rv_vse_u8_list vl V.
Proof.
  intros V vl H. unfold rv_vse_u8_list. apply xc_W06rvv_vle8_shape. exact H.
Qed.
