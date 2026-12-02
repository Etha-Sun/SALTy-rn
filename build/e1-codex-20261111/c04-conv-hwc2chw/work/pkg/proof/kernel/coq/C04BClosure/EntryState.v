From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Tile Require Import GenericTileModel.
From C04Rvv Require Import BModel.
Local Open Scope Z_scope.
Definition b_state F O input zero weights output h n top cn hs cs start finish y done x lo hi :=
 hc_progress (b_pixels F input zero weights h n top cn (bits32 lo) (bits32 hi))
 O output hs cs cn start finish ((n+1)/2) y done x.
Lemma b_progress_state : forall F O input zero weights output h n top cn hs cs start finish y done x lo hi,
 b_progress F O (b_state F O input zero weights output h n top cn hs cs start finish y done x lo hi)
 input zero weights output h n top cn hs cs start finish y done x lo hi.
Proof. intros;reflexivity. Qed.
Lemma entry_state_elimination : forall F O input zero weights output h n top cn hs cs start finish y done x lo hi (P:OutState->Prop),
 (exists OC,b_progress F O OC input zero weights output h n top cn hs cs start finish y done x lo hi /\ P OC) <->
 P(b_state F O input zero weights output h n top cn hs cs start finish y done x lo hi).
Proof. intros;split;[intros[OC[HE HP]];unfold b_progress in HE;subst;exact HP|intro HP;eexists;split;[apply b_progress_state|exact HP]]. Qed.
Print Assumptions b_progress_state.
Print Assumptions entry_state_elimination.

From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Rvv Require Import ActiveFacts IndexFacts.
Definition b_index (vmax:Z) : list Z := ngen vmax (fun j=>u32(2*j-1)).
Lemma b_index_unique : forall vmax I,
 Zlength I=vmax ->initial_index vmax I ->I=b_index vmax.
Proof.
 intros vmax I HL HI;unfold b_index.
 rewrite <-(ngen_Znth_id I vmax HL).
 apply ngen_ext;intros j HJ;apply HI;exact HJ.
Qed.
Lemma b_index_initial : forall vmax,initial_index vmax (b_index vmax).
Proof. unfold initial_index,active_eq,b_index;intros vmax j HJ;exact (@NeonLib.NeonLib.Znth_ngen Z vmax (fun j=>u32(2*j-1)) j 0 HJ). Qed.
Print Assumptions b_index_unique.
Print Assumptions b_index_initial.
