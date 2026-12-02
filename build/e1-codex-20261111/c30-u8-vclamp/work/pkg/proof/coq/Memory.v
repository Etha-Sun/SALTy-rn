From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C30 Require Import Spec.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma c30_output_extend : forall p k n lo hi (X : list Z),
 0<=k -> 0<=n ->
 UCharArray.full p k (c30_prefix lo hi k X) **
 UCharArray.full (p+k) n (vgen n (fun j => c30_clamp lo hi (Znth (j+k) X 0)))
 |-- UCharArray.full p (k+n) (c30_prefix lo hi (k+n) X).
Proof.
 intros p k n lo hi X Hk Hn. pose proof (UCharArray.full_merge_to_full p k (k+n)
  (c30_prefix lo hi k X) (vgen n (fun j=>c30_clamp lo hi (Znth (j+k) X 0))) ltac:(lia)) as Hm.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hm.
 replace (k+n-k) with n in Hm by lia.
 replace (p+k*1) with (p+k) in Hm by lia.
 rewrite c30_prefix_append in Hm by lia;exact Hm.
Qed.
Lemma c30_output_extend_at : forall p q k n lo hi (X : list Z) (G : Z -> Z),
 0<=k -> 0<=n -> q=p+k ->
 (forall j, 0<=j<n -> G j = c30_clamp lo hi (Znth (j+k) X 0)) ->
 UCharArray.full p k (c30_prefix lo hi k X) ** UCharArray.full q n (vgen n G)
 |-- UCharArray.full p (k+n) (c30_prefix lo hi (k+n) X).
Proof.
 intros p q k n lo hi X G Hk Hn Hq HG. subst q.
 assert(E: vgen n G=vgen n (fun j=>c30_clamp lo hi (Znth (j+k) X 0))).
 { apply(proj2(list_eq_ext _ _ 0));split.
   - rewrite !Zlength_vgen by lia;reflexivity.
   - intros j HJ;rewrite Zlength_vgen in HJ by lia;rewrite !Znth_vgen by lia;apply HG;lia. }
 rewrite E. apply c30_output_extend;lia.
Qed.
