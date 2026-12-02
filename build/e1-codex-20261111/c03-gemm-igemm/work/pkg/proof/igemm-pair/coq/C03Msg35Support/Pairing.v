From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import Observations GemmModel.
Local Open Scope Z_scope.
Definition values_agree (n:Z) (X Y:list fp32) : Prop :=
 Zlength X=n /\Zlength Y=n /\forall j,0<=j<n ->same_value(Znth j X (of32 0))(Znth j Y(of32 0)).
Lemma row_values_agree n k A W L R lo hi:
 rows_ok 1 n k A W L lo hi ->rows_ok 1 n k A W R lo hi ->
 values_agree n (Znth 0 L (@nil fp32))(Znth 0 R (@nil fp32)).
Proof.
 intros HL HR;unfold values_agree.
 pose proof(rows_agree 1 n k A W L R lo hi HL HR 0)as HA.
 destruct HL as[_ HL];destruct HR as[_ HR].
 specialize(HL 0 ltac:(lia));specialize(HR 0 ltac:(lia)).
 split;[exact(proj1 HL)|split;[exact(proj1 HR)|intros;apply HA;lia]].
Qed.
Definition comparator_success (r:Z) : Prop := r=1.
Lemma comparator_success_exact r : comparator_success r <-> r=1.
Proof. reflexivity. Qed.
Lemma nan_not_eq_self x : fp32_isNaN x ->~fp32_eq x x.
Proof.
 intros HN HE;unfold fp32_eq,fp32_compare in HE.
 rewrite C03Bridge.RepairBridge.bcompare_self in HE.
 unfold fp32_isNaN in HN;rewrite HN in HE;discriminate.
Qed.
Lemma agree_no_false_branch_left x y:
 same_value x y ->fp32_ne x y ->fp32_eq x x ->False.
Proof.
 intros [HE|[HX HY]] HNE HXX;[exact(HNE HE)|exact(nan_not_eq_self x HX HXX)].
Qed.
Lemma agree_no_false_branch_right x y:
 same_value x y ->fp32_ne x y ->fp32_eq y y ->False.
Proof.
 intros [HE|[HX HY]] HNE HYY;[exact(HNE HE)|exact(nan_not_eq_self y HY HYY)].
Qed.
