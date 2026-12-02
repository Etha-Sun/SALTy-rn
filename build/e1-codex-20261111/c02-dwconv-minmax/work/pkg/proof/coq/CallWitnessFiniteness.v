From Coq Require Import ZArith List.
From Dwconv Require Export CallWitnessData.
Lemma cw_data_finite : Forall(fun cell=>fp32_isFinite(snd cell))cw_F.
Proof.
 unfold cw_F,cw_params,cw_values,cw_bits.
 repeat(constructor;[reflexivity|]);constructor.
Qed.
Print Assumptions cw_data_finite.
