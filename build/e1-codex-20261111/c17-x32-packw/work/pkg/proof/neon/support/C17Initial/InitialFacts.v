From Coq Require Import ZArith List.
From X32Packw Require Import MainModel.
Local Open Scope Z_scope.
Definition c17_initial_params (G:PWCall)
 (g nc kc nr kr sr extra weights bias output:Z):Prop :=
 g=pw_groups G /\ nc=pw_channels G /\ kc=pw_depth G /\
 nr=2 /\ kr=1 /\ sr=1 /\ extra=pw_extra_bytes G /\
 weights=pw_weights G /\ bias=pw_bias G /\ output=pw_output_base G.
Lemma c17_initial_params_intro : forall G g nc kc nr kr sr extra weights bias output,
 g=pw_groups G -> nc=pw_channels G -> kc=pw_depth G ->
 nr=2 -> kr=1 -> sr=1 -> extra=pw_extra_bytes G ->
 weights=pw_weights G -> bias=pw_bias G -> output=pw_output_base G ->
 c17_initial_params G g nc kc nr kr sr extra weights bias output.
Proof. intros;unfold c17_initial_params;repeat split;assumption. Qed.
Print Assumptions c17_initial_params_intro.
