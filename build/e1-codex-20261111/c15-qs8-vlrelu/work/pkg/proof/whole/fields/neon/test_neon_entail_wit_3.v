From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_neon_entail_wit_3 : test_neon_entail_wit_3.
Proof. unfold test_neon_entail_wit_3. intros. char_width.
 assert(Hc:batch=0\/batch=1\/batch=2\/batch=3\/batch=4\/batch=5\/batch=6\/batch=7)by lia.
 destruct Hc as[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|Hc]]]]]]];subst batch.
 all: let rec pick := lazymatch goal with
 | |- _ |-- _ || _ => first[rewrite <- derivable1_orp_intros1;pick|rewrite <- derivable1_orp_intros2;pick]
 | _ => solve[direct_cancel2]
 end in pick. Qed.
Print Assumptions proof_of_test_neon_entail_wit_3.
