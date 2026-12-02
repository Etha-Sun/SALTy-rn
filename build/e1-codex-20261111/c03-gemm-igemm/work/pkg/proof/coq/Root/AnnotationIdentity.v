From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Theorem empty_annotation_identity : TT && emp |-- TT && emp.
Proof. unfold derivable1; intros; assumption. Qed.
Set Printing All.
Print Assumptions empty_annotation_identity.
