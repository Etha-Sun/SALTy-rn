(* struct predicate of the local register vfill (RVV m8, VLEN 512): the register is a struct with one array field s of 128 unsigned lanes *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvuint32m8_t (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "vuint32m8_t" ->ₛ "s") 128.
(* lanes of one LMUL-8 register of 32-bit elements: the VLANES of spec.c / proof/bridge/bridge.c *)
Definition VLANES : Z := 128.
