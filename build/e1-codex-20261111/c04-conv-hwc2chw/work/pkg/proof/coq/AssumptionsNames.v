(* Resolve the short names printed by Coq's memory library. No new axioms. *)
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import Snaive_C_Rules64.
Locate sizeof_struct_type.
Locate sizeof_union_type.
Locate sizeof_enum_type.
Locate sizeof_alias_type.
