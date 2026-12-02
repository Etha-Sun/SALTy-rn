From Coq Require Import List ZArith.
From NeonLib Require Export NeonLib.
Definition c17_nones (n:Z):list(option Z) := repeat None (Z.to_nat n).
From X32Packw Require Export MainModel.
Definition c17_bias_window (F:PWMap) (p n:Z):Prop := p<>0%Z -> pw_window F p n.
