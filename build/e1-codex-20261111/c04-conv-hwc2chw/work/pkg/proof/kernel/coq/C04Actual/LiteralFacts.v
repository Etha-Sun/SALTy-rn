(* Literal-zero proof reused from the historical conv proof package. *)
From Coq Require Import Reals Lra.
From SimpleC.SL Require Import FloatLib.
Lemma literal_zero : fp32_of_real (0.0%R)=fp32_zero.
Proof.
 replace (0.0%R) with (0%R) by (unfold Q2R; simpl; ring).
 unfold fp32_of_real,rounded32.
 rewrite Generic_fmt.round_0 by apply BinarySingleNaN.valid_rnd_round_mode.
 rewrite Generic_fmt.scaled_mantissa_0,Raux.Ztrunc_IZR.
 rewrite Raux.Rlt_bool_false by lra; reflexivity.
Qed.
Print Assumptions literal_zero.
