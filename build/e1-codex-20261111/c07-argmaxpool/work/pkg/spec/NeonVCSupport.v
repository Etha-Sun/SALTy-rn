From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonFrame NeonScan NeonPrefix AuxConversion TableCursor.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac neon_row_facts pix row :=
 lazymatch goal with HV:pool_valid ?E|-_=>
 let HP:=fresh "Hpix" in assert(HP:0<=pix<env_pixels E)by lia;
 let HR:=fresh "Hrow"in assert(HR:0<=row<env_rows E)by(first[apply a_row_valid;lia|lia]);
 let HA:=fresh "Hrowaddr"in let HI:=fresh "Hrowfirst"in let HE:=fresh "Hrowend"in let HS:=fresh "Hrowsome"in
 destruct(pool_valid_row E pix row HV HP HR)as[HA[HI[HE HS]]]
 end.
Ltac neon_all_row_facts pix rows :=
 lazymatch goal with HV:pool_valid ?E|-_=>
 let HP:=fresh "Hpix"in assert(HP:0<=pix<env_pixels E)by lia;
 let HA:=fresh "Houtaddr"in let HB:=fresh "Houtfirst"in let HC:=fresh "Houtend"in
 let HD:=fresh "Hidxaddr"in let HE:=fresh "Hidxfirst"in let HF:=fresh "Hidxend"in
 destruct(pool_valid_output E pix HV HP)as[HA[HB[HC[HD[HE HF]]]]];
 neon_row_facts pix (a_row E rows 0);neon_row_facts pix (a_row E rows 1);
 neon_row_facts pix (a_row E rows 2);neon_row_facts pix (a_row E rows 3);
 neon_row_facts pix (a_row E rows 4);neon_row_facts pix (a_row E rows 5);
 neon_row_facts pix (a_row E rows 6);neon_row_facts pix (a_row E rows 7);
 neon_row_facts pix (a_row E rows 8)
 end.
Ltac unfold_a_prev := unfold a_prev_ptr in *;repeat match goal with|-context[if ?b then _ else _]=>destruct b eqn:? end.
