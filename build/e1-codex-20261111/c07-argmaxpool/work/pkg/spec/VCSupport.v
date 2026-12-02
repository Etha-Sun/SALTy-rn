From Coq Require Export ZArith Bool List Lia.
From SimpleC.SL Require Export Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export PoolEnv PoolFacts RvvStructs128.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with
 | |- _ |-- _ => idtac
 | |- _ \/ _ => left;vc_intros
 | |- forall _,_ => intro;vc_intros
 | _ => idtac end.
Ltac subst_scalar := repeat match goal with H : ?v = _ |- _ => is_var v;subst v end.
Ltac close_input_window restore := idtac "input-enter";
 lazymatch goal with |- context[row_window ?E ?pix ?row ?ch ?vl] =>
 idtac "pattern-hit"; lazymatch goal with HV : pool_valid E |- _ =>
 let HP:=fresh "Hpix" in assert(HP:0<=pix<env_pixels E)by lia;
 let HR:=fresh "Hrow" in assert(HR:0<=row<env_rows E)by lia;
 let HC:=fresh "Hch" in assert(HC:0<=ch)by lia;
 let HL:=fresh "Hvl" in assert(HL:0<=vl)by lia;
 let HB:=fresh "Hend" in assert(HB:ch+vl<=env_channels E)by lia;
 let HA:=fresh "Haddr" in let HI:=fresh "Hidx" in let HE:=fresh "Hlimit" in let HS:=fresh "Hsome" in
 destruct(pool_valid_row E pix row HV HP HR)as[HA[HI[HE HS]]];
 idtac "facts-built";subst_scalar; idtac "subst-done" restore;
 lazymatch restore with
 | false => idtac "read-branch";eapply derivable1_trans;[exact(env_window_read E pix row ch vl HV HP HR HC HL HB)|]
 | true => eapply derivable1_trans;[exact(env_window_restore E pix row ch vl HV HP HR HC HL HB)|]
 end; idtac "trans-done";
 entailer!;idtac "entailer-done";try lia
 end end.
Ltac close_table_window restore :=
 lazymatch goal with |- context[row_ptr ?E ?pix ?row] =>
 lazymatch goal with HV : pool_valid E |- _ =>
 let HP:=fresh "Hpix" in assert(HP:0<=pix<env_pixels E)by lia;
 let HR:=fresh "Hrow" in assert(HR:0<=row<env_rows E)by lia;
 let HA:=fresh "Haddr" in let HI:=fresh "Hidx" in let HE:=fresh "Hlimit" in
 destruct(pool_valid_table E pix HV HP)as[HA[HI HE]];
 subst_scalar;
 lazymatch restore with
 | false => eapply derivable1_trans;[exact(env_table_read E pix row HV HP HR)|]
 | true => eapply derivable1_trans;[exact(env_table_restore E pix row HV HP HR)|]
 end; idtac "trans-done";
 entailer!;idtac "entailer-done";try lia
 end end.
