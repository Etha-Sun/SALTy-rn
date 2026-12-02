(* Normalize polynomial expressions under a fixed integer modulus. *)
From Coq Require Import ZArith Lia Ring.
Local Open Scope Z_scope.
Ltac strip_mod t m :=
 lazymatch t with
 | Z.modulo ?a m => strip_mod a m
 | ?a+?b => let x:=strip_mod a m in let y:=strip_mod b m in constr:(x+y)
 | ?a-?b => let x:=strip_mod a m in let y:=strip_mod b m in constr:(x-y)
 | ?a*?b => let x:=strip_mod a m in let y:=strip_mod b m in constr:(x*y)
 | _ => t
 end.
Ltac prove_strip_mod :=
 first [reflexivity |
 lazymatch goal with |- Z.modulo ?t ?m = Z.modulo ?u ?m =>
 lazymatch t with
 | Z.modulo ?a m => rewrite (Z.mod_mod a m) by lia; prove_strip_mod
 | ?a+?b =>
   let x:=strip_mod a m in let y:=strip_mod b m in
   rewrite (Z.add_mod a b m),(Z.add_mod x y m) by lia;
   apply (f_equal (fun z:Z => z mod m)); apply f_equal2; prove_strip_mod
 | ?a-?b =>
   let x:=strip_mod a m in let y:=strip_mod b m in
   rewrite (Zminus_mod a b m),(Zminus_mod x y m);
   apply (f_equal (fun z:Z => z mod m)); apply f_equal2; prove_strip_mod
 | ?a*?b =>
   let x:=strip_mod a m in let y:=strip_mod b m in
   rewrite (Z.mul_mod a b m),(Z.mul_mod x y m) by lia;
   apply (f_equal (fun z:Z => z mod m)); apply f_equal2; prove_strip_mod
 end end].
Ltac normalize_polynomial_mod :=
 lazymatch goal with |- Z.modulo ?t ?m = Z.modulo ?u ?m =>
 let x:=strip_mod t m in let y:=strip_mod u m in
 let Hx:=fresh "mod_left" in let Hy:=fresh "mod_right" in
 assert (Hx:t mod m=x mod m) by prove_strip_mod;
 assert (Hy:u mod m=y mod m) by prove_strip_mod;
 try rewrite Hx; try rewrite Hy; apply (f_equal (fun z:Z => z mod m)); ring
 end.
Lemma normalization_example : forall a b c, ((a mod 256+b mod 256+c) mod 256)=(a+b+c) mod 256.
Proof. intros; normalize_polynomial_mod. Qed.
Print Assumptions normalization_example.
