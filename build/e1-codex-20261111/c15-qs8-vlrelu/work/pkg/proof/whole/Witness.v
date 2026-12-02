(* Pure public-domain and exact-output witness, linked to replay case 0.
   Spatial ownership is exhibited by that defined C execution with separate
   initialized arrays and parameter objects. This is no axiom about QCP's
   abstract address-interpretation parameters. *)
From Coq Require Import ZArith Lia List.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model MemoryFacts SemanticFacts RvvSemantic.
Import ListNotations. Local Open Scope Z_scope.

Lemma min_vsl_ok : forall N,0<N -> vsl_ok N (fun a=>Z.min N a).
Proof.
 intros N HN a Ha. unfold vsetvl_rel.
 destruct(Z_le_gt_dec a N).
 - left. split;[assumption|apply Z.min_r;lia].
 - rewrite Z.min_l by lia. destruct(Z_lt_ge_dec a (2*N)).
   + right;left. repeat split;lia.
   + right;right. split;lia.
Qed.
Definition WA:list Z:=repeat 1 8.
Definition Wn:Z:=1.
Definition Win:Z:=4096.
Definition WoutA:Z:=8192.
Definition WoutB:Z:=12288.

Theorem public_domain_witness :
 qlr_byte_list WA /\ Zlength WA=Wn+7 /\
 0<Wn /\ Wn<=2*9223372036854775807-6 /\
 0<Win /\ 0<WoutA /\ 0<WoutB /\
 Win+Wn+7<=2*9223372036854775807+2 /\
 WoutA+Wn<=2*9223372036854775807+2 /\ WoutB+Wn<=2*9223372036854775807+2 /\
 -128<=0<=127 /\ 1<=32768<=32768 /\ -32767<=16384<=32768 /\ 16384<>0 /\
 vsl_ok 64 (fun a=>Z.min 64 a) /\
 vsl_ok 128 (fun a=>Z.min 128 a) /\
 vsl_ok 256 (fun a=>Z.min 256 a) /\
 qlr_values Wn 0 32768 16384 0 WA=[127] /\
 rv_fixed_formula 1 0 32768 16384 0=127.
Proof.
 unfold WA,Wn,Win,WoutA,WoutB.
 repeat split; try lia; try (apply min_vsl_ok;lia).
 all: first [unfold qlr_byte_list;repeat constructor;lia | vm_compute;reflexivity].
Qed.
Print Assumptions public_domain_witness.
Print Assumptions char_full_range.
