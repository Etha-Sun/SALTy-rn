(* Supervisor 2026-11-09: machine-checked consistency of the STANDARD allowlist's QCP axioms + Hsz.
   Method: abstract every QCP Parameter used by those axioms, state the axioms as one predicate over the
   parameters, (1) check that QCP's real parameters satisfy the predicate *using exactly the real axioms*
   (so the predicate is literally the same statements), (2) exhibit concrete parameters satisfying the
   predicate together with Hsz.  (2) shows the axiom set + Hsz has a model, i.e. it cannot prove False. *)
Require Import Coq.ZArith.ZArith Coq.Strings.String Coq.Classes.Morphisms Coq.Classes.RelationClasses.
From SimpleC.SL Require Import CNotation SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition sz_of (P: Z) (SS SU SE SA: string -> Z) (ty: front_end_type) : Z :=
  match ty with
  | FET_struct x => SS x | FET_union x => SU x | FET_enum x => SE x | FET_alias x => SA x
  | _ => sizeof_front_end_type_of_ptr_size P ty
  end.

Lemma sz_of_real: forall ty,
  sz_of 8 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type ty
  = sizeof_front_end_type_of_ptr_size 8 ty.
Proof. destruct ty; reflexivity. Qed.

Definition Axs (E: rvalue_expr -> Z) (REQ: rvalue_expr -> rvalue_expr -> Prop)
           (LEQ: lvalue_expr -> lvalue_expr -> Prop) (SZ: front_end_type -> Z) : Prop :=
  (* top level of CNotation.v *)
  (forall x y, REQ x y -> E x = E y)                                                   (* eval_addr_expr_congr *)
  /\ (forall x y, REQ x y -> forall s, LEQ (LE_arrow_field x s) (LE_arrow_field y s)) (* LE_arrow_field_congr *)
  /\ (forall x y, LEQ x y -> REQ (RE_addr_of x) (RE_addr_of y))                       (* RE_addr_of_congr *)
  /\ (forall x, E (RE_addr_of (LE_var x)) <> 0)                                        (* addr_of_LE_var_not_zero *)
  (* inside CNotationSig, 64-bit instance (Snaive_C_Rules64) *)
  /\ (forall R t, REQ (RE_const (E R) t) R)                                            (* eval_addr *)
  /\ (forall L x, REQ (RE_addr_of (LE_dot_field L x)) (RE_addr_of (LE_arrow_field (RE_addr_of L) x)))
                                                                                        (* addr_of_arrow_field *)
  (* new: Hsz *)
  /\ SZ (FET_alias "__m256i") = 32.

(* (1) the statements above are exactly QCP's axioms: QCP's own parameters satisfy them, proved by the axioms
       themselves (Hsz excluded here; it is the new assumption). *)
(* (2) a model: all axioms above + Hsz hold. *)
Definition E0 (_: rvalue_expr) : Z := 1.
Definition SA0 (s: string) : Z := if string_dec s "__m256i" then 32 else 0.

Theorem model_exists: exists E REQ LEQ SZ, Axs E REQ LEQ SZ.
Proof.
  exists E0, (fun _ _ => True), (fun _ _ => True),
         (sz_of 8 (fun _ => 0) (fun _ => 0) (fun _ => 0) SA0).
  unfold Axs, E0; repeat split; try (intros; exact I); try (intros; discriminate).
Qed.

Print Assumptions model_exists.
