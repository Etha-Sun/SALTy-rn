# Soundness: after a call with a by-value struct argument (`where v=&x`), the callee's Require atoms are not consumed, leaving duplicate `|->` / `|->_` on the same address, which makes the VC vacuous

**Target:** QCP verifier authors | **Severity:** HIGH (soundness: a false postcondition was proved from the generated VC)

## Affected component / version
QCP 2.1.4 (`--arch=64`), symbolic execution of calls with by-value struct parameters. Fixed commit: none known.

## Description
For a callee with a by-value struct parameter `V v`, the call site must bind it with `/*@ where v=&vy */` (without it QCP reports `with variable not instantiated`). QCP instantiates the callee Require with `v := &vy` but does not remove the Require atoms from the caller state after the call, then adds the Ensure atoms. The post-call left-hand side therefore contains two `|->` (or a `|->` and a `|->_`) on the same address; such a left-hand side entails `False` in Coq and every later VC is trivially true.

## Environment
QCP 2.1.4, `--arch=64`, Coq as shipped with QCP. TODO: exact command line (the reproducer was run through a wrapper script).

## Minimal reproducer (16 lines)
```c
typedef struct { int s0; int s1; } V;
void f(int* p, V v)
/*@ With (x0:Z) (x1:Z)
 Require undef_data_at(p,int) * store(&(v.s0),int,x0) * store(&(v.s1),int,x1)
 Ensure store(p,int,x0) */
{ *p = v.s0; }
void caller(int* output, V vy)
/*@ With (x0:Z) (x1:Z) (z:Z)
 Require store(output,int,z) * store(&(vy.s0),int,x0) * store(&(vy.s1),int,x1)
 Ensure emp */
{
  f(output, vy) /*@ where v=&vy */;
  int k = 0;
  k = k + 1;
}
```
Observed: in the generated VCs of `caller` after the call, the left-hand side holds both `output |-> x0` and `output |->_` (the stale `undef_data_at` from the Require).

**False postcondition proved.** Same program with `Ensure store(output,int,x0 + 5)` instead of `emp`. The VC `caller_return_wit_1` is proved in Coq (`coqc` rc 0; `Print Assumptions` lists only `functional_extensionality_dep`) through the contradictory left-hand side:
```coq
Lemma dup_lhs_false : forall p x0,
  (p # Int |-> x0) ** (p # Int |->_) |-- " False ".
Proof.
  intros. sep_apply store_int_undef_store_int. sep_apply dup_undef_store_int. entailer!.
Qed.
Lemma proof_of_caller_return_wit_1 : caller_return_wit_1.
Proof.
  unfold caller_return_wit_1. left. intros output_pre x0.
  eapply derivable1_trans; [apply dup_lhs_false |]. entailer!.
Qed.
```
(`store_int_undef_store_int` and `dup_undef_store_int` come from QCP's StoreAux library.) TODO: re-run the whole chain on the current QCP release and attach the generated `*_goal.v`.

Other manifestations (20 small programs were examined):
- Require contains `store(p,z)` (instead of `undef_data_at`): `|-> x0` and `|-> z` at the same address.
- Ensure restates the by-value parameter's fields: field atoms appear twice.
- Two consecutive calls: the second call fails with `Prefill Evaluation failed: Find error in Precondition for function call`.
- Assignment form `vy = h(output, vy)` with heap atoms in Require: `cannot establish the memory requirements for record assignment`, residue contains `dup_data_at_error(output_pre)`.

Trigger (inferred from the 20 cases, not proved): a by-value struct parameter and either (1) Require contains heap atoms over a pointer parameter (`undef_data_at(p,..)` or `store(p,..,old)`) or (2) Ensure restates the by-value fields. A callee whose Require has only the struct fields and whose Ensure has only `__return` fields did not trigger it; a pointer-to-struct parameter is clean.

## Impact
Any VC generated for a caller of such a function can be vacuous. In our use (verifying SIMD kernels with by-value vector structs) we avoid the pattern and gate on a text scan for duplicate addresses; that scan only catches syntactically equal addresses.

## Suggested fix
Consume the instantiated Require atoms from the symbolic state at the call (as for pointer parameters), then add the Ensure atoms. Alternatively reject the program when a by-value struct is bound with `where` and the callee contract mentions heap atoms.
