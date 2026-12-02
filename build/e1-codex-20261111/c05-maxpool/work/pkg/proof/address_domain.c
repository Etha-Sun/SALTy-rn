/* Code/contract analysis only. These two address expressions are taken
 * from A_fixed and Bopt_fixed; no native memory-range test is performed.
 * The function bodies are diagnostic slices, not kernel proofs. */
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
/*@ Import Coq Require Import MaxPool.ProgramModel */
/*@ Extern Coq (mp_u64 : Z -> Z) */

const float *address_A(const float *p, size_t delta)
/*@ With (P : Z) (D : Z)
 Require p == P && delta == D && 0 <= P && P <= 18446744073709551615 &&
   0 <= D && D <= 18446744073709551615 && emp
 Ensure __return == mp_u64(P + D) && emp */
{
  return (const float *) ((uintptr_t) p + delta);
}

const float *address_B(const float *p, size_t delta)
/*@ With (P : Z) (D : Z)
 Require p == P && delta == D && 0 <= P && P <= 18446744073709551615 &&
   0 <= D && D <= 18446744073709551615 && emp
 Ensure __return == mp_u64(P + D) && emp */
{
  const char *base = (const char *) p;
  return (const float *) (base + delta);
}
