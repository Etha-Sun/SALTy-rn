/* [VEKTO-C-031] Symbolic arithmetic consequences of common defined C calls.
 * No native memory-range experiment. The same-object premise is recorded in
 * the caller domain; these slices check the resulting no-wrap calculation. */
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
/*@ Import Coq Require Import MaxPool.C031 */
/*@ Extern Coq (mp_u64 : Z -> Z) (mp_c031_add : Z -> Z -> Prop) */

const float *address_A(const float *p, size_t delta)
/*@ With (P : Z) (D : Z)
 Require p == P && delta == D && 0 <= P && P <= 18446744073709551615 &&
   0 <= D && D <= 18446744073709551615 && mp_c031_add(P,D) && emp
 Ensure __return == mp_u64(P + D) && emp */
{
  return (const float *) ((uintptr_t) p + delta);
}

const float *address_B(const float *p, size_t delta)
/*@ With (P : Z) (D : Z)
 Require p == P && delta == D && 0 <= P && P <= 18446744073709551615 &&
   0 <= D && D <= 18446744073709551615 && mp_c031_add(P,D) && emp
 Ensure __return == mp_u64(P + D) && emp */
{
  const char *base = (const char *) p;
  return (const float *) (base + delta);
}
