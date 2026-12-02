#include "x86_named_contracts.h"

void wit_named_uchar(const unsigned char *bytes, const unsigned int *words, __m256i *r1, __m256i *r2)
/*@ With (T : list Z) (W : list Z)
    Require UCharArray::full(bytes, 40, T) * UIntArray::full(words, 12, W) * UIntArray::undef_full(r1->s, 8) * UIntArray::undef_full(r2->s, 8)
    Ensure UCharArray::full(bytes, 40, T) * UIntArray::full(words, 12, W) * UIntArray::full(r1->s, 8, x86_mm256_loadu_si256_b(T, 3)) * UIntArray::full(r2->s, 8, x86_mm256_loadu_si256_u32(W, 1)) */
{
  qcpo__mm256_loadu_si256(r1, (const __m256i_u *)(bytes + 3)) /*@ where(bytes) b = bytes, i = 3, n = 40, T = T */;
  qcpo__mm256_loadu_si256(r2, (const __m256i_u *)(words + 1)) /*@ where(u32) b = words, i = 1, n = 12, T = W */;
}
