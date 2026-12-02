void wit_u32flag(const unsigned int *words, __m256i *r2)
/*@ With (W : list Z)
    Require UIntArray::full(words, 12, W) * UIntArray::undef_full(r2->s, 8)
    Ensure UIntArray::full(words, 12, W) * UIntArray::full(r2->s, 8, x86_mm256_loadu_si256_u32(W, 1)) */
{
  qcpo__mm256_loadu_si256(r2, (const __m256i_u *)(words + 1)) /*@ where b = words, i = 1, n = 12, T = W */;
}
