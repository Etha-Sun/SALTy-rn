void wit_mix(const unsigned char *b, __m128i *r)
/*@ With (S : list (option Z))
    Require Zlength(S) == 20 && UCharArray::mixed_full(b, 20, S) * UIntArray::undef_full(r->s, 4)
    Ensure exists R, x86_mm_loadu_si128_mix_rel(2, S, R) && UCharArray::mixed_full(b@pre, 20, S) * UIntArray::full(r@pre->s, 4, R) */
{
  qcpo__mm_loadu_si128(r, (const __m128i_u *)(b + 2)) /*@ where b = b, i = 2, n = 20, S = S */;
}
