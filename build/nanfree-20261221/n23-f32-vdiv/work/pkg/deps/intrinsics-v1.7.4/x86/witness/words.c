void wit_store_w(unsigned int *d, const __m128i *v)
/*@ With (V : list Z)
    Require UIntArray::undef_full(d, 8) * UIntArray::full(v->s, 4, V)
    Ensure UIntArray::full(d@pre, 4, x86_store_words(V, 4)) * UIntArray::undef_full(pointer_offset(d@pre, 4, unsigned int), 4) * UIntArray::full(v@pre->s, 4, V) */
{
  qcpo__mm_storeu_si128((__m128i_u *)d, v);
}
void wit_storel_w(unsigned int *d, const __m128i *v)
/*@ With (V : list Z)
    Require UIntArray::undef_full(d, 3) * UIntArray::full(v->s, 4, V)
    Ensure UIntArray::full(d@pre, 2, x86_store_words(V, 2)) * UIntArray::undef_full(pointer_offset(d@pre, 2, unsigned int), 1) * UIntArray::full(v@pre->s, 4, V) */
{
  qcpo__mm_storel_epi64((__m128i_u *)d, v);
}
