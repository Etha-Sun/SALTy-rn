void wit_pd(unsigned char *o, const unsigned char *in, const __m256i *mask, __m256d *v, __m256d *w)
/*@ With (T : list Z) (M : list Z) (m : Z)
    Require x86_maskload_pd_ok(M, 0, 40) && UCharArray::full(in, 40, T) * UIntArray::full(mask->s, 8, M) * UIntArray::undef_full(v->s, 8) * UCharArray::undef_full(o, 40) * UIntArray::undef_full(w->s, 8)
    Ensure exists W2, UCharArray::full(in@pre, 40, T) * UIntArray::full(mask@pre->s, 8, M) * UIntArray::full(v@pre->s, 8, x86_mm256_maskload_pd_b(M, T, 0)) * UCharArray::full(o@pre, 32, x86_store_bytes_u(x86_mm256_maskload_pd_b(M, T, 0), 32)) * UCharArray::undef_full(pointer_offset(o@pre, 32, unsigned char), 8) * UIntArray::full(w@pre->s, 8, W2) */
{
  qcpo__mm256_maskload_pd(v, (const double *)in, mask) /*@ where b = in, i = 0, n = 40, T = T, M = M */;
  qcpo__mm256_storeu_pd((double *)o, v) /*@ where m = 40, V = x86_mm256_maskload_pd_b(M, T, 0) */;
  qcpo__mm256_undefined_pd(w);
}
