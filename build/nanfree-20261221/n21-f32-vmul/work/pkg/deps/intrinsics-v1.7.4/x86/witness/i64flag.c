void wit_i64flag(const long long *table, __m256i *r)
/*@ With (T : list Z)
    Require Int64Array::full(table, 7, T) * UIntArray::undef_full(r->s, 8)
    Ensure Int64Array::full(table, 7, T) * UIntArray::full(r->s, 8, x86_mm256_loadu_si256_i64(T, 2)) */
{
  qcpo__mm256_loadu_si256(r, (const __m256i_u *)(table + 2)) /*@ where b = table, i = 2, n = 7, T = T */;
}
