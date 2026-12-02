void probe_store(size_t n, size_t col, uint32_t *base, const uint32x4_t *a)
/*@ With (L:list Z) (V:list Z)
 Require 0<=col && col+4<=n && n<=4611686018427387903 &&
 UIntArray::full(base,n,L) * UIntArray::full(a->s,4,V)
 Ensure UIntArray::full(base@pre,col@pre,sublist(0,col@pre,L)) *
 UIntArray::full(base@pre+col@pre,4,n_vst1q_u32(V)) *
 UIntArray::full(base@pre+col@pre+4,n@pre-col@pre-4,sublist(col@pre+4,n@pre,L)) *
 UIntArray::full(a@pre->s,4,V) */
{
 uint32_t *out=base+col;
 qcpo_vst1q_u32(out,a) /*@ where m=4 */;
}
