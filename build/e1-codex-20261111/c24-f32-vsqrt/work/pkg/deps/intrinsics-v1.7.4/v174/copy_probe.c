#include <riscv_vector.h>
void copy_probe(unsigned int *out, const unsigned int *in, size_t vl) {
  vuint32m1_t a = __riscv_vle32_v_u32m1(in, vl);
  vuint32m1_t b = a;
  vbool4_t m = __riscv_vmset_m_b4(vl);
  vbool4_t n = m;
  __riscv_vse32_v_u32m1(out, b, vl);
}
