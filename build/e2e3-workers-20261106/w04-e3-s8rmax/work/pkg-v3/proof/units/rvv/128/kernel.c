#include "frontend.h"
#include "decls.h"

void xnn_s8_rmax_ukernel__rvv_u8v(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const void* params)
/*@ With (A : list Z) (Init : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Init && Init <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Init)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmax_values(Init, batch@pre, A)) */
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t vlmax = __riscv_vsetvl_e8m8(batch); batch -= vlmax;
  vint8m8_t vmax;
  qcp_p_vle8_v_i8m8(&vmax, input, vlmax); input += vlmax;

  /*@ Inv exists k V,
        k == batch@pre - batch && 0 <= batch && batch <= batch@pre &&
        input == input@pre + k && output == output@pre &&
        1 <= vlmax && vlmax <= 128 && vlmax <= k && vl_room(128, batch, vlmax) &&
        Zlength(V) == 128 && Zlength(A) == batch@pre && mx_inv(sublist(0, k, A), vlmax, V) &&
        CharArray::full(input@pre, k, sublist(0, k, A)) *
        CharArray::full(input, batch, sublist(k, batch@pre, A)) *
        store(output@pre, char, Init) *
        CharArray::full(vmax.s, 128, V) */
  while (batch > 0) {
    size_t vl = __riscv_vsetvl_e8m8(batch); batch -= vl;
    vint8m8_t vinput;
    qcp_p_vle8_v_i8m8(&vinput, input, vl); input += vl;
    vint8m8_t qcpv_t1;
    qcp_p_vmax_vv_i8m8_tu(&qcpv_t1, &vmax, &vmax, &vinput, vl);
    qcp_p_copy_vint8m8_t(&vmax, &qcpv_t1);
  }

  vint8m1_t max;
  qcp_p_vle8_v_i8m1(&max, output + 0, 1);
  vint8m1_t qcpv_t2;
  qcp_p_vredmax(&qcpv_t2, &vmax, &max, vlmax);
  output[0] = qcp_p_vmv_x_s_i8m1_i8(&qcpv_t2);
}

