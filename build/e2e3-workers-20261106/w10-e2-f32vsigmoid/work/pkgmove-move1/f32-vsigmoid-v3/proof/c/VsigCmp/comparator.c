#include "vsig_array_def.h"
#include "observation.h"
/*@ Import Coq Require Import CmpLogic.CmpLogic */
/*@ include strategies "cmp.strategies" */
/*@ Extern Coq (bit_same : fp32 -> fp32 -> Prop)
               (returned_one : Z -> Prop) */
#ifndef QCP_RUNTIME_SHIM_H
typedef unsigned long long size_t;
#endif

unsigned int qcp_bits32(float x)
/*@ Require emp Ensure __return == bits_of_fp32(x) && emp */;

void qcp_vsig_read(const float *p, float *out, size_t n, size_t i)
/*@ With (L: list fp32)
    Require 0 < n && 0 <= i && i < n && FloatArray::full(p,n,L) * undef_data_at(out,float)
    Ensure FloatArray::seg(p,0,n,L) * store(out,float,L[i]) */
{ *out = p[i]; }

float preserve_float(float x)
/*@ Require emp Ensure bit_same(__return,x) && emp */
{ return x; }

int check_observation(float x, float y)
/*@ Require same_bits(x,y) && emp Ensure returned_one(__return) && emp */
{
  float xc = preserve_float(x);
  float yc = preserve_float(y);
  unsigned int bx = qcp_bits32(x);
  unsigned int by = qcp_bits32(y);
  if (bx == by) return 1;
  if (x != xc && y != yc) return 1;
  return 0;
}

int same_lane(float x, float y)
/*@ Require same_bits(x,y) && emp Ensure __return == 1 && emp */
{ return check_observation(x, y); }

int compare_outputs(size_t n, const float *left, const float *right)
/*@ With (L: list fp32) (R: list fp32)
    Require 0 < n && n <= 4611686018427387903 &&
            outputs_related(L,R) && FloatArray::full(left,n,L) * FloatArray::full(right,n,R)
    Ensure __return == 1 && FloatArray::full(left,n,L) * FloatArray::full(right,n,R) */
{
  size_t i = 0;
  /*@ Inv n == n@pre && left == left@pre && right == right@pre &&
          0 < n && n <= 4611686018427387903 && 0 <= i && i <= n &&
          Zlength(L) == n && outputs_related(L,R) &&
          FloatArray::full(left,n,L) * FloatArray::full(right,n,R) */
  while (i < n) {
    float x;
    float y;
    qcp_vsig_read(left,&x,n,i);
    qcp_vsig_read(right,&y,n,i);
    if (!same_lane(x,y)) return 0;
    i++;
  }
  return 1;
}
