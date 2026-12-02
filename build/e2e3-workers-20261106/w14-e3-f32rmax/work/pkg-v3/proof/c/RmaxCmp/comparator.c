#include "spec/observation.h"
/*@ Import Coq Require Import CmpLogic.CmpLogic */
/*@ Extern Coq (bit_same : fp32 -> fp32 -> Prop)
               (returned_one : Z -> Prop) */

unsigned int qcp_bits32(float x)
/*@ Require emp Ensure __return == bits_of_fp32(x) && emp */;

float preserve_float(float x)
/*@ Require emp Ensure bit_same(__return,x) && emp */
{ return x; }

int check_observation(float x, float y)
/*@ Require outputs_related(x,y) && emp Ensure returned_one(__return) && emp */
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
/*@ Require outputs_related(x,y) && emp Ensure __return == 1 && emp */
{ return check_observation(x, y); }

int compare_outputs(const float* left, const float* right)
/*@ With (X : fp32) (Y : fp32)
    Require outputs_related(X, Y) && store(left, float, X) * store(right, float, Y)
    Ensure __return == 1 && store(left@pre, float, X) * store(right@pre, float, Y) */
{
  float x = *left;
  float y = *right;
  return same_lane(x, y);
}
