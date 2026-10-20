#include <stddef.h>
typedef struct { float lane[2]; } float32x2_t;
typedef struct { float lane[4]; } float32x4_t;
/*@
predicate same_value(float a,float b)=\eq_float(a,b)||(\is_NaN(a)&&\is_NaN(b));
predicate same_float(float a,float b)=(\is_NaN(a)&&\is_NaN(b))||(same_value(a,b)&&\sign(a)==\sign(b));
logic float unary_value(float x);
lemma value_transport: \forall float a,b,c; same_float(a,b) && same_value(b,c) ==> same_value(a,c);
*/
/*@ requires \forall integer j; 0<=j<2 ==> same_float(vy_lo.lane[j],vy.lane[j+s]);
    requires \forall integer j; 0<=j<2 ==> same_value(vy.lane[j+s],unary_value(i_base[off+j]));
    terminates \true; assigns \nothing;
    ensures same_value(vy_lo.lane[0],unary_value(i_base[off+0]));
    ensures same_value(vy_lo.lane[1],unary_value(i_base[off+1])); */
void proof_vget2_join(const float *i_base,float32x2_t vy_lo,float32x4_t vy,size_t off,size_t s)  {
  /*@ assert integration_vget2_value_0: same_value(vy_lo.lane[0],vy.lane[s+0]); */
  /*@ assert integration_vget2_join_0: same_value(vy_lo.lane[0],unary_value(i_base[off+0])); */
  /*@ assert integration_vget2_value_1: same_value(vy_lo.lane[1],vy.lane[s+1]); */
  /*@ assert integration_vget2_join_1: same_value(vy_lo.lane[1],unary_value(i_base[off+1])); */
}
