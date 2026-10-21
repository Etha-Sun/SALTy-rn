#include "source/unit.c"
/* Nonrecursive implementation summary prototype; no claim of complete sqrt IEEE correctness. */
/*@ logic integer dag_mid(integer lo,integer hi) = (lo+hi)/2;
    predicate dag_choose(float x,integer word) =
      \le_double(\mul_double((double)from_repr32(word),(double)from_repr32(word)),(double)x);
    logic integer dag_lo1(float x,integer lo,integer hi) =
      hi-lo<=1 ? lo : (dag_choose(x,dag_mid(lo,hi)) ? dag_mid(lo,hi) : lo);
    logic integer dag_hi1(float x,integer lo,integer hi) =
      hi-lo<=1 ? hi : (dag_choose(x,dag_mid(lo,hi)) ? hi : dag_mid(lo,hi));
    logic integer dag_lo2(float x,integer lo,integer hi) =
      dag_lo1(x,dag_lo1(x,lo,hi),dag_hi1(x,lo,hi));
    logic integer dag_hi2(float x,integer lo,integer hi) =
      dag_hi1(x,dag_lo1(x,lo,hi),dag_hi1(x,lo,hi));
    logic integer dag_lo3(float x,integer lo,integer hi) =
      dag_lo1(x,dag_lo2(x,lo,hi),dag_hi2(x,lo,hi));
    logic integer dag_hi3(float x,integer lo,integer hi) =
      dag_hi1(x,dag_lo2(x,lo,hi),dag_hi2(x,lo,hi));
    logic integer dag_lo4(float x,integer lo,integer hi) =
      dag_lo1(x,dag_lo3(x,lo,hi),dag_hi3(x,lo,hi));
    logic integer dag_hi4(float x,integer lo,integer hi) =
      dag_hi1(x,dag_lo3(x,lo,hi),dag_hi3(x,lo,hi));
    logic integer dag_lo8(float x,integer lo,integer hi) =
      dag_lo4(x,dag_lo4(x,lo,hi),dag_hi4(x,lo,hi));
    logic integer dag_hi8(float x,integer lo,integer hi) =
      dag_hi4(x,dag_lo4(x,lo,hi),dag_hi4(x,lo,hi));
    logic integer dag_lo16(float x,integer lo,integer hi) =
      dag_lo8(x,dag_lo8(x,lo,hi),dag_hi8(x,lo,hi));
    logic integer dag_hi16(float x,integer lo,integer hi) =
      dag_hi8(x,dag_lo8(x,lo,hi),dag_hi8(x,lo,hi));
    logic integer dag_lo24(float x,integer lo,integer hi) =
      dag_lo8(x,dag_lo16(x,lo,hi),dag_hi16(x,lo,hi));
    logic integer dag_hi24(float x,integer lo,integer hi) =
      dag_hi8(x,dag_lo16(x,lo,hi),dag_hi16(x,lo,hi));
    logic integer dag_lo28(float x,integer lo,integer hi) =
      dag_lo4(x,dag_lo24(x,lo,hi),dag_hi24(x,lo,hi));
    logic integer dag_hi28(float x,integer lo,integer hi) =
      dag_hi4(x,dag_lo24(x,lo,hi),dag_hi24(x,lo,hi));
    logic integer dag_lo30(float x,integer lo,integer hi) =
      dag_lo2(x,dag_lo28(x,lo,hi),dag_hi28(x,lo,hi));
    logic integer dag_hi30(float x,integer lo,integer hi) =
      dag_hi2(x,dag_lo28(x,lo,hi),dag_hi28(x,lo,hi));
    logic integer dag_lo31(float x,integer lo,integer hi) =
      dag_lo1(x,dag_lo30(x,lo,hi),dag_hi30(x,lo,hi));
    logic integer dag_hi31(float x,integer lo,integer hi) =
      dag_hi1(x,dag_lo30(x,lo,hi),dag_hi30(x,lo,hi));
*/
/*@ type dag_fp_box = DagFpBox(float); */
/*@ ghost
/@ requires same_double(y,(double)from_repr32(u));
    terminates \true; assigns \nothing;
    ensures dag_native_compare: \le_double(\mul_double(y,y),(double)x) <==> dag_choose(x,u); @/
void proof_dag_compare(uint32_t u,double y,float x) {}

/@ requires dag_box_non_nan: !\is_NaN(x);
    requires dag_box_same: same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_box_equal: DagFpBox(x)==DagFpBox(y); @/
void proof_dag_box_input(float x,float y) {}

/@ requires same_float(x,y);
    requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_two_same_lo: dag_lo2(x,lo,hi)==dag_lo2(y,lo,hi);
    ensures dag_two_same_hi: dag_hi2(x,lo,hi)==dag_hi2(y,lo,hi); @/
void proof_dag_two_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}
*/
/*@ lemma dag_one_congruence:
      \forall float x,y; \forall integer lo,hi;
      same_float(x,y) ==>
        (dag_lo1(x,lo,hi)==dag_lo1(y,lo,hi) && dag_hi1(x,lo,hi)==dag_hi1(y,lo,hi)); */
/*@ ghost
/@ requires 0<=lo<hi<=1602224128;
    requires 1<hi-lo;
    requires mid==(lo+hi)/2;
    terminates \true; assigns \nothing;
    ensures dag_half_lower: 1<=mid-lo<=(hi-lo+1)/2;
    ensures dag_half_upper: 1<=hi-mid<=(hi-lo+1)/2; @/
void proof_dag_half_width(uint32_t lo,uint32_t hi,uint32_t mid) {}
*/
struct dag_interval { uint32_t lo,hi; };
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_step_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_step_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag_step_width: 1<=\result.hi-\result.lo<=(hi-lo+1)/2;
    ensures dag_step_lo: \result.lo==dag_lo1(x,lo,hi);
    ensures dag_step_hi: \result.hi==dag_hi1(x,lo,hi);
    ensures dag_step_stutter: hi-lo==1 ==> (\result.lo==lo && \result.hi==hi);
*/
struct dag_interval dag_step_native(float x,uint32_t lo,uint32_t hi) {
  if(hi-lo>1) {
    uint32_t mid=(lo+hi)/2;
    //@ ghost proof_dag_half_width(lo,hi,mid);
    double y=(double)bits_float(mid);
    //@ ghost proof_dag_compare(mid,y,x);
    if(y*y<=(double)x) lo=mid; else hi=mid;
  }
  struct dag_interval result={lo,hi};
  return result;
}
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_two_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_two_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag_two_width: 1<=\result.hi-\result.lo<=(hi-lo+3)/4;
    ensures dag_two_lo: \result.lo==dag_lo2(x,lo,hi);
    ensures dag_two_hi: \result.hi==dag_hi2(x,lo,hi);
*/
struct dag_interval dag_two_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_step_native(x,lo,hi);
  struct dag_interval b=dag_step_native(x,a.lo,a.hi);
  return b;
}
/*@ requires 0<=lo<hi<=1602224128;
    requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_pair_equal: \result==1;
*/
int dag_two_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_two_native(x,lo,hi);
  struct dag_interval b=dag_two_native(y,lo,hi);
  //@ ghost proof_dag_two_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_four_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_four_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag_four_width: 1<=\result.hi-\result.lo<=(hi-lo+15)/16;
    ensures dag_four_lo: \result.lo==dag_lo4(x,lo,hi);
    ensures dag_four_hi: \result.hi==dag_hi4(x,lo,hi);
*/
struct dag_interval dag_four_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_step_native(x,lo,hi);
  struct dag_interval b=dag_step_native(x,a.lo,a.hi);
  struct dag_interval c=dag_step_native(x,b.lo,b.hi);
  struct dag_interval d=dag_step_native(x,c.lo,c.hi);
  return d;
}
/*@ ghost
/@ requires same_float(x,y);
    requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_four_same_lo: dag_lo4(x,lo,hi)==dag_lo4(y,lo,hi);
    ensures dag_four_same_hi: dag_hi4(x,lo,hi)==dag_hi4(y,lo,hi); @/
void proof_dag_four_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}
*/
/*@ requires 0<=lo<hi<=1602224128;
    requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_four_pair_equal: \result==1;
*/
int dag_four_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_four_native(x,lo,hi);
  struct dag_interval b=dag_four_native(y,lo,hi);
  //@ ghost proof_dag_four_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_eight_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_eight_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag_eight_width: 1<=\result.hi-\result.lo<=(hi-lo+255)/256;
    ensures dag_eight_lo: \result.lo==dag_lo8(x,lo,hi);
    ensures dag_eight_hi: \result.hi==dag_hi8(x,lo,hi);
*/
struct dag_interval dag_eight_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_four_native(x,lo,hi);
  struct dag_interval b=dag_four_native(x,a.lo,a.hi);
  return b;
}
/*@ ghost
/@ requires same_float(x,y);
    requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_eight_same_lo: dag_lo8(x,lo,hi)==dag_lo8(y,lo,hi);
    ensures dag_eight_same_hi: dag_hi8(x,lo,hi)==dag_hi8(y,lo,hi); @/
void proof_dag_eight_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  if(x==x) proof_dag_box_input(x,y);
}
*/
/*@ requires 0<=lo<hi<=1602224128;
    requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_eight_pair_equal: \result==1;
*/
int dag_eight_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_eight_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(y,lo,hi);
  //@ ghost proof_dag_eight_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_sixteen_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_sixteen_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag_sixteen_width: 1<=\result.hi-\result.lo<=(hi-lo+65535)/65536;
    ensures dag_sixteen_lo: \result.lo==dag_lo16(x,lo,hi);
    ensures dag_sixteen_hi: \result.hi==dag_hi16(x,lo,hi);
*/
struct dag_interval dag_sixteen_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_eight_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(x,a.lo,a.hi);
  return b;
}
/*@ ghost
/@ requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_eight_all_lo: \forall integer lo,hi;
      dag_lo8(x,lo,hi)==dag_lo8(y,lo,hi);
    ensures dag_eight_all_hi: \forall integer lo,hi;
      dag_hi8(x,lo,hi)==dag_hi8(y,lo,hi); @/
void proof_dag_eight_universal(float x,float y) {
  if(x==x) proof_dag_box_input(x,y);
}
*/
/*@ ghost
/@ requires same_float(x,y);
    requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_sixteen_same_lo: dag_lo16(x,lo,hi)==dag_lo16(y,lo,hi);
    ensures dag_sixteen_same_hi: dag_hi16(x,lo,hi)==dag_hi16(y,lo,hi); @/
void proof_dag_sixteen_congruence(float x,float y,uint32_t lo,uint32_t hi) {
  proof_dag_eight_universal(x,y);
  if(x==x) proof_dag_box_input(x,y);
}
*/
/*@ requires 0<=lo<hi<=1602224128;
    requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_sixteen_pair_equal: \result==1;
*/
int dag_sixteen_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_sixteen_native(x,lo,hi);
  struct dag_interval b=dag_sixteen_native(y,lo,hi);
  //@ ghost proof_dag_sixteen_congruence(x,y,lo,hi);
  return a.lo==b.lo && a.hi==b.hi;
}
/*@ requires 0<=lo<hi<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_thirtyone_range: 0<=\result.lo<\result.hi<=1602224128;
    ensures dag_thirtyone_width: \result.hi-\result.lo==1;
    ensures dag31_nan_lo: \is_NaN(x) ==> \result.lo==lo;
    ensures dag31_nan_hi: \is_NaN(x) ==> \result.hi==lo+1;
    ensures dag_thirtyone_lo: \result.lo==dag_lo31(x,lo,hi);
    ensures dag_thirtyone_hi: \result.hi==dag_hi31(x,lo,hi);
*/
struct dag_interval dag_thirtyone_native(float x,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_sixteen_native(x,lo,hi);
  struct dag_interval b=dag_eight_native(x,a.lo,a.hi);
  struct dag_interval c=dag_four_native(x,b.lo,b.hi);
  struct dag_interval d=dag_two_native(x,c.lo,c.hi);
  struct dag_interval e=dag_step_native(x,d.lo,d.hi);
  return e;
}
/*@ ghost
/@ requires dag31_same_input: same_float(x,y);
    requires dag31_bounds: 0<=lo<hi<=1602224128;
    requires dag31_x_summary: ax==dag_lo31(x,lo,hi) && ah==dag_hi31(x,lo,hi);
    requires dag31_y_summary: bx==dag_lo31(y,lo,hi) && bh==dag_hi31(y,lo,hi);
    requires dag31_x_nan: \is_NaN(x) ==> (ax==lo && ah==lo+1);
    requires dag31_y_nan: \is_NaN(y) ==> (bx==lo && bh==lo+1);
    terminates \true; assigns \nothing;
    ensures dag31_equal: ax==bx && ah==bh; @/
void proof_dag31_result(float x,float y,uint32_t lo,uint32_t hi,
                        uint32_t ax,uint32_t ah,uint32_t bx,uint32_t bh) {
  if(x==x) {
    proof_dag_box_input(x,y);
    /@ assert dag31_same_lo: dag_lo31(x,lo,hi)==dag_lo31(y,lo,hi); @/
    /@ assert dag31_same_hi: dag_hi31(x,lo,hi)==dag_hi31(y,lo,hi); @/
  } else {
    /@ assert dag31_nan_y: \is_NaN(y); @/
  }
}
*/
/*@ requires 0<=lo<hi<=1602224128;
    requires same_float(x,y);
    terminates \true; assigns \nothing;
    ensures dag_thirtyone_pair_equal: \result==1;
*/
int dag_thirtyone_pair_equal(float x,float y,uint32_t lo,uint32_t hi) {
  struct dag_interval a=dag_thirtyone_native(x,lo,hi);
  struct dag_interval b=dag_thirtyone_native(y,lo,hi);
  //@ ghost proof_dag31_result(x,y,lo,hi,a.lo,a.hi,b.lo,b.hi);
  return a.lo==b.lo && a.hi==b.hi;
}
/*@ logic integer dag_cap(integer k) = k==0 ? 2147483648 :
  k==1 ? 1073741824 :
  k==2 ? 536870912 :
  k==3 ? 268435456 :
  k==4 ? 134217728 :
  k==5 ? 67108864 :
  k==6 ? 33554432 :
  k==7 ? 16777216 :
  k==8 ? 8388608 :
  k==9 ? 4194304 :
  k==10 ? 2097152 :
  k==11 ? 1048576 :
  k==12 ? 524288 :
  k==13 ? 262144 :
  k==14 ? 131072 :
  k==15 ? 65536 :
  k==16 ? 32768 :
  k==17 ? 16384 :
  k==18 ? 8192 :
  k==19 ? 4096 :
  k==20 ? 2048 :
  k==21 ? 1024 :
  k==22 ? 512 :
  k==23 ? 256 :
  k==24 ? 128 :
  k==25 ? 64 :
  k==26 ? 32 :
  k==27 ? 16 :
  k==28 ? 8 :
  k==29 ? 4 :
  k==30 ? 2 :
  k==31 ? 1 : 0; */
/*@ ghost
/@ requires 0<=k<31;
    terminates \true; assigns \nothing;
    ensures dag_capacity_half: dag_cap(k)==2*dag_cap(k+1);
    ensures dag_capacity_positive: 1<=dag_cap(k+1); @/
void proof_dag_capacity_step(uint32_t k) {}
*/
/*@ requires 1<=d<=1602224128;
    terminates \true; assigns \nothing;
    ensures dag_31_width: \result==1;
*/
uint32_t dag_width31(uint32_t d) {
  /*@ loop invariant 0<=k<=31;
      loop invariant 1<=d<=dag_cap(k);
      loop assigns k,d; loop variant 31-k; */
  for(uint32_t k=0;k<31;k++) {
    //@ ghost proof_dag_capacity_step(k);
    if(d>1) d=(d+1)/2;
  }
  return d;
}

/*@ \wp::strategy DagEightHiSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy DagEightHi:
      \tactic("Wp.unfold",\ingoal(T:L_dag_hi8(X,L,H)),\select(T),
        \children(DagEightHiSMT)),DagEightHiSMT;
    \wp::proof DagEightHi: dag_eight_hi;
*/

/*@ \wp::strategy DagSixteenLoSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy DagSixteenLo:
      \tactic("Wp.unfold",\ingoal(T:L_dag_lo16(X,L,H)),\select(T),
        \children(DagSixteenLoSMT)),DagSixteenLoSMT;
    \wp::proof DagSixteenLo: dag_sixteen_lo;
*/

/*@ \wp::strategy DagSixteenHiSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy DagSixteenHi:
      \tactic("Wp.unfold",\ingoal(T:L_dag_hi16(X,L,H)),\select(T),
        \children(DagSixteenHiSMT)),DagSixteenHiSMT;
    \wp::proof DagSixteenHi: dag_sixteen_hi;
*/

/*@ \wp::strategy DagSixteenSameHiSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy DagSixteenRewriteHi:
      \tactic("Wp.TacRewrite.Left",
        \goal(L_dag_hi8(X,L,H)==L_dag_hi8(Y,R,S)),
        \incontext(E:H==S),\select(E),
        \children(DagSixteenSameHiSMT)),DagSixteenSameHiSMT;
    \wp::strategy DagSixteenRewriteLo:
      \tactic("Wp.TacRewrite.Left",
        \goal(L_dag_hi8(X,L,H)==L_dag_hi8(Y,R,S)),
        \incontext(E:L==R),\select(E),
        \children(DagSixteenRewriteHi)),DagSixteenSameHiSMT;
    \wp::strategy DagSixteenOuterInstance:
      \tactic("Wp.instance",
        \goal(L_dag_hi8(X,L,H)==L_dag_hi8(Y,R,S)),
        \incontext(Q:(\forall integer I,J;
          L_dag_hi8(X,I,J)==L_dag_hi8(Y,I,J))),
        \select(Q),\param("P1",L),\param("P2",H),
        \children(DagSixteenRewriteLo)),DagSixteenSameHiSMT;
    \wp::strategy DagSixteenUnfold:
      \tactic("Wp.unfold",
        \goal(L_dag_hi16(X,L,H)==L_dag_hi16(Y,L,H)),
        \ingoal(A:L_dag_hi16(X,L,H)),
        \ingoal(B:L_dag_hi16(Y,L,H)),\select(A,B),
        \children(DagSixteenOuterInstance)),DagSixteenSameHiSMT;
    \wp::strategy DagSixteenHiBaseInstance:
      \tactic("Wp.instance",
        \goal(L_dag_hi16(X,L,H)==L_dag_hi16(Y,L,H)),
        \incontext(Q:(\forall integer I,J;
          L_dag_hi8(X,I,J)==L_dag_hi8(Y,I,J))),
        \select(Q),\param("P1",L),\param("P2",H),
        \children(DagSixteenUnfold)),DagSixteenSameHiSMT;
    \wp::strategy DagSixteenSameHi:
      \tactic("Wp.instance",
        \goal(L_dag_hi16(X,L,H)==L_dag_hi16(Y,L,H)),
        \incontext(Q:(\forall integer I,J;
          L_dag_lo8(X,I,J)==L_dag_lo8(Y,I,J))),
        \select(Q),\param("P1",L),\param("P2",H),
        \children(DagSixteenHiBaseInstance)),DagSixteenSameHiSMT;
    \wp::proof DagSixteenSameHi: dag_sixteen_same_hi;
*/

/*@ \wp::strategy DagThirtyoneSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy DagThirtyoneRewriteHi2:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_hi2(X,L,H)),
        \incontext(E:V==L_dag_hi2(X,L,H)),\select(E),
        \children(DagThirtyoneSMT)),DagThirtyoneSMT;
    \wp::strategy DagThirtyoneRewriteLo2:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_lo2(X,L,H)),
        \incontext(E:V==L_dag_lo2(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteHi2)),DagThirtyoneRewriteHi2;
    \wp::strategy DagThirtyoneRewriteHi4:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_hi4(X,L,H)),
        \incontext(E:V==L_dag_hi4(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteLo2)),DagThirtyoneRewriteLo2;
    \wp::strategy DagThirtyoneRewriteLo4:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_lo4(X,L,H)),
        \incontext(E:V==L_dag_lo4(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteHi4)),DagThirtyoneRewriteHi4;
    \wp::strategy DagThirtyoneRewriteHi8:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_hi8(X,L,H)),
        \incontext(E:V==L_dag_hi8(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteLo4)),DagThirtyoneRewriteLo4;
    \wp::strategy DagThirtyoneRewriteLo8:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_lo8(X,L,H)),
        \incontext(E:V==L_dag_lo8(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteHi8)),DagThirtyoneRewriteHi8;
    \wp::strategy DagThirtyoneRewriteHi16:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_hi16(X,L,H)),
        \incontext(E:V==L_dag_hi16(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteLo8)),DagThirtyoneRewriteLo8;
    \wp::strategy DagThirtyoneRewriteLo16:
      \tactic("Wp.TacRewrite.Right",
        \ingoal(F:L_dag_lo16(X,L,H)),
        \incontext(E:V==L_dag_lo16(X,L,H)),\select(E),
        \children(DagThirtyoneRewriteHi16)),DagThirtyoneRewriteHi16;
    \wp::strategy DagThirtyoneUnfold24:
      \tactic("Wp.unfold",
        \ingoal(A:L_dag_lo24(X,L,H)),
        \ingoal(B:L_dag_hi24(X,L,H)),\select(A,B),
        \children(DagThirtyoneRewriteLo16)),DagThirtyoneSMT;
    \wp::strategy DagThirtyoneUnfold28:
      \tactic("Wp.unfold",
        \ingoal(A:L_dag_lo28(X,L,H)),
        \ingoal(B:L_dag_hi28(X,L,H)),\select(A,B),
        \children(DagThirtyoneUnfold24)),DagThirtyoneSMT;
    \wp::strategy DagThirtyoneUnfold30:
      \tactic("Wp.unfold",
        \ingoal(A:L_dag_lo30(X,L,H)),
        \ingoal(B:L_dag_hi30(X,L,H)),\select(A,B),
        \children(DagThirtyoneUnfold28)),DagThirtyoneSMT;
    \wp::strategy DagThirtyoneNative:
      \tactic("Wp.unfold",\ingoal(T:L_dag_lo31(X,L,H)),\select(T),
        \children(DagThirtyoneUnfold30)),
      \tactic("Wp.unfold",\ingoal(T:L_dag_hi31(X,L,H)),\select(T),
        \children(DagThirtyoneUnfold30)),DagThirtyoneSMT;
    \wp::proof DagThirtyoneNative: dag_thirtyone_lo,dag_thirtyone_hi;
*/
