#include "box-logic.h"
/*@ terminates \true; assigns \nothing;
    ensures FpBox(from_repr32(0))!=FpBox(from_repr32(0x80000000));
    ensures FpBox(from_repr32(0x7fc00000))==FpBox(from_repr32(0xffc12345)); */
void box_positive_control(void) {}
/*@ terminates \true; assigns \nothing; ensures \false; */
void box_wrong_false(void) {}
/*@ terminates \true; assigns \nothing;
    ensures (FpBox(from_repr32(0x7fc00000))==FpBox(from_repr32(0xffc12345))) ==>
      0x7fc00000==0xffc12345; */
void box_wrong_nan_injective(void) {}
