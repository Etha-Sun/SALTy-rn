#include "codec-logic.h"
/*@ terminates \true; assigns \nothing;
    ensures repr32(from_repr32(0x80000000))==0x80000000;
    ensures repr32(from_repr32(0x7f800000))==0x7f800000; */
void math_boundary_control(void) {}
/*@ terminates \true; assigns \nothing; ensures \false; */
void math_wrong_false(void) {}
