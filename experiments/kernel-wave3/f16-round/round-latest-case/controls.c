#include "unit.c"
/*@ assigns \nothing; ensures \false; */
void round_control_false(void) {}
/*@ assigns \nothing; ensures \true; */
void round_control_true(void) {}
/*@ assigns \nothing; ensures same_value(a,b); */
void round_control_arbitrary_value(float a,float b) {}
