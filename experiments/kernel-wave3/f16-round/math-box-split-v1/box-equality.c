#include "box-logic.h"
/*@
 lemma box_equality_non_nan:
   \forall float x,y;
     !\is_NaN(x) && math_same(x,y) ==> FpBox(x)==FpBox(y);
*/
