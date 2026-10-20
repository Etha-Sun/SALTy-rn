#include "codec-logic.h"
/*@
 lemma value_roundtrip:
   \forall float x;
     !\is_NaN(x) ==> math_same(from_repr32(repr32(x)),x);
*/
