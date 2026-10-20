#include "codec-logic.h"
/*@
 lemma decode_injective:
   \forall integer a,b;
     0<=a<4294967296 && 0<=b<4294967296 &&
     !\is_NaN(from_repr32(a)) && math_same(from_repr32(a),from_repr32(b)) ==>
     a==b;
*/
