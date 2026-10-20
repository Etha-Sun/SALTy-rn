/* Pure logic bridge isolation. No C words, byte heap, loop or new axiom. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer u);
 lemma inverse_non_nan:
   \forall integer u;
     0<=u<4294967296 && !\is_NaN(from_repr32(u)) ==>
     repr32(from_repr32(u))==u;
 lemma native_congruence_non_nan:
   \forall float x,y;
     !\is_NaN(x) && \eq_float(x,y) && \sign(x)==\sign(y) ==>
     repr32(x)==repr32(y);
*/

/*@ terminates \true; assigns \nothing;
    ensures \false; */
void inverse_wrong_false(void) {}

/*@ terminates \true; assigns \nothing;
    ensures repr32(from_repr32(0x80000000))==0x80000000;
    ensures repr32(from_repr32(0x7f800000))==0x7f800000; */
void inverse_boundary_control(void) {}
