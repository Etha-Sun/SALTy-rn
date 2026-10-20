/* Existing native driver symbols; the box is an ordinary logic datatype. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer u);
 predicate math_same(float x,float y)=
   (\eq_float(x,y)||(\is_NaN(x)&&\is_NaN(y))) &&
   ((\is_NaN(x)&&\is_NaN(y))||\sign(x)==\sign(y));
 type fp_box = FpBox(float);
*/
