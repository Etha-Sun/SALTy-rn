/* Logic declarations are mapped by the unchanged existing native driver. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer u);
 predicate math_same(float x,float y)=
   (\eq_float(x,y)||(\is_NaN(x)&&\is_NaN(y))) &&
   ((\is_NaN(x)&&\is_NaN(y))||\sign(x)==\sign(y));
*/
