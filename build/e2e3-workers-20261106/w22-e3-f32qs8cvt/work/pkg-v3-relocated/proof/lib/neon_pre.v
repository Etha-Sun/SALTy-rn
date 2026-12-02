Ltac ksh := try (repeat rewrite Z.shiftr_div_pow2 in * by lia; change (2 ^ 2) with 4 in *; try rewrite sizeof_float in *; try rewrite sizeof_char in *; Z.to_euclidean_division_equations; lia).
Ltac usp := try (unfold Model.UndefStructPredfloat32x4_t, Model.UndefStructPredint32x4_t, Model.UndefStructPredint16x4_t, Model.UndefStructPredint16x8_t, Model.UndefStructPredint8x8_t, Model.UndefStructPredint8x16_t, Model.UndefStructPreduint32x2_t, Model.UndefStructPreduint16x4_t; csimpl; entailer!).
Ltac splitin := match goal with |- FloatArray.full ?p ?m ?l |-- FloatArray.full ?q 4 _ ** _ => try (replace q with p by first [ring | (match goal with H : Z.land _ _ = _ |- _ => rewrite H end; rewrite ?sizeof_float; ring)]); sep_apply (FloatArray.full_split_to_full p 4 m l) end.
Ltac addr_eq := match goal with
 | |- FloatArray.full ?a ?n ?l |-- FloatArray.full ?b ?n ?l => replace a with b by (rewrite ?sizeof_float; ring)
 | |- CharArray.undef_full ?a ?n |-- CharArray.undef_full ?b ?n => replace a with b by (rewrite ?sizeof_char; ring)
 | |- CharArray.full ?a ?n ?l |-- CharArray.full ?b ?n ?l => replace a with b by (rewrite ?sizeof_char; ring)
 | |- UIntArray.undef_full ?a ?n |-- UIntArray.undef_full ?b ?n => replace a with b by (rewrite ?sizeof_uint; ring)
end.
Ltac addr_land := match goal with H : Z.land ?x ?y = 0 |- context[?p + Z.land ?x ?y] => rewrite H, Z.add_0_r end.
Ltac abs1 F := match goal with |- context[F _ _ ?l] => tryif is_var l then fail else (let X := fresh "X" in set (X := l) in *; clearbody X) end.
Ltac abs_lists := repeat first [abs1 IntArray.full | abs1 UIntArray.full | abs1 FloatArray.full | abs1 CharArray.full].

Ltac stripP := repeat (lazymatch goal with |- _ |-- _ && _ => apply _derivable1_andp_intros end).
Ltac pureP := lazymatch goal with |- _ |-- “ _ ” => apply dump_spatial_left; first [assumption | lia | kst | lanes_range] end.
Ltac f2u1 := match goal with |- context[UIntArray.undef_full ?p ?n] => match goal with |- context[UIntArray.full p n ?l] => sep_apply (UIntArray.full_to_undef_full p n l) end end.
Ltac f2u2 := match goal with |- context[IntArray.undef_full ?p ?n] => match goal with |- context[IntArray.full p n ?l] => sep_apply (IntArray.full_to_undef_full p n l) end end.
Ltac f2u := repeat first [f2u1 | f2u2].
