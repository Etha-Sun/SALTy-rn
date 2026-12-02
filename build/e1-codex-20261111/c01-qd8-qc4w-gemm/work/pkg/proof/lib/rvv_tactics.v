(* Checked proof automation only; contains no contracts or axioms. *)
Ltac capacity_pre_facts :=
 try match goal with
 | HD:domain ?mr ?nn ?kk ?ps ?ss, HC:capacity ?nn ?kk ?ss ?aa ?ww ?cc |- _ =>
   let HH:=fresh "CapacityFacts" in
   pose proof(kernel_capacity_bounds mr nn kk ps ss aa ww cc HD HC) as HH;
   let H1:=fresh "Kpositive" in let H2:=fresh "Kword" in
   let H3:=fresh "DepthPositive" in let H4:=fresh "PanelWord" in let H5:=fresh "KplusWord" in
   destruct HH as [[H1 H2] [H3 [H4 H5]]];unfold panel_bytes in H4;
   let Cov:=fresh "DepthCovers" in pose proof(rounded_depth_covers kk H1) as Cov;destruct Cov as [? ?]
 end.
Ltac word_normalize_with side_condition :=
 repeat rewrite sizeof_char in *;
 repeat rewrite sizeof_uchar in *;
 repeat rewrite sizeof_int in *;
 repeat rewrite sizeof_float in *;
 repeat rewrite min_vf_apply in * by lia;
 repeat rewrite finite_mask_rounding in * by lia;
 repeat rewrite rounded_mask in * by lia;
 repeat multimatch goal with
 | |-context[unsigned_last_nbits ?xx 64] => progress rewrite (u64_small xx) in * by side_condition
 end;
 repeat multimatch goal with
 | H:context[unsigned_last_nbits ?xx 64] |- _ => progress rewrite (u64_small xx) in H by side_condition
 end;
 repeat rewrite rounded_mask in * by lia;
 repeat multimatch goal with
 | |-context[unsigned_last_nbits ?xx 64] => progress rewrite (u64_small xx) in * by side_condition
 end;
 repeat multimatch goal with
 | H:context[unsigned_last_nbits ?xx 64] |- _ => progress rewrite (u64_small xx) in H by side_condition
 end;
 repeat rewrite Z.rem_mod_nonneg in * by lia;
 repeat match goal with
 | |-context[Z.quot ?xx ?den] =>
   let E:=fresh "AddressZero" in assert(E:xx=0) by ring;progress (repeat progress rewrite E)
 | |-context[sublist ?xx ?nn ?ls] =>
   let E:=fresh "SliceZero" in assert(E:xx=0) by ring;progress (repeat progress rewrite E)
 | |-context[Z.rem ?xx ?den] =>
   let E:=fresh "AddressZero" in assert(E:xx=0) by ring;progress (repeat progress rewrite E)
 end;
 repeat rewrite Z.quot_0_l in * by lia;
 repeat rewrite Z.rem_0_l in * by lia.
(* Never search nonlinear bounds speculatively in RVV. Actual nonlinear
   VC goals use the explicit checked layout facts and their own solvers. *)
Ltac word_normalize := word_normalize_with ltac:(first [lia|nia]).
Ltac word_normalize_linear := word_normalize_with ltac:(lia).
Ltac depth_layout_facts K d :=
 repeat rewrite Z.rem_mod_nonneg in * by lia;
 try (let H:=fresh "DepthAtLeastTwo" in assert(H:2<=rounded_depth K) by (apply rounded_depth_positive;lia));
 try (let H:=fresh "InputExtent" in pose proof(input_extent_covers K) as H);
 try (let H:=fresh "InputPairBound" in assert(H:d+2<=a_extent K) by (apply input_pair_bound;lia));
 try (let H:=fresh "CursorBound" in assert(H:weight_cursor (rounded_depth K) d+16<=8*rounded_depth K) by (apply prefetch_read_bound;lia)).
Ltac tile_count_facts N nc :=
 try (let H:=fresh "TileNonnegative" in pose proof(tile_done_nonnegative N nc ltac:(lia)) as H);
 try (let H:=fresh "TwoTileBound" in pose proof(tile_done_bounds N nc 2 ltac:(lia) ltac:(lia) ltac:(lia)) as H);
 try (let H:=fresh "OneTileBound" in pose proof(tile_done_bounds N nc 1 ltac:(lia) ltac:(lia) ltac:(lia)) as H).
Ltac tile_layout_facts N nc S :=
 try (let H:=fresh "ActiveTile" in pose proof(active_tile_bounds N nc ltac:(lia) ltac:(lia)) as H;destruct H);
 try (let H:=fresh "TileWindow" in pose proof(active_tile_window N nc S (Z.min 16 nc) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl) as H;destruct H as [? [? ?]]);
 try (let L:=fresh "Layout" in assert(L:output_layout N S) by tauto;
      let H:=fresh "TileBytes" in pose proof(active_tile_bytes N nc S L ltac:(lia) ltac:(lia)) as H);
 try (let H:=fresh "NextTileWindow" in pose proof(next_tile_window N nc S ltac:(lia) ltac:(lia) ltac:(lia)) as H;destruct H);
 try (let L:=fresh "Layout" in assert(L:output_layout N S) by tauto;
      let H:=fresh "StrideBytes" in pose proof(large_layout_stride N S ltac:(lia) L) as H);
 try (let H:=fresh "NextTileWidth" in assert(H:tile_width_ok N (tile_done N nc+1) 16) by
  (unfold tile_width_ok;split;[split;lia|symmetry;apply Z.min_l;lia])).
Ltac output_address_facts N nc S cb :=
 try (let L:=fresh "Layout" in assert(L:output_layout N S) by tauto;
  let H:=fresh "PointerAdvance" in pose proof(output_pointer_advance N S cb (tile_done N nc) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) L ltac:(lia) ltac:(lia)) as H).
Ltac body_layout_facts K N nc S d :=
 depth_layout_facts K d;tile_count_facts N nc;tile_layout_facts N nc S.
Ltac normalize_rvv_numeric :=
 match goal with
 | |-app ?P ?T=app ?Q ?T => apply(f_equal(fun L=>app L T))
 end;
 unfold rv_vmerge_vvm_list,vmap3;
 apply(proj2(list_eq_ext _ _ 0));split;
 [unfold reference_bits,rv_vle_f32_list;rewrite !Zlength_vgen by lia;reflexivity|];
 intros j Hj;rewrite Zlength_vgen in Hj by lia;
 rewrite Znth_vgen by lia;
 rewrite reference_bits_lane by lia;rewrite lane_value_bits;
 unfold rv_vmerge_vvm_list,rv_vmfne_vv_list,rv_vfmv_v_f_list,
 rv_vfmax_vf_list,rv_vfmin_vf_list,rv_vfmacc_vv_list,rv_vfmul_vf_list,
 rv_vfcvt_f_x_list,rv_vsra_vx_i32_list,rv_vle_f32_list,
 vacc_model,vmap1,vmap2,vmap3;
 repeat first [rewrite Znth_app_vgen by lia |rewrite Znth_vgen by lia |rewrite Znth_sublist0 by lia];
 unfold rvv_pipeline,ClampExamples.fixed_clamp;
 rewrite !ClampBridge.ne_self_nan by (try apply bits32_range;unfold rv_ffma;apply bits32_range);
 repeat match goal with |-context[isnan32 ?xx]=>destruct(isnan32 xx) end;
 reflexivity.
(* A checked strengthening for frame-only obligations: both occurrences of
   every identical register value become an arbitrary list. *)
Ltac abstract_array_values :=
 repeat multimatch goal with
 | |-context[UIntArray.full ?p ?n ?L] =>
   tryif is_var L then fail 1 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[UCharArray.full ?p ?n ?L] =>
   tryif is_var L then fail 1 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[FloatArray.full ?p ?n ?L] =>
   tryif is_var L then fail 1 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[UShortArray.full ?p ?n ?L] =>
   tryif is_var L then fail 1 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 end.
Ltac normalize_register_addresses :=
 repeat multimatch goal with
 | |-context[RE_const (eval_addr_expr ?R) ?T] =>
   progress rewrite (eval_addr R T)
 end.

(* Reused checked fully-applied lemma lifting from W13 vtanh_head.v. *)
Ltac fsep_apply H :=
  (let h := fresh "Hlemma" in pose proof H as h;
   set_String_name;
   let rec find_lemmapre_rec h :=
    (lazymatch type of h with
     | forall x:?T, _ => lazymatch type of T with
                         | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                         | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                         end
     | ?T -> _ => lazymatch type of T with
                  | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                  | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                  end
     | ?P |-- ?Q => match type of h with
                    | ?P |-- _ => let L := (sepconlistasrts P) in sep_apply_L L h; clear h
                    end
     | ?P --||-- ?Q => find_lemmapre_rec (P |-- Q)
     end) in find_lemmapre_rec h) ; sepcon_assoc_change ; subst_all_strings.

(* Complete checked frame abstraction, used only by the frame-only VC100. *)
Ltac abstract_frame_all :=
 repeat multimatch goal with
 | |-context[UIntArray.full ?p ?n ?L] =>
   tryif is_var L then fail 0 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[UCharArray.full ?p ?n ?L] =>
   tryif is_var L then fail 0 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[FloatArray.full ?p ?n ?L] =>
   tryif is_var L then fail 0 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 | |-context[UShortArray.full ?p ?n ?L] =>
   tryif is_var L then fail 0 else
    let V:=fresh "RegisterValue" in let E:=fresh "RegisterValueDef" in
    remember L as V eqn:E in *;clear E
 end.
