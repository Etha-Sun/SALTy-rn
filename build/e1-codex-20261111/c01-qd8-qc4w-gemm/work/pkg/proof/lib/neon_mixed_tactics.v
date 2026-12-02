(* Specialise the canonical mixed-cell load relation at fully defined inputs. *)
Ltac normalize_neon_mixed :=
 first [match goal with HR:n_vld1q_f32_mix_rel _ _ _ |- _=>idtac end;

 repeat rewrite defined_float_cells;
 try match goal with HD:domain ?mr ?NN ?KK ?PS ?SS, HT:?tile=tile_done ?NN ?nc |- _ =>
   let HN:=fresh "MixN" in assert(HN:0<NN) by (unfold domain in HD;tauto);
   let HB:=fresh "MixTile" in assert(HB:0<=tile<panel_count NN) by
    (destruct(active_tile_bounds NN nc ltac:(lia)
      ltac:(unfold tile_progress_ok in *;intuition lia));lia);
   let HW:=fresh "MixPanel" in pose proof(panel_wf_at mr NN KK PS SS tile HD HB) as HW;
   unfold panel_wf in HW;
   let HSum:=fresh "MixSums" in let HWeight:=fresh "MixWeights" in
   let HScale:=fresh "MixScales" in let HBias:=fresh "MixBiases" in
   destruct HW as [HSum [HWeight [HScale HBias]]]
 end;
 repeat multimatch goal with
 | HR:n_vld1q_f32_mix_rel ?idx (some_all ?L) ?R |- _ =>
   let HE:=fresh "DefinedLoad" in
   pose proof(ld1q_f32_mix_implies_old idx L R ltac:(lia) ltac:(lia) HR) as HE;
   clear HR;subst R
 end;
 try rename R_10 into R_5;
 try rename R_12 into R_6;
 try rename R_14 into R_7;
 try rename R_16 into R_8
 | idtac].
