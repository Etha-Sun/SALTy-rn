From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress.
From C17Neon Require Import NeonMatchFacts.
Local Open Scope Z_scope.

Lemma c17_nc_pre : forall F W G group tile n,
 pw_program_storage F W G -> 0<=group<pw_groups G ->
 0<=tile -> 0<=n -> 2*tile+n=pw_channels G ->
 pw_window F (pw_tile_weight G group tile) (n*pw_depth G) /\
 c17_store_cap W (pw_tile_output G group tile) n 1 2 /\
 c17_store_cap W (pw_tile_output G group tile+8) n 1 (2*pw_depth G) /\
 c17_bias_window F (pw_bias_at G group (2*tile)) n.
Proof.
 intros F W G group tile n Hv Hg Ht Hn Hcount.
 pose proof(pw_storage_sizes F W G Hv)as[Hgs[Hnc[Hkc[Hgap[Htiles Hbytes]]]]].
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htilearith.
 assert(Hfull:pw_window F (pw_weights G)(pw_groups G*pw_channels G*pw_depth G)).
 { pose proof Hv as H;pw_unpack H;assumption. }
 pose proof(pw_window_index_bound (pw_groups G) (pw_channels G) group (2*tile) n (pw_depth G)
  ltac:(lia)ltac:(lia)Hg ltac:(lia)Hn ltac:(lia)ltac:(lia))as[Hnonneg Hend].
 assert(Hweights:pw_window F(pw_tile_weight G group tile)(n*pw_depth G)).
 { unfold pw_tile_weight. replace(pw_weights G+(group*pw_channels G+2*tile)*pw_depth G*4)
 with(pw_weights G+4*((group*pw_channels G+2*tile)*pw_depth G))by ring.
 apply pw_window_shift with(cap:=pw_groups G*pw_channels G*pw_depth G);assumption||nia. }
 assert(Hcap:forall off width,0<=off->0<=width->off+width<=pw_tile_words G->
  c17_store_cap W(pw_tile_output G group tile+4*off)n 1 width).
 { intros off width Ho Hw Hend2;unfold c17_store_cap;intro Hactive.
 apply pw_tile_window with(F:=F);assumption||lia. }
 assert(Hextra:0<=pw_extra_bytes G/4)by(apply Z.div_pos;lia).
 split;[exact Hweights|]. split.
 - replace(pw_tile_output G group tile)with(pw_tile_output G group tile+4*0)by ring.
   apply Hcap;unfold pw_tile_words;lia.
 - split.
 + replace(pw_tile_output G group tile+8)with(pw_tile_output G group tile+4*2)by ring.
   apply Hcap;unfold pw_tile_words;lia.
 + unfold c17_bias_window,pw_bias_at. destruct(Z.eqb_spec(pw_bias G)0)as[Hz|Hnz];[intros;contradiction|intro Hpointer].
   assert(Hbias:pw_window F(pw_bias G)(pw_groups G*pw_channels G)).
   { pose proof Hv as H;pw_unpack H.
     match goal with Hcase:pw_bias G=0\/_ |- _ =>destruct Hcase as[Hcase|Hcase];[contradiction|destruct Hcase as[Ha[Hb[Hc Hd]]];exact Hd]end. }
   pose proof(pw_block_index_bound (pw_groups G)(pw_channels G)group (2*tile+n)
    ltac:(lia)ltac:(lia)Hg ltac:(lia))as Hbnd.
   apply pw_window_shift with(cap:=pw_groups G*pw_channels G);assumption||lia.
Qed.
Print Assumptions c17_nc_pre.
