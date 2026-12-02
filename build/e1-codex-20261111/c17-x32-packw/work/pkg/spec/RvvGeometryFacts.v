From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts.
Local Open Scope Z_scope.
Lemma c17_rvv_pair_stride : forall F W G,
 pw_program_storage F W G ->
 unsigned_last_nbits
 (unsigned_last_nbits (unsigned_last_nbits (2+unsigned_last_nbits(2*pw_depth G)64)64 *4)64 +pw_extra_bytes G)64=
 pw_tile_bytes G.
Proof.
 intros F W G Hv.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 pose proof(pw_storage_bounds F W G Hv)as[[Hb Hend]Hweights].
 pose proof(pw_tile_output_span F W G 0 0 Hv ltac:(lia)ltac:(lia))as[Hp Hspan].
 unfold pw_tile_output in Hspan;ring_simplify in Hspan.
 unfold pw_tile_bytes in Hspan|-*.
 assert(Hdouble:0<=2*pw_depth G<18446744073709551616)by lia.
 rewrite(pw_u64_value _ Hdouble).
 rewrite(pw_u64_value (2+2*pw_depth G)ltac:(lia)).
 rewrite(pw_u64_value ((2+2*pw_depth G)*4)ltac:(lia)).
 rewrite(pw_u64_value ((2+2*pw_depth G)*4+pw_extra_bytes G)ltac:(lia)). ring.
Qed.
Lemma c17_rvv_next_tile_address : forall F W G group tile,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile<pw_tiles G ->
 unsigned_last_nbits(unsigned_last_nbits(pw_tile_output G group tile)64+pw_tile_bytes G)64=
 pw_tile_output G group(tile+1).
Proof.
 intros F W G group tile Hv Hg Ht.
 pose proof(pw_tile_output_span F W G group tile Hv Hg Ht)as[Hp Hspan].
 pose proof(pw_storage_bounds F W G Hv)as[[Hb Hend]Hw].
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 rewrite(pw_u64_value (pw_tile_output G group tile)ltac:(lia)).
 rewrite(pw_u64_value (pw_tile_output G group tile+pw_tile_bytes G)ltac:(lia)).
 unfold pw_tile_output. ring.
Qed.
Lemma c17_rvv_next_tile_cap : forall F W G group tile n,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->0<=n ->2*tile+n=pw_channels G ->
 c17_store_cap W(pw_tile_output G group(tile+1))n 4 2.
Proof.
 intros F W G group tile n Hv Hg Ht Hn Hcount. unfold c17_store_cap. intro Hactive.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htiles.
 replace(pw_tile_output G group(tile+1))with(pw_tile_output G group(tile+1)+4*0)by ring.
 apply pw_tile_window with(F:=F);try assumption;try lia.
 unfold pw_tile_words. assert(0<=pw_extra_bytes G/4)by(apply Z.div_pos;lia). lia.
Qed.
Print Assumptions c17_rvv_pair_stride.
Print Assumptions c17_rvv_next_tile_address.
Print Assumptions c17_rvv_next_tile_cap.

Lemma c17_rvv_wrapped_next_tile_cap : forall F W G group tile n,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->0<=n ->2*tile+n=pw_channels G ->
 c17_store_cap W(unsigned_last_nbits(unsigned_last_nbits(pw_tile_output G group tile)64+pw_tile_bytes G)64)n 4 2.
Proof.
 intros F W G group tile n Hv Hg Ht Hn Hcount.
 unfold c17_store_cap. intro Hactive.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htiles.
 rewrite(c17_rvv_next_tile_address F W G group tile Hv Hg ltac:(lia)).
 apply(c17_rvv_next_tile_cap F W G group tile n Hv Hg Ht Hn Hcount Hactive).
Qed.
Print Assumptions c17_rvv_wrapped_next_tile_cap.
