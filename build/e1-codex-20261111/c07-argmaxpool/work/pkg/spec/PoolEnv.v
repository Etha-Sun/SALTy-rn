From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import EncodingOrder BitPool.
From ArgmaxPool Require Export MemoryWindows.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Record PoolEnv : Type := {
 env_pixels : Z; env_rows : Z; env_channels : Z;
 env_input : Z; env_offset : Z; env_stride : Z;
 env_output : Z; env_index : Z;
 env_input_inc : Z; env_output_inc : Z; env_index_inc : Z;
 env_fbase : Z; env_pbase : Z; env_obase : Z; env_ibase : Z;
 env_F : list (option fp32); env_P : list Z;
 env_O : list (option fp32); env_I : list (option Z)
}.
Definition u64 (z : Z) := z mod 18446744073709551616.
Definition table_at E pix := u64 (env_input E + pix*env_input_inc E).
Definition offset_at E pix := u64 (env_offset E + pix*env_stride E).
Definition output_at E pix := u64 (env_output E + pix*env_output_inc E).
Definition index_at E pix := u64 (env_index E + pix*env_index_inc E).
Definition table_ix E pix := (table_at E pix - env_pbase E)/8.
Definition row_ptr E pix row := Znth (table_ix E pix+row) (env_P E) 0.
Definition row_at E pix row := u64 (row_ptr E pix row + offset_at E pix).
Definition row_ix E pix row := (row_at E pix row-env_fbase E)/4.
Definition output_ix E pix := (output_at E pix-env_obase E)/4.
Definition index_ix E pix := (index_at E pix-env_ibase E)/4.
Definition row_float E pix row ch :=
 match Znth (row_ix E pix row+ch) (env_F E) None with Some v=>v | None=>N.of32 0 end.
Definition row_bits E pix row ch := N.bits32 (row_float E pix row ch).
Definition row_candidate E pix ch row : cell := (row_bits E pix row ch,R.u32 row).
Definition row_candidates E pix ch r := map (row_candidate E pix ch) (Zseq 0 (Z.to_nat r)).
Definition pool_value E pix ch r := pool_scan (row_candidates E pix ch r).
Definition result_values E pix r first count :=
 map (fun ch=>N.of32 (fst (pool_value E pix ch r))) (Zseq first (Z.to_nat count)).
Definition result_indices E pix r first count :=
 map (fun ch=>snd (pool_value E pix ch r)) (Zseq first (Z.to_nat count)).
Definition row_window E pix row ch vl :=
 map (row_float E pix row) (Zseq ch (Z.to_nat vl)).
Definition pool_heap E O I : Assertion :=
 FloatArray.mixed_full (env_fbase E) (Zlength (env_F E)) (env_F E) **
 PtrArray.full (env_pbase E) (Zlength (env_P E)) (env_P E) **
 FloatArray.mixed_full (env_obase E) (Zlength (env_O E)) O **
 UIntArray.mixed_full (env_ibase E) (Zlength (env_I E)) I.
Definition pixel_write E pix rows done O I :=
 (patch_cells O (output_ix E pix) done (map Some (result_values E pix rows 0 done)),
  patch_cells I (index_ix E pix) done (map Some (result_indices E pix rows 0 done))).
Fixpoint completed_pixels E (n : nat) : list (option fp32)*list(option Z) :=
 match n with O=>(env_O E,env_I E) |S m=>
 let prev:=completed_pixels E m in
 pixel_write E (Z.of_nat m) (env_rows E) (env_channels E) (fst prev) (snd prev)
 end.
Definition channel_prefix E pix done :=
 let prev:=completed_pixels E (Z.to_nat pix) in
 pixel_write E pix (env_rows E) done (fst prev) (snd prev).
Definition pass_prefix E pix base done :=
 let initial:=completed_pixels E (Z.to_nat pix) in
 let prev:=if base =? 0 then initial else
   pixel_write E pix base (env_channels E) (fst initial) (snd initial) in
 pixel_write E pix (Z.min (env_rows E) (base+9)) done (fst prev) (snd prev).
Definition regs_match E pix ch rows vl (V I : list Z) : Prop :=
 forall j, 0<=j<vl ->
 (N.lane j V,N.lane j I) = pool_value E pix (ch+j) rows.
Definition row_match E pix row ch vl (V : list Z) : Prop :=
 forall j, 0<=j<vl -> N.lane j V = row_bits E pix row (ch+j).
Definition bounded_buffer (p n size : Z) : Prop :=
 0<p /\ 0<=n /\ 0<size /\ p+n*size<18446744073709551616.
(* C arguments are native unsigned size_t / pointer values.  This records
   their representation domain when lifting them into unrestricted Coq Z. *)
Definition native_values E : Prop :=
 Forall (fun x=>0<=x<18446744073709551616)
 [env_input E;env_offset E;env_stride E;env_output E;env_index E;
  env_input_inc E;env_output_inc E;env_index_inc E].
Definition pool_valid E : Prop :=
 (native_values E /\0<env_pixels E<18446744073709551616) /\
 0<env_rows E<18446744073709551616 /\
 0<env_channels E<18446744073709551616 /\
 bounded_buffer (env_fbase E) (Zlength(env_F E)) 4 /\
 bounded_buffer (env_pbase E) (Zlength(env_P E)) 8 /\
 bounded_buffer (env_obase E) (Zlength(env_O E)) 4 /\
 bounded_buffer (env_ibase E) (Zlength(env_I E)) 4 /\
 forall pix,0<=pix<env_pixels E ->
 table_at E pix=env_pbase E+8*table_ix E pix /\
 0<=table_ix E pix /\ table_ix E pix+env_rows E<=Zlength(env_P E) /\
 output_at E pix=env_obase E+4*output_ix E pix /\
 0<=output_ix E pix /\ output_ix E pix+env_channels E+3<=Zlength(env_O E) /\
 index_at E pix=env_ibase E+4*index_ix E pix /\
 0<=index_ix E pix /\ index_ix E pix+env_channels E+3<=Zlength(env_I E) /\
 forall row,0<=row<env_rows E ->
 row_at E pix row=env_fbase E+4*row_ix E pix row /\
 0<=row_ix E pix row /\ row_ix E pix row+env_channels E+3<=Zlength(env_F E) /\
 forall ch,0<=ch<env_channels E ->exists f, Znth (row_ix E pix row+ch) (env_F E) None=Some f.
Lemma row_bits_range : forall E pix row ch,0<=row_bits E pix row ch<4294967296.
Proof. intros;unfold row_bits;apply bits32_range. Qed.
Lemma row_candidate_valid : forall E pix ch row,cell_valid(row_candidate E pix ch row).
Proof. intros;split;[apply row_bits_range|unfold row_candidate;cbn [snd];unfold R.u32;apply Z.mod_pos_bound;lia]. Qed.
Lemma pool_scan_valid : forall xs x,
 Forall cell_valid xs -> cell_valid x ->cell_valid(bit_scan xs x).
Proof. induction xs;intros x H Hx;cbn [bit_scan];[assumption|]. inversion H as [|a0 xs0 Hv Hvs];subst. apply IHxs;[assumption|apply bit_step_valid;[assumption|exact (proj1 Hv)]]. Qed.
Lemma pool_value_valid : forall E pix ch r,0<r->cell_valid(pool_value E pix ch r).
Proof.
 intros E pix ch r Hr. unfold pool_value,row_candidates.
 assert (Hnat:exists n,Z.to_nat r=S n) by (destruct (Z.to_nat r) eqn:H;[lia|eauto]).
 destruct Hnat as [n Hn]. rewrite Hn. cbn [Zseq map pool_scan].
 apply pool_scan_valid.
 - apply Forall_forall;intros x H. apply in_map_iff in H. destruct H as [j [<- H]]. apply row_candidate_valid.
 - unfold initial_cell,cell_valid;cbn [fst snd];split;[apply row_bits_range|unfold R.u32;apply Z.mod_pos_bound;lia].
Qed.
Definition completed_output E pix := fst(completed_pixels E (Z.to_nat pix)).
Definition completed_index E pix := snd(completed_pixels E (Z.to_nat pix)).
Definition prefix_output E pix done := fst(channel_prefix E pix done).
Definition prefix_index E pix done := snd(channel_prefix E pix done).
Definition pool_u32 z := R.u32 z.

Definition written_output E pix done vl V :=
 patch_cells (prefix_output E pix done) (output_ix E pix+done) vl (map Some (R.rv_vse_f32_list vl V)).
Definition written_index E pix done vl V :=
 patch_cells (prefix_index E pix done) (index_ix E pix+done) vl (map Some (R.rv_vse_u32_list vl V)).
