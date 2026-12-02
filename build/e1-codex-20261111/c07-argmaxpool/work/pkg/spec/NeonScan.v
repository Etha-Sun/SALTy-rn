From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts NeonPoolEnv BitPool VectorLanes.
Module N:=NeonLib. Module R:=RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma a_rep_lane : forall x j,0<=j<4->N.lane j(a_rep x)=R.u32 x.
Proof. intros;unfold a_rep,N.n_vdupq_n_u32,N.rep,N.lane;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma a_rep_add_one : forall x,N.n_vaddq_u32(a_rep x)(a_rep 1)=a_rep(x+1).
Proof.
 intros;unfold a_rep,N.n_vaddq_u32,N.n_vdupq_n_u32,N.map2,N.rep.
 apply ngen_ext;intros j Hj. unfold N.lane. rewrite !Znth_ngen by lia.
 unfold N.w32. change(((x mod 4294967296)+1)mod 4294967296=(x+1)mod 4294967296).
 apply Z.add_mod_idemp_l;lia.
Qed.
Lemma pool_scan_as_all : forall a xs,pool_scan(a::xs)=bit_scan(a::xs)(initial_cell a).
Proof. intros;cbn [pool_scan bit_scan];rewrite first_cell_no_update;reflexivity. Qed.
Lemma pool_scan_rejects_member : forall xs x,In x xs ->ordered_gt(fst x)(fst(pool_scan xs))=false.
Proof. intros xs x H;destruct xs as[|a xs];[contradiction|rewrite pool_scan_as_all;apply bit_scan_contains_reject;assumption]. Qed.
Lemma pool_value_rejects_row : forall E pix ch r row,0<=row<r ->
 ordered_gt(row_bits E pix row ch)(fst(pool_value E pix ch r))=false.
Proof.
 intros E pix ch r row HR.
 change(ordered_gt(fst(row_candidate E pix ch row))(fst(pool_scan(row_candidates E pix ch r)))=false).
 apply pool_scan_rejects_member. unfold row_candidates. apply in_map.
 assert(HI:In(nth(Z.to_nat row)(Zseq 0(Z.to_nat r))0)(Zseq 0(Z.to_nat r))).
 { apply nth_In;rewrite length_zseq;lia. }
 rewrite nth_zseq in HI by lia. rewrite Z2Nat.id in HI by lia.
 replace(0+row)with row in HI by lia;exact HI.
Qed.
Lemma bit_step_index_mod : forall old x idx,bit_step old(x,R.u32 idx)=bit_step old(x,idx).
Proof.
 intros;unfold bit_step;cbn [fst snd]. destruct(ordered_gt x(fst old));[unfold R.u32;rewrite Z.mod_mod by lia;reflexivity|reflexivity].
Qed.
Lemma neon_observed_update : forall E pix ch r row active V I X idx,
 0<r ->0<=active<=4 ->regs_match E pix ch r active V I ->row_match E pix row ch active X ->
 forall j,0<=j<active ->
 (N.lane j(N.n_vbslq_f32(N.n_vcgtq_f32 X V)X V),
  N.lane j(N.n_vbslq_u32(N.n_vcgtq_f32 X V)(a_rep idx)I))=
 bit_step(pool_value E pix(ch+j)r)(row_bits E pix row(ch+j),idx).
Proof.
 intros E pix ch r row active V I X idx Hr HA HV HX j Hj.
 pose proof(pool_value_valid E pix(ch+j)r Hr)as Hvalid.
 assert(Hcur:cell_valid(N.lane j V,N.lane j I))by(rewrite HV by assumption;assumption).
 assert(Hxr:0<=N.lane j X<4294967296)by(rewrite HX by assumption;apply row_bits_range).
 assert(Hir:0<=N.lane j(a_rep idx)<4294967296)by(rewrite a_rep_lane by lia;unfold R.u32;apply Z.mod_pos_bound;lia).
 rewrite neon_update_lane by(try lia;assumption).
 rewrite neon_bit_step_correct by assumption.
 rewrite HV,HX by assumption. rewrite a_rep_lane by lia.
 apply bit_step_index_mod.
Qed.
Lemma a_register_update : forall E pix base ch n active V I X,
 0<=base<env_rows E ->1<=n ->0<=active<=4 ->
 a_regs E pix base ch n active V I ->row_match E pix(a_row E base n)ch active X ->
 a_regs E pix base ch(n+1)active
 (N.n_vbslq_f32(N.n_vcgtq_f32 X V)X V)
 (N.n_vbslq_u32(N.n_vcgtq_f32 X V)(a_rep(base+n))I).
Proof.
 intros E pix base ch n active V I X HB Hn HA HV HX.
 unfold a_regs in HV|-*. assert(Hr:0<Z.min(env_rows E)(base+n))by(apply Z.min_glb_lt;lia).
 intros j Hj. rewrite(neon_observed_update E pix ch (Z.min(env_rows E)(base+n))(a_row E base n)active V I X (base+n)Hr HA HV HX j Hj).
 destruct(Z_lt_ge_dec(base+n)(env_rows E))as[Hreal|Hpad].
 - assert(Hrow:a_row E base n=base+n)by(unfold a_row;destruct(Z.ltb_spec n(env_rows E-base));lia).
   rewrite Hrow,!Z.min_r by lia. replace(base+(n+1))with(base+n+1)by lia.
   rewrite pool_value_step by lia;unfold row_candidate;symmetry;apply bit_step_index_mod.
 - assert(Hrow:a_row E base n=base)by(unfold a_row;destruct(Z.ltb_spec n(env_rows E-base));lia).
   rewrite Hrow,!Z.min_l by lia. unfold bit_step;cbn [fst snd].
   rewrite(pool_value_rejects_row E pix(ch+j)(env_rows E)base HB). reflexivity.
Qed.
