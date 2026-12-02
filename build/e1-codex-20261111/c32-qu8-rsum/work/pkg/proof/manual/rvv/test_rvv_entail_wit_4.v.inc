Proof. unfold test_rvv_entail_wit_4;left;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
try rewrite (unsigned_last_nbits_eq (iters-1)64) in * by (cbn;lia).
assert (Hexit:iters=1) by lia;subst iters.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r,?Z.add_0_r in *;rvv_constants.
assert (Hload0:rv_vle_u8_list @N@ (sublist (input-input_pre) (batch_pre+15) A)=(rs_win (batch_pre-batch+@248N@) @N@ A)).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload0.
pose proof (rvv_add_facts @N@ W0 (rs_win (batch_pre-batch+@244N@) @N@ A) 15555 ltac:(lia) ltac:(assumption)
 (rs_win_length A (batch_pre-batch+@244N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 ltac:(assumption) (rs_bound_win 255 A (batch_pre-batch+@244N@) @N@ HA)) as [HB0a HS0a].
assert (HL0a:Zlength (rv_vwaddu16_8_list @N@ W0 (rs_win (batch_pre-batch+@244N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
pose proof (rvv_add_facts @N@ (rv_vwaddu16_8_list @N@ W0 (rs_win (batch_pre-batch+@244N@) @N@ A)) (rs_win (batch_pre-batch+@248N@) @N@ A) 15810 ltac:(lia) HL0a
 (rs_win_length A (batch_pre-batch+@248N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 HB0a (rs_bound_win 255 A (batch_pre-batch+@248N@) @N@ HA)) as [HB0b HS0b].
set (R0:=(rv_vwaddu16_8_list @N@ (rv_vwaddu16_8_list @N@ W0 (rs_win (batch_pre-batch+@244N@) @N@ A)) (rs_win (batch_pre-batch+@248N@) @N@ A))) in *.
assert (HL0:Zlength R0=@N@) by (unfold R0,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HB0:rs_bound 65535 R0) by (apply (rs_bound_weaken 16065 65535 R0);[lia|exact HB0b]).
assert (Hload1:rv_vle_u8_list @N@ (sublist ((input+@N@)-input_pre) (batch_pre+15) A)=(rs_win ((batch_pre-batch+@248N@)+@N@) @N@ A)).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload1.
pose proof (rvv_add_facts @N@ W1 (rs_win ((batch_pre-batch+@244N@)+@N@) @N@ A) 15555 ltac:(lia) ltac:(assumption)
 (rs_win_length A ((batch_pre-batch+@244N@)+@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch+@244N@)+@N@) @N@ HA)) as [HB1a HS1a].
assert (HL1a:Zlength (rv_vwaddu16_8_list @N@ W1 (rs_win ((batch_pre-batch+@244N@)+@N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
pose proof (rvv_add_facts @N@ (rv_vwaddu16_8_list @N@ W1 (rs_win ((batch_pre-batch+@244N@)+@N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@N@) @N@ A) 15810 ltac:(lia) HL1a
 (rs_win_length A ((batch_pre-batch+@248N@)+@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 HB1a (rs_bound_win 255 A ((batch_pre-batch+@248N@)+@N@) @N@ HA)) as [HB1b HS1b].
set (R1:=(rv_vwaddu16_8_list @N@ (rv_vwaddu16_8_list @N@ W1 (rs_win ((batch_pre-batch+@244N@)+@N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@N@) @N@ A))) in *.
assert (HL1:Zlength R1=@N@) by (unfold R1,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HB1:rs_bound 65535 R1) by (apply (rs_bound_weaken 16065 65535 R1);[lia|exact HB1b]).
assert (Hload2:rv_vle_u8_list @N@ (sublist ((input+@2N@)-input_pre) (batch_pre+15) A)=(rs_win ((batch_pre-batch+@248N@)+@2N@) @N@ A)).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload2.
pose proof (rvv_add_facts @N@ W2 (rs_win ((batch_pre-batch+@244N@)+@2N@) @N@ A) 15555 ltac:(lia) ltac:(assumption)
 (rs_win_length A ((batch_pre-batch+@244N@)+@2N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch+@244N@)+@2N@) @N@ HA)) as [HB2a HS2a].
assert (HL2a:Zlength (rv_vwaddu16_8_list @N@ W2 (rs_win ((batch_pre-batch+@244N@)+@2N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
pose proof (rvv_add_facts @N@ (rv_vwaddu16_8_list @N@ W2 (rs_win ((batch_pre-batch+@244N@)+@2N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@2N@) @N@ A) 15810 ltac:(lia) HL2a
 (rs_win_length A ((batch_pre-batch+@248N@)+@2N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 HB2a (rs_bound_win 255 A ((batch_pre-batch+@248N@)+@2N@) @N@ HA)) as [HB2b HS2b].
set (R2:=(rv_vwaddu16_8_list @N@ (rv_vwaddu16_8_list @N@ W2 (rs_win ((batch_pre-batch+@244N@)+@2N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@2N@) @N@ A))) in *.
assert (HL2:Zlength R2=@N@) by (unfold R2,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HB2:rs_bound 65535 R2) by (apply (rs_bound_weaken 16065 65535 R2);[lia|exact HB2b]).
assert (Hload3:rv_vle_u8_list @N@ (sublist ((input+@3N@)-input_pre) (batch_pre+15) A)=(rs_win ((batch_pre-batch+@248N@)+@3N@) @N@ A)).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload3.
pose proof (rvv_add_facts @N@ W3 (rs_win ((batch_pre-batch+@244N@)+@3N@) @N@ A) 15555 ltac:(lia) ltac:(assumption)
 (rs_win_length A ((batch_pre-batch+@244N@)+@3N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch+@244N@)+@3N@) @N@ HA)) as [HB3a HS3a].
assert (HL3a:Zlength (rv_vwaddu16_8_list @N@ W3 (rs_win ((batch_pre-batch+@244N@)+@3N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
pose proof (rvv_add_facts @N@ (rv_vwaddu16_8_list @N@ W3 (rs_win ((batch_pre-batch+@244N@)+@3N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@3N@) @N@ A) 15810 ltac:(lia) HL3a
 (rs_win_length A ((batch_pre-batch+@248N@)+@3N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)
 HB3a (rs_bound_win 255 A ((batch_pre-batch+@248N@)+@3N@) @N@ HA)) as [HB3b HS3b].
set (R3:=(rv_vwaddu16_8_list @N@ (rv_vwaddu16_8_list @N@ W3 (rs_win ((batch_pre-batch+@244N@)+@3N@) @N@ A)) (rs_win ((batch_pre-batch+@248N@)+@3N@) @N@ A))) in *.
assert (HL3:Zlength R3=@N@) by (unfold R3,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HB3:rs_bound 65535 R3) by (apply (rs_bound_weaken 16065 65535 R3);[lia|exact HB3b]).
pose proof (rs_prefix_four A (batch_pre-batch+@244N@) @N@ ltac:(lia) ltac:(lia)) as HPold.
pose proof (rs_prefix_four A (batch_pre-batch+@248N@) @N@ ltac:(lia) ltac:(lia)) as HPnew.
rvv_constants.
replace ((batch_pre-batch+@244N@)+@4N@) with (batch_pre-batch+@248N@) in HPold by ring.
replace ((batch_pre-batch+@248N@)+@4N@) with (batch_pre-batch+@252N@) in HPnew by ring.
rvv_constants.
assert (Hsum:rs_pref A (batch_pre-batch)+rs_sum R0+rs_sum R1+rs_sum R2+rs_sum R3=rs_pref A (batch_pre-batch+@252N@)).
{ rvv_constants;rewrite HS0b,HS1b,HS2b,HS3b,HS0a,HS1a,HS2a,HS3a;lia. }
assert (HV:Forall (fun W=>Zlength W=@N@ /\ rs_bound 65535 W) [R0;R1;R2;R3]).
{ apply Forall_cons;[split;[exact HL0|exact HB0]|].
  apply Forall_cons;[split;[exact HL1|exact HB1]|].
  apply Forall_cons;[split;[exact HL2|exact HB2]|].
  apply Forall_cons;[split;[exact HL3|exact HB3]|]. apply Forall_nil. }
rewrite !Znth0_cons.
remember (rv_vwredsumu_val @N@ R3 (rv_vwredsumu_val @N@ R2 (rv_vwredsumu_val @N@ R1 (rv_vwredsumu_val @N@ R0 (Znth 0 C_3 0))))) as S eqn:HSvalue in *.
pose proof (rvv_reduce4_sum @N@ R0 R1 R2 R3 (Znth 0 C_3 0) HV) as HR.
rewrite <- HSvalue in HR.
assert (HM:rs_mod S=rs_mod(rs_pref A (batch_pre-(batch-@252N@)))).
{ rewrite HR.
  replace (Znth 0 C_3 0+rs_sum R0+rs_sum R1+rs_sum R2+rs_sum R3) with (Znth 0 C_3 0+(rs_sum R0+rs_sum R1+rs_sum R2+rs_sum R3)) by ring.
  transitivity (rs_mod(rs_pref A (batch_pre-batch)+(rs_sum R0+rs_sum R1+rs_sum R2+rs_sum R3))).
  - apply rs_mod_replace_left;assumption.
  - f_equal;replace (batch_pre-(batch-@252N@)) with (batch_pre-batch+@252N@) by ring;lia. }
Exists (S::T_25). rewrite Zlength_cons,Znth0_cons.
clear HSvalue.
clear dependent R0;clear dependent R1;clear dependent R2;clear dependent R3.
clear HS0a HS1a HS2a HS3a HB0a HB1a HB2a HB3a HL0a HL1a HL2a HL3a.
entailer_with ltac:(assumption || reflexivity || lia).
Qed.
