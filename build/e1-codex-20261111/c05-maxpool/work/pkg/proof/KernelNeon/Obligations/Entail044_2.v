From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts PassFacts KernelFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_44_2 : test_neon_entail_wit_44_2.
Proof.
 unfold test_neon_entail_wit_44_2;right;k_intro;idtac.
 change sizeof(FLOAT)with(4:Z)in *.
 assert(HcCases:first_c=0\/first_c=1\/first_c=2\/first_c=3)by lia.
 assert(Hc:first_c=3).
 { destruct HcCases as[Hc|[Hc|[Hc|Hc]]];subst first_c;
 repeat match goal with H:Z.land _ _ =0 |- _=>progress cbv in H
 |H:Z.land _ _ <>0 |- _=>progress cbv in H end;try contradiction;lia. }
 subst first_c;Exists 0.
 pose proof(mp_extra_groups_nonnegative kernel_elements_pre)as Hextra.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 rewrite mp_k_after_initial;unfold mp_remaining.
 assert(Ek:(9<?kernel_elements_pre)=false)by(apply Z.ltb_ge;lia);rewrite Ek.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1 HG)as Hnd;pose proof(proj2(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HO end.
 match goal with H:output=mp_output_at _ _ _ |- _=>rewrite <-H in HO end.
 assert(Hwin:mp_write_window W first_o 3).
 { match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 set(f:=fun j=>mp_after_groups F PT input input_offset kernel_elements_pre 0(channels_pre-3+j)lo hi).
 rewrite(c05_store_low V f ltac:(intros j Hj;match goal with HA:mp_neon_active _ _ _ _ _ _ _ _ _ _ V |- _=>apply HA;lia end)).
 rewrite(c05_store_lane_high V f ltac:(match goal with HA:mp_neon_active _ _ _ _ _ _ _ _ _ _ V |- _=>apply HA;lia end)).
 sepcon_assoc_change.
 sep_apply(FloatArray.full_merge_to_full first_o 2 3(vgen 2 f)(vgen 1(fun j=>f(2+j)))ltac:(lia)).
 change(vgen 2 f++vgen 1(fun j=>f(2+j)))with(vgen 3 f).
 change(3-2-1)with(0:Z);rewrite FloatArray.undef_full_empty.
 unfold mp_write_rest;change(Z.to_nat 3)with 3%nat.
 match goal with |- context[mp_out(mp_addr_pop_window W first_o 3)?Omap]=>
 pose proof(mp_out_window_writeback 3 W Omap first_o f Hnd Hwin)as Hback;
 assert(Eupdate:mp_write_n Omap first_o 3 f=
 mp_pass_complete F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre channels_pre 0 lo hi)by
 (unfold f;match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end;
 replace 3%nat with(Z.to_nat(channels_pre-(channels_pre-3)))by(replace(channels_pre-(channels_pre-3))with(3:Z)by ring;reflexivity);
 apply c05_pass_tail_update;lia)end.
 change(Z.of_nat 3)with(3:Z)in Hback.
 sepcon_assoc_change;sep_apply Hback;rewrite Eupdate.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_44_2.
