Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
 subst batch; simpl Z.land in *; try congruence.
 all: try change (Z.quot 12 4) with 3 in *.
 all: try change (Z.quot 8 4) with 2 in *.
 all: try change (Z.quot 4 4) with 1 in *.
 match goal with H:mul_len _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as [HX HY].
 assert(HLA:n_vld1q_f32_mix_rel k (some_all X) R).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 assert(HLB:n_vld1q_f32_mix_rel k (some_all Y) R_2).
 { replace k with(Z.quot batch_pre 4-3)by lia;assumption. }
 set (LO := n_vst1_f32 (n_vget_low_f32 R_3)).
 set (HI := n_vst1_lane_f32 (n_vget_high_f32 R_3) 0).
 assert (HV : mul_related ((k+2)+1) X Y ((O_2++LO)++HI)).
 { rewrite <- app_assoc. unfold LO,HI. rewrite store3_slice.
   replace ((k+2)+1) with (k+3) by lia.
   eapply append_neon with (A:=R) (B:=R_2) (R:=R_3);try eassumption;try lia. }
 fsep_apply (all_to_input input_a_pre (Z.quot batch_pre 4+3) X).
 fsep_apply (all_to_input input_b_pre (Z.quot batch_pre 4+3) Y).
 replace output with(output_pre+k*4)by lia.
 fsep_apply (merge_output output_pre k 2 O_2 LO ltac:(lia) ltac:(lia)).
 replace(output_pre+k*4+2*4)with(output_pre+(k+2)*4)by lia.
 fsep_apply (merge_output output_pre (k+2) 1 (O_2++LO) HI ltac:(lia) ltac:(lia)).
 replace(Z.quot batch_pre 4)with((k+2)+1)by lia.
 Exists ((O_2++LO)++HI).
 all: try rewrite FloatArray.undef_full_empty; entailer!;lia.
Qed.
