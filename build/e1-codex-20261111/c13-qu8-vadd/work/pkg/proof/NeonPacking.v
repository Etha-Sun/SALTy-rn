From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized LaneBridge ListBridge.
Local Open Scope Z_scope.

Lemma c13_mod_word : forall x a q, 0<a -> 0<q ->
 ((x mod (a*256*q))/a) mod 256=(x/a) mod 256.
Proof.
 intros x a q Ha Hq.
 pose proof (Z.div_mod x (a*256*q) ltac:(nia)) as E.
 replace x with (x mod (a*256*q)+(x/(a*256*q)*256*q)*a) at 2 by nia.
 rewrite Z.div_add by lia.
 replace (x/(a*256*q)*256*q) with ((x/(a*256*q)*q)*256) by ring.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma c13_word_byte : forall x w j, 0<=j -> 8*(j+1)<=w ->
 ((x mod 2^w)/2^(8*j)) mod 256=(x/2^(8*j)) mod 256.
Proof.
 intros x w j Hj Hw.
 assert (E:2^w=2^(8*j)*256*2^(w-8*j-8)).
 { replace w with (8*j+8+(w-8*j-8)) at 1 by ring.
   rewrite !Z.pow_add_r by lia. reflexivity. }
 rewrite E. apply c13_mod_word; apply Z.pow_pos_nonneg; lia.
Qed.

Lemma c13_store32_byte : forall V j,
 Forall (fun x=>0<=x<=255) V -> Zlength V=8 -> 0<=j<4 ->
 Znth j (N.n_vst1_lane_u32 (N.n_vreinterpret_u32_u8 V) 0) 0=Znth j V 0.
Proof.
 intros V j HV Hl Hj.
 cbv beta delta [N.n_vst1_lane_u32 N.n_vreinterpret_u32_u8 N.bytes_of N.lane N.regcast N.regsplit].
 rewrite !Znth_vgen by lia.
 replace (32*0) with 0 by ring. rewrite Z.pow_0_r,Z.div_1_r.
 rewrite c13_word_byte by lia. symmetry.
 apply NF.regbits_lane; [lia | | lia].
 eapply Forall_impl; [|exact HV]. intros x Hx. change (0<=x<256). cbn in Hx. lia.
Qed.
Lemma c13_store16_byte : forall V j,
 Forall (fun x=>0<=x<=255) V -> Zlength V=8 -> 0<=j<2 ->
 Znth j (N.n_vst1_lane_u16 (N.n_vreinterpret_u16_u8 V) 0) 0=Znth j V 0.
Proof.
 intros V j HV Hl Hj.
 cbv beta delta [N.n_vst1_lane_u16 N.n_vreinterpret_u16_u8 N.bytes_of N.lane N.regcast N.regsplit].
 rewrite !Znth_vgen by lia.
 replace (16*0) with 0 by ring. rewrite Z.pow_0_r,Z.div_1_r.
 rewrite c13_word_byte by lia. symmetry.
 apply NF.regbits_lane; [lia | | lia].
 eapply Forall_impl; [|exact HV]. intros x Hx. change (0<=x<256). cbn in Hx. lia.
Qed.

Lemma c13_ext_prefix_lane : forall V W d j, 0<=d<=8 -> 0<=j<8-d ->
 Znth j (N.n_vext_u8 V W d) 0=Znth (j+d) V 0.
Proof.
 intros V W d j Hd Hj. unfold N.n_vext_u8,N.n_vext_s8,N.lane.
 rewrite Znth_vgen by lia.
 assert (j+d <? 8=true) as E by (apply Z.ltb_lt; lia). rewrite E. reflexivity.
Qed.

Lemma c13_bytes_intro : forall L,
 (forall j, 0<=j<Zlength L -> 0<=Znth j L 0<=255) ->
 Forall (fun x=>0<=x<=255) L.
Proof.
 intros L H. apply Forall_forall. intros x Hx.
 destruct (In_nth L x 0 Hx) as [i [Hi Ei]].
 specialize (H (Z.of_nat i) ltac:(rewrite Zlength_correct; lia)).
 unfold Znth in H. rewrite Nat2Z.id in H. rewrite Ei in H. exact H.
Qed.
Lemma c13_ext_length : forall V W d, Zlength (N.n_vext_u8 V W d)=8.
Proof. intros. unfold N.n_vext_u8,N.n_vext_s8. apply Zlength_vgen; lia. Qed.
Lemma c13_ext_bytes : forall V W d,
 Forall (fun x=>0<=x<=255) V -> Forall (fun x=>0<=x<=255) W ->
 Zlength V=8 -> Zlength W=8 -> 0<=d<=8 ->
 Forall (fun x=>0<=x<=255) (N.n_vext_u8 V W d).
Proof.
 intros V W d HV HW Hvl Hwl Hd. apply c13_bytes_intro.
 intros j Hj. rewrite c13_ext_length in Hj.
 unfold N.n_vext_u8,N.n_vext_s8,N.lane. rewrite Znth_vgen by lia.
 destruct (Z.ltb_spec (j+d) 8).
 - apply c13_bytes_lane; [exact HV|lia].
 - apply c13_bytes_lane; [exact HW|lia].
Qed.

(* Composition of the original C tail stores, not an intrinsic contract. *)
Definition c13_neon_tail_bytes (V:list Z) (n:Z) :=
 let P4 := if Z.land n 4 =? 0 then nil else N.n_vst1_lane_u32 (N.n_vreinterpret_u32_u8 V) 0 in
 let V4 := if Z.land n 4 =? 0 then V else N.n_vext_u8 V V 4 in
 let P2 := if Z.land n 2 =? 0 then nil else N.n_vst1_lane_u16 (N.n_vreinterpret_u16_u8 V4) 0 in
 let V2 := if Z.land n 2 =? 0 then V4 else N.n_vext_u8 V4 V4 2 in
 let P1 := if Z.land n 1 =? 0 then nil else N.n_vst1_lane_u8 V2 0 in
 P4++P2++P1.

Lemma c13_store32_length : forall V, Zlength (N.n_vst1_lane_u32 V 0)=4.
Proof. intros. unfold N.n_vst1_lane_u32,N.bytes_of. apply Zlength_vgen; lia. Qed.
Lemma c13_store16_length : forall V, Zlength (N.n_vst1_lane_u16 V 0)=2.
Proof. intros. unfold N.n_vst1_lane_u16,N.bytes_of. apply Zlength_vgen; lia. Qed.
Lemma c13_store8_length : forall V, Zlength (N.n_vst1_lane_u8 V 0)=1.
Proof. reflexivity. Qed.

Ltac c13_pack_len := repeat first
 [rewrite c13_store32_length | rewrite c13_store16_length | rewrite c13_store8_length
 |rewrite Zlength_app | rewrite Zlength_vgen by lia
 |rewrite Zlength_cons | rewrite Zlength_nil].

Ltac c13_pack_hlen H := repeat first
 [rewrite c13_store32_length in H | rewrite c13_store16_length in H | rewrite c13_store8_length in H
 |rewrite Zlength_app in H | rewrite Zlength_vgen in H by lia
 |rewrite Zlength_cons in H | rewrite Zlength_nil in H].

Lemma c13_neon_tail_values : forall V n,
 Forall (fun x=>0<=x<=255) V -> Zlength V=8 -> 0<=n<8 ->
 c13_neon_tail_bytes V n=sublist 0 n V.
Proof.
 intros V n HV Hl Hn.
 assert (H4:Forall (fun x=>0<=x<=255) (N.n_vext_u8 V V 4))
   by (apply c13_ext_bytes; auto; lia).
 assert (H2:Forall (fun x=>0<=x<=255) (N.n_vext_u8 V V 2))
   by (apply c13_ext_bytes; auto; lia).
 assert (H42:Forall (fun x=>0<=x<=255)
   (N.n_vext_u8 (N.n_vext_u8 V V 4) (N.n_vext_u8 V V 4) 2))
   by (apply c13_ext_bytes; auto; rewrite ?c13_ext_length; lia).
 assert (Hcase:n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7) by lia.
 destruct Hcase as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst n;
 unfold c13_neon_tail_bytes;
 cbn -[N.n_vst1_lane_u32 N.n_vst1_lane_u16 N.n_vst1_lane_u8
   N.n_vreinterpret_u32_u8 N.n_vreinterpret_u16_u8 N.n_vext_u8 sublist]; rewrite ?app_nil_r.
 all: apply c13_list_ext.
 all: try reflexivity.
 all: try solve [rewrite (Zlength_sublist_Z V 0 _) by lia; c13_pack_len; lia].
 all: intros j Hj; c13_pack_len; c13_pack_hlen Hj.
 all: assert (Hjcase:j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6) by lia.
 all: destruct Hjcase as [H|[H|[H|[H|[H|[H|H]]]]]]; subst j; try lia.
 all: repeat first
 [progress c13_pack_len
 |rewrite app_Znth1 by (c13_pack_len; lia)
 |rewrite app_Znth2 by (c13_pack_len; lia)
 |rewrite c13_store32_byte by (auto; lia)
 |rewrite c13_store16_byte by (auto; rewrite ?c13_ext_length; lia)
 |rewrite c13_ext_prefix_lane by lia
 |rewrite Znth_sublist0 by lia].
 all: try reflexivity.
 all: unfold N.n_vst1_lane_u8,N.lane; cbn [Znth];
   rewrite ?c13_ext_prefix_lane by lia; reflexivity.
Qed.

Print Assumptions c13_mod_word.
Print Assumptions c13_word_byte.
Print Assumptions c13_store32_byte.
Print Assumptions c13_store16_byte.
Print Assumptions c13_ext_prefix_lane.
Print Assumptions c13_bytes_intro.
Print Assumptions c13_ext_length.
Print Assumptions c13_ext_bytes.
Print Assumptions c13_neon_tail_values.
Print Assumptions c13_store32_length.
Print Assumptions c13_store16_length.
Print Assumptions c13_store8_length.
