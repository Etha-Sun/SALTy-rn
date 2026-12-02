Local Open Scope Z_scope.
Definition witness_map : RDMap := fun p=>if andb (Z.leb 4096 p) (Z.ltb p 4112) then Some 0 else None.
Definition witness_read_state : model := mk_Lstate (fun p=>if andb (Z.leb 4096 p) (Z.ltb p 4112) then value 0 else Noperm) Sets.full ∅.
Lemma witness_read_good : rd_mem witness_map witness_read_state /\ good witness_read_state.
Proof.
 split;[|unfold good,witness_read_state;cbn;split;reflexivity].
 unfold rd_mem,witness_read_state;cbn;split;[reflexivity|];split;[reflexivity|].
 unfold rd_cells,witness_map;intro p.
 destruct(andb (Z.leb 4096 p) (Z.ltb p 4112))eqn:E;[|reflexivity].
 apply andb_true_iff in E;destruct E as[A B];apply Z.leb_le in A;apply Z.ltb_lt in B.
 split;[change(p>=0 /\ p<=18446744073709551615);lia|].
 split;[lia|];exists 0;split;[apply Byte.eqm_refl|reflexivity].
Qed.
Lemma witness_present : forall p,4096<=p<4112 ->rd_present witness_map p.
Proof.
 intros p Hp;unfold rd_present,witness_map;exists 0.
 assert(A:(4096<=?p)=true)by(apply Z.leb_le;lia).
 assert(B:(p<?4112)=true)by(apply Z.ltb_lt;lia).
 rewrite A,B;reflexivity.
Qed.
Lemma witness_get : forall p,rd_get witness_map p=0.
Proof. intros;unfold rd_get,witness_map;destruct(andb (Z.leb 4096 p) (Z.ltb p 4112));reflexivity. Qed.
Lemma min_vsl_ok : forall N,0<N -> vsl_ok N (fun a=>Z.min a N).
Proof.
 intros N HN a Ha;unfold vsetvl_rel.
 destruct(Z_le_gt_dec a N).
 - left;rewrite Z.min_l by lia;auto.
 - rewrite Z.min_r by lia;right.
   destruct(Z_lt_ge_dec a (2*N));[left|right];lia.
Qed.
Ltac witness_disj :=
 let x:=fresh "address" in intro x;
 cbv [witness_read_state merge single_byte_mem empty_mem addr_eqb];
 repeat match goal with |- context[Z.eqb x ?c] => destruct(Z.eqb x c)eqn:? end;
 repeat match goal with H:(_ =? _) = true |- _ => apply Z.eqb_eq in H;subst end;
 cbn;try tauto;try congruence;try lia;
 repeat match goal with |- context[if ?b then _ else _]=>destruct b eqn:? end;
 cbn;first[tauto|congruence|lia].

Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
 destruct witness_read_good as[HR GR].
 assert(R:forall p,8192<=p<=12291 ->0<=p<=addr_max_unsigned).
 { intros;change(0<=p<=18446744073709551615);lia. }
 destruct(sc_good 8192 0)as[s1[H1[G1 M1]]];[apply R;lia|lia|].
 destruct(sc_good 8193 0)as[s2[H2[G2 M2]]];[apply R;lia|lia|].
 destruct(sc_good 8194 0)as[s3[H3[G3 M3]]];[apply R;lia|lia|].
 destruct(sc_good 8195 0)as[s4[H4[G4 M4]]];[apply R;lia|lia|].
 destruct(sc_good 12288 0)as[s5[H5[G5 M5]]];[apply R;lia|lia|].
 destruct(sc_good 12289 0)as[s6[H6[G6 M6]]];[apply R;lia|lia|].
 destruct(sc_good 12290 0)as[s7[H7[G7 M7]]];[apply R;lia|lia|].
 destruct(sc_good 12291 0)as[s8[H8[G8 M8]]];[apply R;lia|lia|].
 destruct(good_sep _ _ s1 s2 H1 H2 G1 G2 ltac:(rewrite M1, M2;disj))as[s12[H12[G12 M12]]].
 destruct(good_sep _ _ s12 s3 H12 H3 G12 G3 ltac:(rewrite M12, M1, M2, M3;disj))as[s123[H123[G123 M123]]].
 destruct(good_sep _ _ s123 s4 H123 H4 G123 G4 ltac:(rewrite M123, M12, M1, M2, M3, M4;disj))as[s1234[H1234[G1234 M1234]]].
 assert(I1234:IntArray.full 8192 1 (0::nil) s1234).
 { exact(int_zero_bytes 8192 ltac:(reflexivity) s1234 H1234). }
 destruct(good_sep _ _ s5 s6 H5 H6 G5 G6 ltac:(rewrite M5, M6;disj))as[s56[H56[G56 M56]]].
 destruct(good_sep _ _ s56 s7 H56 H7 G56 G7 ltac:(rewrite M56, M5, M6, M7;disj))as[s567[H567[G567 M567]]].
 destruct(good_sep _ _ s567 s8 H567 H8 G567 G8 ltac:(rewrite M567, M56, M5, M6, M7, M8;disj))as[s5678[H5678[G5678 M5678]]].
 assert(I5678:IntArray.full 12288 1 (0::nil) s5678).
 { exact(int_zero_bytes 12288 ltac:(reflexivity) s5678 H5678). }
 destruct(good_sep _ _ witness_read_state s1234 HR I1234 GR G1234 ltac:(rewrite M1234,M123,M12,M1,M2,M3,M4;witness_disj))as[sL[HL[GL ML]]].
 destruct(good_sep _ _ sL s5678 HL I5678 GL G5678 ltac:(rewrite ML,M1234,M123,M12,M1,M2,M3,M4,M5678,M567,M56,M5,M6,M7,M8;witness_disj))as[s[Hs[Gs Ms]]].
 exists 12288,8192,4104,16,4096,1,1,(fun a=>Z.min a 32),(0::nil),witness_map,s.
 do 10 (split;[cbn;lia|]).
 split;[unfold e1_C005;split;[lia|constructor;[cbn;lia|constructor]]|].
 split;[intros r c Hr Hc;apply witness_present;unfold e1_row_address;lia|].
 split.
 - right;split;[lia|];split.
   + intros j Hj;apply witness_present;cbn in Hj;lia.
   + intros;apply witness_get.
 - split;[apply min_vsl_ok;lia|exact Hs].
Qed.
Print Assumptions equivalent_pre_nonempty.
