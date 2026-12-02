From Coq Require Import ZArith Lia List.
From Qs8Rdsum Require Export NeonState.
Local Open Scope Z_scope.
Lemma e1_u64_bound : forall x,0<=e1_u64 x<=18446744073709551615.
Proof. intros;unfold e1_u64;pose proof(unsigned_Lastnbits_range x 64 ltac:(lia));change(0<=unsigned_last_nbits x 64<18446744073709551616)in H;lia. Qed.
Lemma e1_u64_in_range : forall x,0<=x<=18446744073709551615 ->e1_u64 x=x.
Proof. intros;unfold e1_u64;apply unsigned_last_nbits_eq;change(0<=x<18446744073709551616);lia. Qed.
Lemma e1_u64_add : forall a b,e1_u64(e1_u64 a+e1_u64 b)=e1_u64(a+b).
Proof. intros;unfold e1_u64;rewrite unsigned_unsigned_add_l by lia;rewrite unsigned_unsigned_add_r by lia;reflexivity. Qed.
Lemma e1_min252_range : forall r,0<=r ->0<=e1_min252 r<=252 /\ e1_min252 r<=r.
Proof. intros;unfold e1_min252;pose proof(Z.le_min_l r 252);pose proof(Z.le_min_r r 252);split;[split;[apply Z.min_glb;lia|assumption]|assumption]. Qed.
Lemma e1_done_initial : forall r,0<=r ->e1_done r(e1_min252 r)=0.
Proof. intros;unfold e1_done;rewrite Z.sub_diag;apply Z.min_r;pose proof(e1_min252_range r H);lia. Qed.
Lemma e1_done_finish : forall r cb,cb<=0 ->e1_done r cb=e1_min252 r.
Proof. intros;unfold e1_done;apply Z.min_l;lia. Qed.
Lemma e1_done_range : forall r cb,0<=r ->cb<=e1_min252 r ->0<=e1_done r cb<=252.
Proof. intros;pose proof(e1_min252_range r H);unfold e1_done;split;[apply Z.min_glb;lia|eapply Z.le_trans;[apply Z.le_min_l|lia]]. Qed.
Lemma e1_small_batch_needs_zero : forall rows r cb,0<r ->r<=rows ->0<cb<=6 ->((rows-r)mod 252)=0 ->(e1_min252 r-cb)mod 7=0 ->rows mod 7<>0.
Proof.
 intros rows r cb Hr Hrows Hcb Hprogress Hstep Hbad.
 
 pose proof(Z.div_mod(rows-r)252 ltac:(lia))as E1;rewrite Hprogress in E1.
 pose proof(Z.div_mod(e1_min252 r-cb)7 ltac:(lia))as E2;rewrite Hstep in E2.
 pose proof(Z.div_mod rows 7 ltac:(lia))as E3;rewrite Hbad in E3.
 unfold e1_min252 in E2;destruct(Z_le_gt_dec r 252);[rewrite Z.min_l in E2 by lia|rewrite Z.min_r in E2 by lia];lia.
Qed.
Lemma e1_min252_bounds : forall r,0<=r -> 0<=e1_min252 r<=252.
Proof. intros;unfold e1_min252;pose proof(Z.min_spec r 252);lia. Qed.
Lemma e1_quot252_bounds : forall r,0<=r -> 0<=r/252<=r.
Proof. intros;split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]. Qed.
Lemma e1_quot252_strict : forall r,0<r -> r/252<r.
Proof. intros;apply Z.div_lt_upper_bound;nia. Qed.
Lemma e1_ceil252_bounds : forall r,0<=r -> 0<=e1_ceil252 r<=r.
Proof.
 intros r Hr;unfold e1_ceil252;pose proof(e1_quot252_bounds r Hr).
 destruct(Z.eqb_spec(r mod 252)0);[lia|].
 assert(0<r)by(destruct(Z.eq_dec r 0);subst;[cbn in *;lia|lia]).
 pose proof(e1_quot252_strict r ltac:(lia));lia.
Qed.
Lemma e1_ceil252_zero : e1_ceil252 0=0.
Proof. reflexivity. Qed.
Lemma e1_ceil252_zero_iff : forall r,0<=r ->(e1_ceil252 r=0 <->r=0).
Proof.
 intros r Hr;split;[|intro;subst;reflexivity].
 unfold e1_ceil252;pose proof(Z.div_mod r 252 ltac:(lia));pose proof(Z.mod_pos_bound r 252 ltac:(lia));pose proof(e1_quot252_bounds r Hr).
 destruct(Z.eqb_spec(r mod 252)0);lia.
Qed.
Lemma e1_ceil252_small : forall r,0<r<=252 ->e1_ceil252 r=1.
Proof.
 intros r Hr;unfold e1_ceil252;pose proof(Z.div_mod r 252 ltac:(lia));pose proof(Z.mod_pos_bound r 252 ltac:(lia));pose proof(e1_quot252_bounds r ltac:(lia));destruct(Z.eqb_spec(r mod 252)0);lia.
Qed.
Lemma e1_ceil252_step : forall r,0<r ->e1_ceil252(Z.max 0(r-252))=e1_ceil252 r-1.
Proof.
 intros r Hr;destruct(Z_le_gt_dec r 252).
 - rewrite Z.max_l by lia;rewrite e1_ceil252_zero,e1_ceil252_small by lia;lia.
 - rewrite Z.max_r by lia.
   pose proof(Z.div_mod r 252 ltac:(lia))as E;pose proof(Z.mod_pos_bound r 252 ltac:(lia))as Hrem.
   pose proof(Z.div_mod(r-252)252 ltac:(lia))as E';pose proof(Z.mod_pos_bound(r-252)252 ltac:(lia))as Hrem'.
   assert(D:(r-252)/252=r/252-1)by lia;assert(R:(r-252)mod 252=r mod 252)by lia.
   unfold e1_ceil252;rewrite D,R;lia.
Qed.
Lemma e1_min252_remainder : forall r,0<=r ->r-e1_min252 r=Z.max 0(r-252).
Proof. intros;unfold e1_min252;destruct(Z_le_gt_dec r 252);[rewrite Z.min_l,Z.max_l by lia|rewrite Z.min_r,Z.max_r by lia];lia. Qed.
Lemma e1_rows_step : forall rows r,0<=r ->rows-Z.max 0(r-252)=rows-r+e1_min252 r.
Proof. intros;rewrite <-e1_min252_remainder by assumption;lia. Qed.
Lemma e1_progress_step : forall rows r,0<r ->e1_progress rows r ->e1_progress rows(Z.max 0(r-252)).
Proof.
 intros rows r Hr [E|E];[lia|].
 destruct(Z_le_gt_dec r 252).
 - rewrite Z.max_l by lia;left;reflexivity.
 - rewrite Z.max_r by lia;right;
   replace(rows-(r-252))with((rows-r)+252)by ring;rewrite Z.add_mod by lia;rewrite E;reflexivity.
Qed.
Print Assumptions e1_ceil252_zero_iff.
Print Assumptions e1_ceil252_small.
Print Assumptions e1_ceil252_step.
Print Assumptions e1_min252_remainder.
Print Assumptions e1_rows_step.
Print Assumptions e1_progress_step.

Print Assumptions e1_small_batch_needs_zero.
Print Assumptions e1_u64_add.
