(* The unpadded initial input row lies inside the original input footprint. *)
From Coq Require Import ZArith Lia.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
Local Open Scope Z_scope.
Lemma initial_input_address : forall F input zero weights params h n top start finish cn,
 input_domain F input zero weights params h n top start finish cn ->top<=start ->
 c04_u64(input+12*n*(2*start-top))=row_base input zero h n(2*start-top).
Proof.
 intros F input zero weights params h n top start finish cn HD Htop.
 unfold input_domain in HD.
 destruct HD as[HH[HN[HC[HT[HS[HY[HI[HZ[HW[HP[Hwi[Hwz[Hww Hwp]]]]]]]]]]]]].
 unfold footprint in HI;destruct HI as[HInput[Hcount HLimit]].
 clear HC HZ HW HP Hwi Hwz Hww Hwp Hcount.
 assert(Hrow:0<=2*start-top<h)by lia.
 unfold row_base.
 assert(EL:(2*start-top <? 0)=false)by(apply Z.ltb_ge;lia).
 assert(EH:(h <=? 2*start-top)=false)by(apply Z.leb_gt;lia).
 rewrite EL,EH;cbv beta iota zeta delta[orb].
 replace(input+12*(2*start-top)*n)with(input+12*n*(2*start-top))by ring.
 assert(Hmul:0<=n*(2*start-top))by(apply Z.mul_nonneg_nonneg;lia).
 assert(Hbound:n*(2*start-top)<=n*h)by(apply Z.mul_le_mono_nonneg_l;lia).
 replace(input+4*(3*h*n+3))with(input+12*(n*h)+12)in HLimit by ring.
 replace(input+12*n*(2*start-top))with(input+12*(n*(2*start-top)))by ring.
 unfold c04_u64;apply Z.mod_small;split;lia.
Qed.
Print Assumptions initial_input_address.
