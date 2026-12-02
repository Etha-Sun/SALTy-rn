From Coq Require Import ZArith Lia.
Require Import GroupGeometry.
Local Open Scope Z_scope.
Lemma positive_four_C : forall k,0<=k ->k<>0 ->Z.rem k 4=0 ->4<=k.
Proof. intros k HK HNZ HR. pose proof(Z.quot_rem k 4 ltac:(lia)) as E;rewrite HR in E;lia. Qed.
Lemma weight_groups_main_C : forall n nc total todo,
 0<nc ->nc<=n ->0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->todo>=8 ->
 (0<=Z.quot(n-nc)8*(Z.quot total 4+1)+1+Z.quot(total-todo)4<Z.quot(n+7)8*(Z.quot total 4+1)) /\
 (0<=Z.quot(n-nc)8*(Z.quot total 4+1)+1+Z.quot(total-todo)4+1<Z.quot(n+7)8*(Z.quot total 4+1)) /\
 total-todo=4*Z.quot(total-todo)4.
Proof.
 intros n nc total todo HN HNN HR HRT HTM HRM HB.
 pose proof(weight_group_C n nc total todo 0 HN HNN HR HRT HTM HRM ltac:(lia) ltac:(lia)) as H0.
 pose proof(weight_group_C n nc total todo 1 HN HNN HR HRT HTM HRM ltac:(lia) ltac:(lia)) as H1.
 rewrite Z.add_0_r in H0. split;[exact H0|].
 split;[exact H1|].
 now apply byte_delta_C.
Qed.
Lemma weight_groups_tail_C : forall n nc total todo,
 0<nc ->nc<=n ->0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->todo<>0 ->
 (0<=Z.quot(n-nc)8*(Z.quot total 4+1)+1+Z.quot(total-todo)4<Z.quot(n+7)8*(Z.quot total 4+1)) /\
 total-todo=4*Z.quot(total-todo)4.
Proof.
 intros n nc total todo HN HNN HR HRT HTM HRM HB.
 pose proof(positive_four_C todo HR HB HRM) as H4.
 pose proof(weight_group_C n nc total todo 0 HN HNN HR HRT HTM HRM ltac:(lia) ltac:(lia)) as H0.
 rewrite Z.add_0_r in H0. split;[exact H0|]. now apply byte_delta_C.
Qed.
Ltac scalar_premise := first[assumption|apply Z.le_refl|
 multimatch goal with
 | H : Z.ge ?x ?bound |- Z.le ?wanted ?x =>
   let HC:=fresh in pose proof H as HC;clear -HC;lia
 | H : Z.le ?bound ?x |- Z.le ?wanted ?x =>
   let HC:=fresh in pose proof H as HC;clear -HC;lia end].
Ltac byte_delta_ring := multimatch goal with
 H : ?t - ?r = 4 * Z.quot (?t - ?r) 4 |- _ =>
 let d:=fresh "Depth" in let HD:=fresh in
 remember (Z.quot (t-r) 4) as d eqn:HD in *;
 clear HD;rewrite H;ring end.
Set Printing All.
Print Assumptions positive_four_C.
Print Assumptions weight_groups_main_C.
Print Assumptions weight_groups_tail_C.
