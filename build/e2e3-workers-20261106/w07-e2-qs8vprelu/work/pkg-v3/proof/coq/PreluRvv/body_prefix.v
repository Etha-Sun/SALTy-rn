Ltac kvsl := match goal with H : vsetvl_rel _ _ _ |- _ => unfold vsetvl_rel in H; destruct H as [H|[H|H]]; lia end.
Ltac ksub := match goal with |- _ |-- CharArray.full _ ?n (sublist (Zlength ?A - ?n) (Zlength ?A) ?A) => match goal with H : Zlength A = ?bp, H2 : ?k = ?bp - n |- _ => rewrite H; replace (bp - n) with k by lia; entailer! end end.
