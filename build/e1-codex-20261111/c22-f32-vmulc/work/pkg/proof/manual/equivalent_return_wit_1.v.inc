Proof.
 unfold equivalent_return_wit_1. right. pre_process.
 cbn [singleton32 Znth] in *.
 entailer!. apply related_outputs;assumption.
Qed.
