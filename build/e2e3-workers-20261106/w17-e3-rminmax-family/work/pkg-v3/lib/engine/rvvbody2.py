"""Hand proofs of the loop-invariant witnesses of the RVV rminmax units (two accumulators vmin/vmax, two output cells).
Goal order after entailer! is not relied upon: every pure goal is dispatched by `first`."""
import rvvbody

ENTAIL1 = r'''Lemma proof_of_@FN@_entail_wit_1 : @FN@_entail_wit_1.
Proof.
  unfold @FN@_entail_wit_1; left; intros.
  zl_of A. Intros.
  sep_apply (@ARR@.full_split_to_full input_pre retval batch_pre A).
  Exists (sublist 0 retval A ++ T) (sublist 0 retval A ++ T) retval.
  entailer!.
  all: first
    [ (apply rv_mn_base; lia)
    | (apply rv_mx_base; lia)
    | (rewrite Zlength_app, Zlength_sublist by lia; lia)
    | (apply (rv_room_init @N@ batch_pre retval); assumption)
    | (apply (rv_vsetvl_le @N@ batch_pre retval); [lia|assumption])
    | lia ].
Qed.
'''

STEP = r'''(replace (batch_pre - (batch - retval_2)) with ((batch_pre - batch) + retval_2) by lia;
       apply (rv_@M@_step A @L@_2 _ (batch_pre - batch) retval_2 vlmax @N@); try lia; try assumption;
       intros j Hj;
       rewrite app_Znth1 by (rewrite Zlength_sublist by (try rewrite Zlength_sublist; lia); lia);
       rewrite Znth_sublist0 by lia;
       rewrite Znth_sublist by (try rewrite Zlength_sublist; lia);
       f_equal; lia)'''

ENTAIL2 = r'''Lemma proof_of_@FN@_entail_wit_2 : @FN@_entail_wit_2.
Proof.
  unfold @FN@_entail_wit_2; right; intros.
  subst k_2.
  assert (Hle : retval_2 <= @N@) by (apply (rv_vsetvl_le @N@ batch retval_2); [lia|assumption]).
  assert (Hv : retval_2 <= vlmax) by (apply (rv_room_le @N@ batch vlmax retval_2); [assumption|lia|lia]).
  entailer!.
  all: first
    [ (replace (batch_pre - (batch - retval_2)) with (batch_pre - batch + retval_2) by lia;
       replace (batch - (batch - retval_2)) with retval_2 by lia;
       apply rv_chunk; try lia; assumption)
    | (replace (batch - (batch - retval_2)) with retval_2 by lia;
       rewrite (rv_sub_sub A retval_2 batch (batch_pre - batch) batch_pre) by lia;
       f_equal; lia)
    | (apply (rv_room_step @N@ batch vlmax retval_2); [assumption|lia])
    | (rewrite rv_vmin_Zlength; assumption)
    | (rewrite rv_vmax_Zlength; assumption)
    | @STEPN@
    | @STEPX@ ].
Qed.
'''

RETURN1 = r'''Lemma proof_of_@FN@_return_wit_1 : @FN@_return_wit_1.
Proof.
  unfold @FN@_return_wit_1; left; intros.
  assert (Hb : batch = 0) by lia. subst batch.
  rewrite Z.sub_0_r in PreH13. subst k.
  rewrite !Znth0_cons in PreH1, PreH3.
  assert (Hr2 : retval_2 = rmin_values Imin batch_pre A).
  { rewrite PreH3. rewrite (rv_rmin_values_all A Imin batch_pre) by assumption.
    rewrite (rv_mn_fold (sublist 0 batch_pre A) V vlmax Imin) by (try lia; assumption).
    rewrite sublist_self by lia. reflexivity. }
  assert (Hr3 : retval_3 = rmax_values Imax batch_pre A).
  { rewrite PreH1. rewrite (rv_rmax_values_all A Imax batch_pre) by assumption.
    rewrite (rv_mx_fold (sublist 0 batch_pre A) W vlmax Imax) by (try lia; assumption).
    rewrite sublist_self by lia. reflexivity. }
  rewrite (rv_sublist_end A batch_pre) by assumption.
  rewrite (sublist_self A batch_pre) by lia.
  replace (output_pre + 0 * sizeof (@CT@)) with output_pre by lia.
  rewrite Hr2, Hr3.
  rewrite @ARR@.full_empty.
  entailer!.
Qed.
'''


def hand_two(k, vlen, fn):
    d = dict(rvvbody.params(k, vlen, None, fn))
    stepn = rvvbody.subst(STEP, dict(d, M='mn', L='V'))
    stepx = rvvbody.subst(STEP, dict(d, M='mx', L='W'))
    e2 = ENTAIL2.replace('@STEPN@', stepn).replace('@STEPX@', stepx)
    return {'entail_wit_1': rvvbody.subst(ENTAIL1, d), 'entail_wit_2': rvvbody.subst(e2, d),
            'return_wit_1': rvvbody.subst(RETURN1, d)}
