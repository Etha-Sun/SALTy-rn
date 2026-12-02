"""maskload-precondition tactics (pure part of the partial_solve VCs); imported at the end of avx_tacs.py"""


def install(TACS, ml_loop_pre, ml_tail_pre, REMF):
    def ml_pure(pre):
        pure = 'unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ (apply xt_ok_MK; lia) | lia ]'
        body = 'intros; vc_sz; ' + REMF + '; ' + pre + '; entailer_with ltac:(' + pure + ')'
        return 'first [ (left; ' + body + ') | (right; ' + body + ') ]'

    for k in range(4):
        TACS['mlp_l%d' % k] = ml_pure(ml_loop_pre(k))
    for r in range(3):
        TACS['mlp_t%d' % r] = ml_pure(ml_tail_pre(r))
