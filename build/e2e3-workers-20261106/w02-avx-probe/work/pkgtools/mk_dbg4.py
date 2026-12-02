import sys
from pathlib import Path
run = Path(sys.argv[1])
t = (run / 'split/c5_4.v').read_text()
head = t[:t.index('Lemma ')]
body = '''Lemma dbg : xnn_f32_vabs_ukernel__avx_u16_partial_solve_wit_6.
Proof. unfold xnn_f32_vabs_ukernel__avx_u16_partial_solve_wit_6. vc_unf. intros. pre_process. subst.
lazymatch goal with | |- context [ RE_const _ _ ] => idtac "has RE_const" | _ => idtac "no RE_const" end.
lazymatch goal with | |- context [ LE_arrow_field _ _ ] => idtac "has arrow" | _ => idtac "no arrow" end.
lazymatch goal with | |- context [ LE_dot_field _ _ ] => idtac "has dot" | _ => idtac "no dot" end.
lazymatch goal with | |- context [ eval_addr_expr _ ] => idtac "has eval_addr_expr" | _ => idtac "no eval_addr_expr" end.
Time (timeout 60 (entailer!)).
idtac "after entailer".
Show.
Abort.
'''
(run / 'split/dbg4.v').write_text(head + body)
