"""mk_g.py <run-dir>: per-lemma files runs/<r>/split/g_<name>.v using guarded vc_auto2 for the stuck VCs."""
import sys
from pathlib import Path
run = Path(sys.argv[1])
names = "c25_3 c25_4 c36_5".split()
tac = r'''
Ltac vc_open_in := match goal with
  | |- FloatArray.full ?p ?n ?l |-- ?R =>
      match R with context [ Znth _ _ ?d ] =>
      solve [ sep_apply (float_full_open8 p n l d); [ unfold fp32_slice in *; vc_fin | vc_arith ] ] end
  | |- FloatArray.seg ?p ?lo ?hi ?l |-- ?R =>
      match R with context [ Znth _ _ ?d ] =>
      solve [ sep_apply (float_seg_open8 p lo hi l d); [ unfold fp32_slice in *; vc_fin | vc_arith ] ] end
  end.
Ltac vc_auto2 := vc_unf; first
  [ solve [ intros; unfold derivable1, andp, coq_prop; intros; split; lia ]
  | solve [ intros; pre_process; subst; entailer!; first [ solve [ vc_arith ] | vc_open_in ] ]
  | solve [ intros; pre_process; subst; try csimpl; entailer!;
            first [ solve [ vc_pure ] | solve [ vc_arith ] | solve [ vc_norm; vc_open ] ] ]
  | solve [ intros; pre_process; try (unfold fp32_bits_equal in *); subst; try csimpl;
            repeat (Exists _); entailer!; try cancel; try vc_arith ]
  | solve [ intros; pre_process; try (unfold fp32_bits_equal in *); subst; try csimpl; vc_tbl;
            repeat (Exists _); entailer!; try cancel; try vc_arith ] ].
'''
for n in names:
    t = (run / 'split' / (n + '.v')).read_text()
    head = t[:t.index('Lemma ')]
    body = t[t.index('Lemma '):].replace('vc_auto', 'vc_auto2')
    (run / 'split' / ('g_' + n + '.v')).write_text(head + tac + 'Time ' + body)
print('ok')
