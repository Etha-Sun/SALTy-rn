import sys
from pathlib import Path
run = Path(sys.argv[1]); name = sys.argv[2]
t = (run / 'split' / (name + '.v')).read_text()
head = t[:t.index('Lemma ')]
lem = t[t.index('Lemma '):]
lname = lem.split()[3] if False else lem.split(':')[1].strip().split('.')[0]
body = '''Lemma dbg : %s.
Proof. unfold %s. vc_unf. intros. pre_process. subst.
Time (timeout 120 (entailer!)).
Show.
Abort.
''' % (lname, lname)
(run / 'split' / ('dbg5_' + name + '.v')).write_text(head + body)
