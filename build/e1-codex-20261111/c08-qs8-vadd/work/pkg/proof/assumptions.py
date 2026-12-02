"""Audit actual Print Assumptions output against the supervisor's STANDARD list."""
from pathlib import Path
import re
ROOT=Path('/srv/home/yuechunsun/tools/lean')
ALLOW=ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
def audit(text,expected):
    allow={s.split('#',1)[0].strip().split()[0] for s in ALLOW.read_text().splitlines() if s.split('#',1)[0].strip()}
    seen=set()
    # Coq prints these imported CNotation parameters without the module prefix.
    short={x.rsplit('.',1)[-1]:x for x in allow}
    for line in text.splitlines():
        m=re.match(r'^(\S+)\s*:',line)
        if m and m[1] not in ('Axioms','Warning'):
            seen.add(short.get(m[1],m[1]))
    blocks=text.count('Axioms:')+text.count('Closed under the global context')
    extra=sorted(seen-allow)
    if blocks!=expected or extra or 'addr_of_arrow_field_inv' in text:
        raise ValueError({'expected':expected,'actual':blocks,'unapproved':extra})
    return {'blocks':blocks,'closed':text.count('Closed under the global context'),'axioms':sorted(seen)}
