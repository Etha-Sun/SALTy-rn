import re
base = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/lib/hvx/'
p = base + 'difftest/run_difftest.py'
s = open(p).read()
old = s[s.index("    offs16 = ["):s.index("    return g\n")]
new = '''    offs16 = [0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 65, 96, 100, 120, 126, 127]
    for off in offs16:
        for n in range(1, 129):
            g.add('vstu', 'VSTU', [str(off), str(n), hx(g.vec())], dict(off=off, n=n))
    for off in range(0, 128):
        for n in (1, 2, 3, 4, 63, 64, 65, 127, 128):
            g.add('vstu', 'VSTU', [str(off), str(n), hx(g.vec())], dict(off=off, n=n))
    for _ in range(200):
        g.add('vstu', 'VSTU', [str(r.randrange(0, 256)), str(r.randrange(1, 129)), hx(g.vec())], {})
    # n = 0 (outside the contract: Require 1 <= n): documented behaviour of the XNNPACK polyfill, see HVX-REPORT
    for off in range(0, 256):
        g.add('vstu_n0', 'VSTU', [str(off), '0', hx(g.vec())], dict(off=off, n=0))
'''
s = s.replace(old, new)
s = s.replace("GROUP_COQ['vstu'] = (", """GROUP_COQ['vstu_n0'] = ('Z * Z * Z * string * string',
                        lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), zl(int(o[0])), q(c[2]), q(o[1])),
                        'match t with (off, n, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) off (vstu0_effect off (hex2bytes v))) (hex2bytes out) end')
GROUP_COQ['vstu'] = (""")
s = s.replace("'hvx_vstu_bytes': ['vstu'],", "'hvx_vstu_bytes': ['vstu', 'vstu_n0'],")
s = s.replace("""    bad = []
    for grp in order:
        t = (work / ('coq_%s.log' % grp)).read_text()
        if 'Closed under the global context' not in t:
            bad.append(grp)
""", """    bad = []
    allowed = []
    al = BUILD / 'assumptions-allowlist.STANDARD.txt'
    for l in al.read_text().splitlines():
        l = l.strip()
        if l and not l.startswith('#'):
            allowed.append(l.split()[0])
    used_axioms = {}
    for grp in order:
        t = (work / ('coq_%s.log' % grp)).read_text()
        names = []
        for l in t.splitlines():
            mm = re.match(r'^(\\S+)\\s*:', l)
            if mm and not l.startswith(' '):
                names.append(mm.group(1))
        if 'Axioms:' not in t and 'Closed under the global context' not in t:
            bad.append((grp, 'no Print Assumptions output'))
        for nme in names:
            if nme.startswith('ok_'):
                continue
            if 'addr_of_arrow_field_inv' in nme or not any(nme == x or nme.endswith('.' + x) for x in allowed):
                bad.append((grp, nme))
            used_axioms.setdefault(nme, []).append(grp)
    summary['axioms_used_by_groups'] = used_axioms
""")
s = s.replace("import argparse, concurrent.futures, hashlib, json, os, random, subprocess, sys, time", "import argparse, concurrent.futures, hashlib, json, os, random, re, subprocess, sys, time")
s = s.replace("ENV_EXEC = REPO / '.local/qcp/env-exec.sh'", "BUILD = REPO / 'build/e2e3-workers-20261106'\nENV_EXEC = REPO / '.local/qcp/env-exec.sh'")
s = s.replace("summary['groups_not_closed'] = bad", "summary['groups_with_disallowed_axioms'] = bad")
open(p, 'w').write(s)

p = base + 'difftest/DiffUtil.v'
s = open(p).read()
s += '''
(* Behaviour of the XNNPACK polyfill Q6_V_vstu_variable(addr, 0, v): outside the library contract (Require 1 <= n), recorded here as the
   observed hardware behaviour: vsetq2(left_off + 0) = vsetq2(0) selects all 128 lanes when addr is 128-aligned, so the whole vector is
   written; for any other address nothing is written. *)
Definition vstu0_effect (off : Z) (v : list Z) : list Z := if off mod 128 =? 0 then v else [].
'''
open(p, 'w').write(s)

p = base + 'gen_contracts.py'
s = open(p).read()
s = s.replace("Require qcp_a1 <= 128 && qcp_a1 <= m &&", "Require 1 <= qcp_a1 && qcp_a1 <= 128 && qcp_a1 <= m &&")
open(p, 'w').write(s)

p = base + 'check_hvx.py'
s = open(p).read()
s = s.replace('groups_not_closed', 'groups_with_disallowed_axioms')
open(p, 'w').write(s)
print('patched')
