import re, os
W = '.'
for nm, cx in (('xc_W07_mm_srli_epi32', 'cex32'), ('xc_W07_mm_srli_epi64', 'cex64')):
    t = open('scratch/xcA/ready_%s.v' % nm).read()
    i = t.index('Local Open Scope Z_scope.') + len('Local Open Scope Z_scope.')
    body = t[i:]
    c = open('scratch/xcA/C1.v').read()
    m = re.search(r'Lemma %s :.*?Qed\.' % cx, c, flags=re.S)
    note = ('(* FINDING: the W07 contract has no lower bound on the shift count a1 (C `int`); the package function guards only the upper end '
            '(Z.shiftr with a negative count is a LEFT shift), the hardware count is unsigned (>= width gives 0) as in the library.  '
            'The package precondition does not imply the library precondition 0 <= imm < 256: %s is the counterexample (a1 = -1).  '
            'The equality below is on the library precondition (need_lp.json). *)\n' % cx)
    out = note + m.group(0).replace('Lemma %s' % cx, 'Lemma %s_' % cx + nm) + '\n' + body
    open('lib/x86/xcheck/manual/%s.v' % nm, 'w').write(out)
    print(nm, len(out))
