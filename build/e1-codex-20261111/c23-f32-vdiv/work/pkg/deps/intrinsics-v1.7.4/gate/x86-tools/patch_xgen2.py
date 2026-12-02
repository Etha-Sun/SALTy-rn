p = 'lib/x86/xcheck/xcheck_gen.py'
t = open(p).read()
# 1. generator helper lemmas in the header of every lemma file, 2. new proof script
t = t.replace("""                unf = ', '.join(it['names'] + [LIBNAME(it)] + ['X86Base.' + n for n in BASE])""",
"""                nm = [n for n in it['names'] if n not in ('agen', 'vgen')]
                unf = ', '.join(nm + [LIBNAME(it)] + ['X86Base.' + n for n in BASE if n != 'agen'])
                rws = ['agen8_base', 'agen4_base', 'agen2_base']
                if 'agen' in it['names']: rws += ['pg8', 'pg4', 'pg2']
                if it['pk'] in VGEN: rws += ['vg8', 'vg4']""")
t = t.replace("""                    L.append('Proof. intros; xdestr; unfold %s; xfin. Qed.\\n' % unf)""",
"""                    L.append('Proof. intros; xdestr; unfold %s; rewrite ?%s; xfin. Qed.\\n' % (unf, ', ?'.join(rws)))""")
t = t.replace("LIBNAME = lambda it:", """VGEN = {'W12': 'vgen (g) (n)', 'W21': 'vgen (n) (g)'}
def gen_lemmas(pk, names):
    out = []
    if 'agen' in names:
        for n in (8, 4, 2):
            out.append('Lemma pg%d : forall {A : Type} (g : Z -> A), agen %d g = [%s].\\nProof. intros. reflexivity. Qed.' % (n, n, '; '.join('g %d' % i for i in range(n))))
    if pk in VGEN:
        for n in (8, 4):
            call = 'vgen g %d' % n if pk == 'W12' else 'vgen %d g' % n
            out.append('Lemma vg%d : forall (g : Z -> Z), %s = [%s].\\nProof. intros. reflexivity. Qed.' % (n, call, '; '.join('g %d' % i for i in range(n))))
    return '\\n'.join(out) + '\\n' if out else ''
LIBNAME = lambda it:""")
# header: add generator lemmas per lemma file (they depend on the lemma's names)
t = t.replace("""            open(os.path.join(outdir, 'XCL_%s.v' % nm), 'w').write(header + blk)""",
"""            names_used = []
            mm_ = [s for s in manifest['statements'] if s['id'] == nm[3:] or 'xc_' + s['id'] == nm or 'xcx_' + s['id'] == nm]
            if mm_: names_used = mm_[0]['names']
            open(os.path.join(outdir, 'XCL_%s.v' % nm), 'w').write(header + gen_lemmas(pk, names_used) + blk)""")
open(p, 'w').write(t)
