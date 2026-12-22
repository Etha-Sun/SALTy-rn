p = 'lib/x86/xcheck/xcheck_gen.py'
t = open(p).read()
a = t.index("        for it in items:\n            hyp = it['hyps'] + it['pure']")
b = t.index("        open(os.path.join(outdir, 'XC_%s.v' % pk)")
new = '''        for it in items:
            hyp = it['hyps'] + it['pure']
            if it['lp']: hyp.append(it['lp'])
            hs = ' -> '.join(hyp + ['']) if hyp else ''
            key = (it['pk'], it['cname'])
            if key in CEX:
                ws = ['(repeat 0 %d)' % it['w'], '(repeat 2143289344 %d)' % it['w'], '(repeat 0 %d)' % it['w']]
                sub = lambda s: re.sub(r'\\b(%s)\\b' % '|'.join(re.escape(r) for r in it['regs']), lambda m_: ws[it['regs'].index(m_.group(1))], s)
                if it['rel']:
                    rel = 'X86Lib.R%s %s (%s)' % (it['cname'], ' '.join(sub(r) for r in it['regs']), sub(it['pkcall']))
                    L.append('Lemma xcx_%s : ~ %s.' % (it['id'], rel))
                    L.append('Proof. intros [_ H]. specialize (H 0 ltac:(lia)). vm_compute in H. first [discriminate | (destruct H as [H|H]; discriminate)]. Qed.\\n')
                    kind = 'cex-rel'
                else:
                    L.append('Lemma xcx_%s : Znth 0 (%s) 0 <> Znth 0 (%s) 0.' % (it['id'], sub(it['pkcall']), sub(it['libcall'])))
                    L.append('Proof. vm_compute. intro H. discriminate H. Qed.\\n')
                    kind = 'cex-eq'
            else:
                if it['rel']:
                    rel = 'X86Lib.R%s %s %s' % (it['cname'], ' '.join(it['regs']), '(%s)' % it['pkcall'])
                    stmt = '%s%s' % (hs, rel)
                    kind = 'rel'
                else:
                    stmt = '%s%s = %s' % (hs, it['pkcall'], it['libcall'])
                    kind = 'eq'
                L.append('Lemma xc_%s : forall %s, %s.' % (it['id'], ' '.join(it['qv']), stmt))
                unf = ', '.join(it['names'] + [LIBNAME(it)] + ['X86Base.' + n for n in BASE])
                if it['rel']:
                    L.append('Proof. (* XPROOF %s *) Admitted.\\n' % it['id'])
                else:
                    L.append('Proof. intros; xdestr; unfold %s; xfin. Qed.\\n' % unf)
            manifest['statements'].append(dict(id=it['id'], pk=it['pk'], cname=it['cname'], kind=kind, names=it['names'], lp=it['lp'],
                                              nhyp=len(hyp), pure=it['pure'], pf=it['pf']))
'''
t = t[:a] + new + t[b:]
t = t.replace("BASE_NAMES = None\n", '''CEX = {('W10', '_mm256_add_ps'), ('W10', '_mm256_sub_ps'), ('W10', '_mm256_mul_ps'), ('W10', '_mm256_div_ps'),
       ('W27', '_mm256_mul_ps'), ('W27', '_mm_mul_ps'), ('W27', '_mm_add_ps'), ('W27', '_mm_sub_ps'), ('W27', '_mm256_fmadd_ps'), ('W27', '_mm256_fnmadd_ps'),
       ('W07', '_mm256_add_ps'), ('W07', '_mm256_mul_ps'), ('W08', '_mm_add_ps'), ('W08', '_mm_sub_ps'), ('W08', '_mm_mul_ps'),
       ('W09', '_mm256_sub_ps'), ('W09', '_mm256_mul_ps'), ('W09', '_mm256_fmadd_ps'), ('W09', '_mm256_fmsub_ps')}
BASE = ['agen', 'lw1', 'lw2', 'lw3', 'byte', 's8', 's16', 'half', 'pk4', 'pk2', 'sat8', 'sat16', 'u32', 's32', 'bits32', 'of32', 'l_and', 'l_or',
        'l_xor', 'l_andnot', 'l_blendv_ps', 'l_blendv_epi8', 'l_add_epi32', 'l_sub_epi32', 'l_mullo_epi32', 'l_cmpgt_epi32', 'l_slli_epi32',
        'l_srli_epi32', 'l_sra_epi32', 'lb2', 'lb2s', 'l_max_epu8', 'l_min_epu8', 'l_max_epi8', 'l_min_epi8', 'l_sub_epi8', 'l_subs_epi8', 'l_adds_epi16']
LIBNAME = lambda it: 'X86Lib.x86' + it['cname']
''')
t = t.replace("    names = set(e['defs'])\n", "    names = set(n for n, d in e['defs'].items() if d['text'].lstrip().startswith(('Definition', 'Fixpoint')))\n")
open(p, 'w').write(t)
