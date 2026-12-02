#!/usr/bin/env python3
"""Build the annotated QCP units (RVV m1 at VLEN 128/256/512 and x86 SSE in X-C form).
Only comments (contract, Inv, Assert, where) are added to the rule-tool output; the kernel tokens are untouched.
usage: gen_unit.py <library dir> <lowered dir> rvv <vlen> <outdir> | gen_unit.py <library dir> <lowered dir> x86 <outdir>
The lowered dir is the output of the rule tool (rvv_ptr_lower, --do-while-normalise); the library dir is the unified intrinsic library."""
import os, re, sys
SKIP = {'a_post'}
from pathlib import Path

LIB = None   # set by main()
LOW = None   # set by main()
R58 = True   # the rule tool is always run with --do-while-normalise (R58)
BIG = '1152921504606846976'      # 2^60
TWO64 = '18446744073709551615'   # UINT64_MAX

RVV_MAIN = ['vscale0123', 'vacc0x0123', 'vacc1x0123', 'qcpv_t1', 'qcpv_t2', 'vbias0123'] + ['qcpv_t%d' % k for k in range(3, 9)]
RVV_TAIL = ['vscale0123', 'vacc0x0123', 'vacc1x0123', 'qcpv_t9', 'qcpv_t10', 'vbias0123'] + ['qcpv_t%d' % k for k in range(11, 17)]
X86_LOC = ['vscale0123', 'vacc0x0123', 'vacc1x0123', 'vbias0123']

def gen(isa, vlen, out):
    rvv = isa == 'rvv'
    N = vlen // 32 if rvv else 4
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    MEM = 'vm_mem2' if rvv else 'vx_mem2'
    FIN = 'vm_final' if rvv else 'vx_final'
    if rvv:
        header = (LIB / f'rvv/rvv_contracts_vlen{vlen}.h').read_text()
        low = (LOW / 'rvv/f32-vmulcaddc-c4-minmax-rvv-2x.lowered.c').read_text()
        fname = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x'
        fn = low[low.index('void ' + fname + '('):]
    else:
        header = (LIB / 'x86/x86_contracts.h').read_text()
        low = (LOW / 'x86/f32-vmulcaddc-c4-minmax-sse-2x.normalized.c').read_text()
        fname = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x'
        fn = low[low.index('void ' + fname + '('):]
    sig, body = fn.split('{', 1)

    NIN = '((rows@pre - 1) * isf + 4 * nt)'
    NW = '(8 * nt)'
    NOUT = '((rows@pre - 1) * osf + cf)'
    pre = lambda s: s.replace('@pre', '')
    VMIN = 'x86_mm_set1_ps(lo)'
    VMAX = 'x86_mm_set1_ps(hi)'
    ADDR = ('0 <= input && 0 <= output && 0 <= weights && input + (' + pre(NIN) + ' + 2 * isf) <= ' + TWO64 + ' && output + (' + pre(NOUT) + ' + 2 * osf) <= ' + TWO64 +
            ' && weights + ' + pre(NW) + ' <= ' + TWO64)
    ADDR_P = ADDR.replace('input ', 'input@pre ').replace('output ', 'output@pre ').replace('weights ', 'weights@pre ').replace(pre(NIN), NIN).replace(pre(NOUT), NOUT).replace(pre(NW), NW)
    REQ_EXTRA = 'weights % 16 == 0 && ' if not rvv else ''
    contract = (
        '\n/*@ With (X : list fp32) (W : list fp32) (lo : fp32) (hi : fp32) ' + ('(vf : Z -> Z) ' if rvv else '') + '(cf : Z) (isf : Z) (osf : Z) (nt : Z)\n'
        '    Require 0 < rows && rows <= ' + BIG + ' && 0 < cf && cf <= ' + BIG + ' && channels == 4 * cf && channels % 4 == 0 && '
        'input_stride == 4 * isf && output_stride == 4 * osf && cf <= isf && cf <= osf && isf <= ' + BIG + ' && osf <= ' + BIG + ' && '
        'cf <= 4 * nt && 4 * nt <= cf + 3 && Zlength(X) == ' + pre(NIN) + ' && Zlength(W) == ' + pre(NW) + ' && ' + REQ_EXTRA +
        'vm_nn(lo) && vm_nn(hi) && ' + ('vsl_ok(' + str(N) + ', vf) && ' if rvv else '') + ADDR + ' &&\n'
        '            FloatArray::full(input, ' + pre(NIN) + ', X) * FloatArray::full(weights, ' + pre(NW) + ', W) *\n'
        '            FloatArray::undef_full(output, ' + pre(NOUT) + ') *\n'
        '            store(&(params->scalar.min), float, lo) * store(&(params->scalar.max), float, hi)\n'
        '    Ensure ' + '' + 'FloatArray::full(input@pre, ' + NIN + ', X) * FloatArray::full(weights@pre, ' + NW + ', W) *\n'
        '           FloatArray::mixed_full(output@pre, ' + NOUT + ', ' + (FIN + '(X, W, lo, hi, rows@pre, cf, isf, osf, ' + NOUT + ')') + ') *\n'
        '           store(&(params@pre->scalar.min), float, lo) * store(&(params@pre->scalar.max), float, hi) */\n')
    common_res = ('FloatArray::full(input@pre, ' + NIN + ', X) * FloatArray::full(weights@pre, ' + NW + ', W) * '
                  'store(&(params@pre->scalar.min), float, lo) * store(&(params@pre->scalar.max), float, hi)')
    if not rvv:
        common_res += ' * UIntArray::full(vmin.s, 4, ' + VMIN + ') * UIntArray::full(vmax.s, 4, ' + VMAX + ')'
    glob = ('0 < rows@pre && rows@pre <= ' + BIG + ' && 0 < cf && cf <= ' + BIG + ' && channels@pre == 4 * cf && channels@pre % 4 == 0 && '
            'input_stride@pre == 4 * isf && output_stride@pre == 4 * osf && cf <= isf && cf <= osf && isf <= ' + BIG + ' && osf <= ' + BIG + ' && '
            'cf <= 4 * nt && 4 * nt <= cf + 3 && Zlength(X) == ' + NIN + ' && Zlength(W) == ' + NW + ' && ' +
            ('weights@pre % 16 == 0 && ' if not rvv else '') + 'vm_nn(lo) && vm_nn(hi) && ' +
            ('vsl_ok(' + str(N) + ', vf) && vmin == lo && vmax == hi && ' if rvv else '') + ADDR_P + ' && '
            'params == params@pre && input == input@pre && weights == weights@pre && output == output@pre && '
            'input_stride == input_stride@pre && output_stride == output_stride@pre && channels == channels@pre && '
            'input_increment == 2 * input_stride@pre - channels@pre && output_increment == 2 * output_stride@pre - channels@pre')
    mem = lambda p, j0, j1: ('FloatArray::mixed_full(output@pre, ' + NOUT + ', ' + MEM + '(X, W, lo, hi, cf, isf, osf, ' + NOUT +
                             ', ' + p + ', ' + j0 + ', ' + j1 + '))')

    def memL(p, j0, j1):
        eq = ('vm_st' if rvv else 'vx_st') + '(Lm, X, W, lo, hi, cf, isf, osf, ' + NOUT + ', ' + p + ', ' + j0 + ', ' + j1 + ')'
        return eq + ' && ', 'FloatArray::mixed_full(output@pre, ' + NOUT + ', Lm)'

    defs = 'p == (rows@pre - rows) / 2 && jd == (channels@pre - c) / 4 && (rows@pre - rows) % 2 == 0 && (channels@pre - c) % 4 == 0 && a == vm_alias(rows)'
    # ghosts p (pair index), jd (channels finished in the pair) and a (alias flag); p, jd are bound by unification with the memory argument
    FIN_IN = ('(rows@pre - rows) % 2 == 0 && (channels@pre - c) % 4 == 0 && 0 <= p && 2 * p < rows@pre && rows@pre - rows == 2 * p && 0 <= jd && jd <= cf && jd % 4 == 0 && '
              'c == channels@pre - 4 * jd && w == weights@pre + 2 * jd && '
              'i0 == input@pre + (2 * p * isf + jd) && o0 == output@pre + (2 * p * osf + jd) && '
              'i1 == i0 + (1 - a) * isf && o1 == o0 + (1 - a) * osf && a == vm_alias(rows)')
    inv_inner = ('/*@ Inv exists p jd a Lm, ' + FIN_IN + ' && ' + glob + ' && ' + memL('p', 'jd', 'jd')[0] + memL('p', 'jd', 'jd')[1] + ' * ' + common_res + ' */\n    ')
    a_in = ('/*@ Assert exists p jd a Lm, p == (rows@pre - rows) / 2 && jd == 0 && (rows@pre - rows) % 2 == 0 && (channels@pre - c) % 4 == 0 && a == vm_alias(rows) && ' + FIN_IN + ' && ' + glob + ' && ' + memL('p', '0', '0')[0] + '\n      ' +
            memL('p', '0', '0')[1] + ' * ' + common_res + ' */\n    ')
    EO = 'vdivs(o0 - output@pre, osf)'      # = 2q, number of rows started so far (function of the program value o0 only)
    Q = 'vdivs(o0 - output@pre, 2 * osf)'
    FIN_OUT = ('o0 == output@pre + (o0 - output@pre) && 0 < o0 - output@pre && (o0 - output@pre) % (2 * osf) == 0 && 1 <= ' + Q + ' && 2 * (' + Q + ' - 1) < rows@pre && rows == vm_doz(rows@pre, ' + EO + ') && '
               'i1 == input@pre + (' + EO + ' + vm_pos(vm_doz(rows@pre + 1, ' + EO + '))) * isf && o1 == output@pre + (' + EO + ' + vm_pos(vm_doz(rows@pre + 1, ' + EO + '))) * osf && '
               'i0 == input@pre + ' + EO + ' * isf')
    a_out = ('/*@ Assert exists Lm, w == w && c == c && ' + FIN_OUT + ' && ' + glob + ' && ' + memL(Q, '0', '0')[0] + '\n  ' +
             'FloatArray::mixed_full(output@pre, ' + NOUT + ', Lm)' + ' * ' + common_res + ' */\n  ')
    a_out2 = ''
    FIN_HEAD = (FIN_OUT.replace('0 < o0 - output@pre', '0 <= o0 - output@pre').replace('1 <= ' + Q, '0 <= ' + Q)
                .replace('2 * (' + Q + ' - 1) < rows@pre', '2 * ' + Q + ' < rows@pre'))
    inv_head = ('/*@ Inv exists Lm, ' + FIN_HEAD + ' && ' + glob + ' && ' + memL(Q, '0', '0')[0] + 'FloatArray::mixed_full(output@pre, ' + NOUT + ', Lm)' + ' * ' + common_res + ' */\n  ')
    inv_outer = ('/*@ Inv exists Lm, ' + FIN_OUT + ' && ' + glob + ' && ' + memL(Q, '0', '0')[0] + 'FloatArray::mixed_full(output@pre, ' + NOUT + ', Lm)' + ' * ' + common_res + ' */\n  ')

    def regs_undef(names):
        return ' * '.join('UIntArray::undef_full(' + n + '.s, ' + str(N) + ')' for n in names)

    def main_end(names):
        pure = ('0 <= p && 2 * p < rows@pre && rows@pre - rows == 2 * p && 0 <= jd && jd + 4 <= cf && jd % 4 == 0 && 16 <= c && '
                'c == channels@pre - 4 * jd && w == weights@pre + 2 * jd + 8 && '
                'i0 == input@pre + (2 * p * isf + jd + 4) && o0 == output@pre + (2 * p * osf + jd + 4) && '
                'i1 == i0 + (1 - a) * isf && o1 == o0 + (1 - a) * osf && a == vm_alias(rows)' + (' && vl == 4' if rvv else ''))
        return ('/*@ Assert exists p jd a Lm, ' + defs + ' && ' + pure + ' && ' + glob + ' && ' + memL('p', 'jd + 4', 'jd + 4')[0] + '\n      ' + memL('p', 'jd + 4', 'jd + 4')[1] + ' * ' + common_res +
                ' *\n      ' + regs_undef(names) + ' */\n      ')

    V0v = ('vm_vec(X, W, lo, hi, isf, 2 * p, jd, vl)' if rvv else 'vx_vec(X, W, lo, hi, isf, 2 * p, jd)')
    V1v = ('vm_vec(X, W, lo, hi, isf, 2 * p + (1 - a), jd, vl)' if rvv else 'vx_vec(X, W, lo, hi, isf, 2 * p + (1 - a), jd)')

    def store_assert(site):
        """RVV sites 0..3 (main s0, main s1, tail s0, tail s1); x86 sites M0 M1 T0 T1 T2 T3."""
        base0 = ('0 <= p && 2 * p < rows@pre && rows@pre - rows == 2 * p && 0 <= jd && jd <= cf && jd % 4 == 0 && c == channels@pre - 4 * jd && '
                 'w == weights@pre + 2 * jd && a == vm_alias(rows) && ')
        lane = ''
        if rvv:
            main = site in (0, 1)
            first = site in (0, 2)
            wl = 'vl'
            names = RVV_MAIN if main else RVV_TAIL
            pure = defs + ' && ' + ('vl == 4 && 16 <= c && jd + 4 <= cf' if main else 'vl == cf - jd && 1 <= vl && vl <= 3') + ' && ' + base0
            pure += 'i0 == input@pre + (2 * p * isf + jd + vl) && i1 == i0 + (1 - a) * isf && '
            if first:
                pure += 'o0 == output@pre + (2 * p * osf + jd) && o1 == o0 + (1 - a) * osf'
                i_w = '(2 * p * osf + jd)'; j0, j1 = 'jd', 'jd'
            else:
                pure += 'o0 == output@pre + (2 * p * osf + jd + vl) && o1 == output@pre + (2 * p * osf + jd + (1 - a) * osf)'
                i_w = '(2 * p * osf + jd + (1 - a) * osf)'; j0, j1 = 'jd + vl', 'jd'
            win = 'o0' if first else 'o1'
            regs = []
            for n in names:
                if n == 'vacc0x0123' and first:
                    regs.append('UIntArray::full(vacc0x0123.s, ' + str(N) + ', app(' + V0v + ', T0))')
                elif n == 'vacc1x0123':
                    regs.append('UIntArray::full(vacc1x0123.s, ' + str(N) + ', app(' + V1v + ', T1))')
                else:
                    regs.append('UIntArray::undef_full(' + n + '.s, ' + str(N) + ')')
            ex = 'p jd a' + (' T0' if first else '') + ' T1'
        else:
            main = site in ('M0', 'M1')
            first = site in ('M0', 'T0', 'T2')
            if main:
                wl = '4'
                pure = defs + ' && ' + base0 + '16 <= c && jd + 4 <= cf && i0 == input@pre + (2 * p * isf + jd + 4) && i1 == i0 + (1 - a) * isf && '
                if first:
                    pure += 'o0 == output@pre + (2 * p * osf + jd) && o1 == o0 + (1 - a) * osf'
                    i_w = '(2 * p * osf + jd)'; j0, j1 = 'jd', 'jd'
                else:
                    pure += 'o0 == output@pre + (2 * p * osf + jd + 4) && o1 == output@pre + (2 * p * osf + jd + (1 - a) * osf)'
                    i_w = '(2 * p * osf + jd + (1 - a) * osf)'; j0, j1 = 'jd + 4', 'jd'
                regs_ = {'vacc0x0123': ('full', V0v) if first else None, 'vacc1x0123': ('full', V1v)}
                ex = 'p jd a'
            elif site in ('T0', 'T1'):
                wl = '2'
                pure = (defs + ' && ' + base0 + 'c == 4 * (cf - jd) && 2 <= cf - jd && cf - jd <= 3 && i0 == input@pre + (2 * p * isf + cf) && '
                        'i1 == i0 + (1 - a) * isf && o0 == output@pre + (2 * p * osf + jd) && o1 == o0 + (1 - a) * osf')
                if first:
                    i_w = '(2 * p * osf + jd)'; j0, j1 = 'jd', 'jd'
                else:
                    i_w = '(2 * p * osf + jd + (1 - a) * osf)'; j0, j1 = 'jd + 2', 'jd'
                regs_ = {'vacc0x0123': ('full', V0v), 'vacc1x0123': ('full', V1v)}
                ex = 'p jd a'
            else:
                wl = '1'
                pure = (defs + ' && ' + base0 + 'c == 4 * (cf - jd) && (cf - jd == 1 || cf - jd == 3) && i0 == input@pre + (2 * p * isf + cf) && '
                        'i1 == i0 + (1 - a) * isf && o0 == output@pre + (2 * p * osf + cf - 1) && o1 == o0 + (1 - a) * osf')
                if first:
                    i_w = '(2 * p * osf + cf - 1)'; j0, j1 = 'cf - 1', 'cf - 1'
                else:
                    i_w = '(2 * p * osf + cf - 1 + (1 - a) * osf)'; j0, j1 = 'cf', 'cf - 1'
                regs_ = {'vacc0x0123': ('lane', 'V0') if first else None, 'vacc1x0123': ('lane', 'V1')}
                ex = 'p jd a' + (' V0' if first else '') + ' V1'
                lane = ' && Znth(0, V1, 0) == Znth(cf - 1 - jd, ' + V1v + ', 0)'
                if first:
                    lane += ' && Znth(0, V0, 0) == Znth(cf - 1 - jd, ' + V0v + ', 0)'
            win = 'o0' if first else 'o1'
            regs = []
            for n in X86_LOC:
                r = regs_.get(n)
                if r is None:
                    regs.append('UIntArray::undef_full(' + n + '.s, 4)')
                else:
                    regs.append('UIntArray::full(' + n + '.s, 4, ' + r[1] + ')')
        lc = MEM + '(X, W, lo, hi, cf, isf, osf, ' + NOUT + ', p, ' + j0 + ', ' + j1 + ')'
        pieces = ('FloatArray::mixed_full(output@pre, ' + i_w + ', msub(0, ' + i_w + ', ' + lc + ')) * '
                  'FloatArray::undef_full(' + win + ', ' + wl + ') * '
                  'FloatArray::mixed_full(output@pre + (' + i_w + ' + ' + wl + '), ' + NOUT + ' - ' + i_w + ' - ' + wl + ', msub(' + i_w + ' + ' + wl + ', ' + NOUT + ', ' + lc + '))')
        return ('/*@ Assert exists ' + ex + ', ' + pure + lane + ' && ' + glob + ' &&\n      ' + pieces + ' * ' + common_res + ' *\n      ' + ' * '.join(regs) + ' */\n      ')

    # ---- insertions into the tool output
    for_anchor = 'for (; c >= 4 * sizeof(float); c -= 4 * sizeof(float)) {'
    assert body.count(for_anchor) == 1
    body = body.replace(for_anchor, ('' if 'a_in' in SKIP else a_in) + inv_inner + for_anchor)
    if True:
        brk = '    if (!(rows != 0)) break;  /* R58: moved from the do-while condition */'
        assert body.count(brk) == 1 and body.count('  while (1) {') == 1
        body = body.replace(brk, ('' if 'a_out' in SKIP else a_out) + brk)
        a_head = inv_head.replace('/*@ Inv exists Lm,', '/*@ Assert exists Lm,')
        body = body.replace('  while (1) {', '  ' + a_head + inv_head + 'while (1) {')
    # post-tail merge: after the if (c != 0) block, before the pointer increments
    post_anchor = '    i0 = (const float*) ((uintptr_t) i0 + input_increment);'
    assert body.count(post_anchor) == 1
    body = body.replace(post_anchor, ('' if 'a_post' in SKIP else '    ' + a_post.strip() + '\n') + post_anchor)
    # end of the main loop body (merge before the loop step)
    assert body.count('w += 8;\n    }') == 1
    body = body.replace('w += 8;\n    }', 'w += 8;\n      ' + ('' if 'main_end' in SKIP else main_end(RVV_MAIN if rvv else X86_LOC)) + '}')
    if rvv:
        body = body.replace('const size_t vl = __riscv_vsetvl_e32m1(4);', 'const size_t vl = __riscv_vsetvl_e32m1(4) /*@ where vf = vf */;')
        body = body.replace('const size_t vl = __riscv_vsetvl_e32m1(c >> 2);', 'const size_t vl = __riscv_vsetvl_e32m1(c >> 2) /*@ where vf = vf */;')
        body = re.sub(r'qcp_p_vle32_v_f32m1\(&(vscale0123|vbias0123), (w|w \+ 4), vl\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = weights@pre, n = ' + NW + ', L = W */;', body)
        body = re.sub(r'qcp_p_vle32_v_f32m1\(&(vacc0x0123|vacc1x0123), (i0|i1), vl\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = input@pre, n = ' + NIN + ', L = X */;', body)
        sites = [(0, 'qcp_p_vse32_v_f32m1(o0, &vacc0x0123, vl);'), (1, 'qcp_p_vse32_v_f32m1(o1, &vacc1x0123, vl);'),
                 (2, 'qcp_p_vse32_v_f32m1(o0, &vacc0x0123, vl);'), (3, 'qcp_p_vse32_v_f32m1(o1, &vacc1x0123, vl);')]
    else:
        body = re.sub(r'qcpo__mm_load_ps\(&vscale0123, w\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = weights@pre, i = w - weights@pre, n = ' + NW + ', L = W */;', body)
        body = re.sub(r'qcpo__mm_load_ps\(&vbias0123, w \+ 4\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = weights@pre, i = (w - weights@pre) + 4, n = ' + NW + ', L = W */;', body)
        body = re.sub(r'qcpo__mm_loadu_ps\(&vacc0x0123, i0\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = input@pre, i = i0 - input@pre, n = ' + NIN + ', L = X */;', body)
        body = re.sub(r'qcpo__mm_loadu_ps\(&vacc1x0123, i1\);',
                      lambda m: m.group(0)[:-1] + ' /*@ where b = input@pre, i = i1 - input@pre, n = ' + NIN + ', L = X */;', body)
        sites = [('M0', 'qcpo__mm_storeu_ps(o0, &vacc0x0123);'), ('M1', 'qcpo__mm_storeu_ps(o1, &vacc1x0123);'),
                 ('T0', 'qcpo__mm_storel_pi((__m64*) o0, &vacc0x0123);'), ('T1', 'qcpo__mm_storel_pi((__m64*) o1, &vacc1x0123);'),
                 ('T2', 'qcpo__mm_store_ss(o0, &vacc0x0123);'), ('T3', 'qcpo__mm_store_ss(o1, &vacc1x0123);')]
    pos = 0
    parts = []
    for site, text in sites:
        k = body.index(text, pos)
        parts.append(body[pos:k])
        parts.append('' if ('s_' + str(site)) in SKIP else store_assert(site))
        parts.append(text)
        pos = k + len(text)
    parts.append(body[pos:])
    body = ''.join(parts)

    externs = ('/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)\n'
               '               (Znth : {A} -> Z -> list A -> A -> A)\n'
               '               (vm_st : list (option fp32) -> list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop) (vm_nn : fp32 -> Prop) (vm_ghost : Z -> list (option fp32)) (vm_alias : Z -> Z) (vm_pos : Z -> Z) (vm_doz : Z -> Z -> Z)\n'
               '               (vdiv2 : Z -> Z) (vdiv4 : Z -> Z) (vdivs : Z -> Z -> Z)\n'
               '               (msub : Z -> Z -> list (option fp32) -> list (option fp32))\n'
               + ('               (vm_vec : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> list Z)\n'
                  '               (vm_mem2 : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list (option fp32))\n'
                  '               (vm_final : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> list (option fp32)) */\n' if rvv else
                  '               (vx_st : list (option fp32) -> list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)\n               (vx_vec : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> list Z)\n'
                  '               (vx_mem2 : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list (option fp32))\n'
                  '               (vx_final : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> list (option fp32)) */\n'))
    imports = ('/*@ Import Coq Require Import Vmc.VmcSpec */\n' + ('' if rvv else '/*@ Import Coq Require Import Vmc.VmcX86 */\n') +
               '/*@ Import Coq Require Import ' + ('VmcLayout' + str(vlen) if rvv else 'VmcLayoutX86') + '.Layout */\n')
    prefix = (imports + externs + '/*@ include strategies "vmc.strategies" */\n' +
              ('typedef unsigned long long uintptr_t;\n' if rvv else '') +
              'struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };\n'
              '#define XNN_OOB_READS\n#define XNN_UNPREDICTABLE(c) (c)\n#define XNN_UNLIKELY(c) (c)\n#define assert(c) qcp_assert(c)\n#define NULL ((void*)0)\n' +
              ('' if rvv else 'void qcp_assert(int c)\n/*@ Require c != 0 && emp\n    Ensure emp */;\n') +
              'size_t doz(size_t a, size_t b)\n'
              '/*@ Require emp\n    Ensure (a@pre <= b@pre && __return == 0) || (b@pre < a@pre && __return == a@pre - b@pre) */\n'
              '{\n  return XNN_UNPREDICTABLE(b < a) ? a - b : 0;\n}\n')
    (out / 'unit.c').write_text(header + '\n' + prefix + sig + contract + '{' + body)
    (out / 'layout').mkdir(exist_ok=True)
    tname = 'vfloat32m1_t' if rvv else '__m128'
    (out / 'layout/Layout.v').write_text(
        'From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\n'
        'Local Open Scope string_scope.\nLocal Open Scope sac.\n'
        'Definition UndefStructPred' + tname + ' (p : Z) : Assertion :=\n  UIntArray.undef_full &(p # "' + tname + '" ->ₛ "s") ' + str(N) + '.\n')
    return out / 'unit.c'


if __name__ == '__main__':
    LIB, LOW = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    if sys.argv[3] == 'rvv':
        print(gen('rvv', int(sys.argv[4]), sys.argv[5]))
    else:
        print(gen('x86', 0, sys.argv[4]))
