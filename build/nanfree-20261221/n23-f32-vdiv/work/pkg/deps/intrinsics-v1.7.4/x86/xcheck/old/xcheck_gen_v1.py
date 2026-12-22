#!/usr/bin/env python3
"""Generate the cross-check Coq files: for every register-level x86 contract of every approved package, the statement that
the package's named Coq function equals the library function (on the package's own preconditions), and, when the library
function is a relation (NaN-relation contracts), that the package function's value satisfies it.
Usage: xcheck_gen.py <inventory.json> <outdir>.   One file XC_<pkg>.v per package + manifest xc_manifest.json."""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools'))
from ops import OPS, W, IMM_MAX

inv = json.load(open(sys.argv[1]))
outdir = sys.argv[2]
os.makedirs(outdir, exist_ok=True)
LIB = {o['cname']: o for o in OPS}
IMPORTS = {   # package -> (logical namespaces, import lines)
 'W02': 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.',
 'W06': 'From AvxL Require Import AvxModel AvxLists.',
 'W07': 'From PreluSpec Require Import PreluCore.\nFrom X86Contracts Require Import X86Lanes X86Lists.',
 'W08': 'From IbSseLib Require Import SseLanes.',
 'W09': 'From VektoAvx2 Require Import Lanes.',
 'W10': 'From SigLanes Require Import LaneBase AvxLanes AvxLists.',
 'W12': 'From AvxM Require Import AvxModel.',
 'W15': 'From AvxX Require Import LaneBase AvxLanes AvxLists.',
 'W16': 'From VcvtLanes Require Import LaneBase LaneLists FpCompute AvxLanes.',
 'W21': 'From X86Lanes Require Import AvxLists.',
 'W24': 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.',
 'W27': 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.',
}
CEX = {('W10', '_mm256_add_ps'), ('W10', '_mm256_sub_ps'), ('W10', '_mm256_mul_ps'), ('W10', '_mm256_div_ps'),
       ('W27', '_mm256_mul_ps'), ('W27', '_mm_mul_ps'), ('W27', '_mm_add_ps'), ('W27', '_mm_sub_ps'), ('W27', '_mm256_fmadd_ps'), ('W27', '_mm256_fnmadd_ps'),
       ('W07', '_mm256_add_ps'), ('W07', '_mm256_mul_ps'), ('W08', '_mm_add_ps'), ('W08', '_mm_sub_ps'), ('W08', '_mm_mul_ps'),
       ('W09', '_mm256_sub_ps'), ('W09', '_mm256_mul_ps'), ('W09', '_mm256_fmadd_ps'), ('W09', '_mm256_fmsub_ps')}
BASE = ['agen', 'lw1', 'lw2', 'lw3', 'byte', 's8', 's16', 'half', 'pk4', 'pk2', 'sat8', 'sat16', 'u32', 's32', 'bits32', 'of32', 'l_and', 'l_or',
        'l_xor', 'l_andnot', 'l_blendv_ps', 'l_blendv_epi8', 'l_add_epi32', 'l_sub_epi32', 'l_mullo_epi32', 'l_cmpgt_epi32', 'l_slli_epi32',
        'l_srli_epi32', 'l_sra_epi32', 'lb2', 'lb2s', 'l_max_epu8', 'l_min_epu8', 'l_max_epi8', 'l_min_epi8', 'l_sub_epi8', 'l_subs_epi8', 'l_adds_epi16']
VGEN = {'W12': 'vgen (g) (n)', 'W21': 'vgen (n) (g)'}
def gen_lemmas(pk, names):
    out = []
    if 'agen' in names:
        for n in (8, 4, 2):
            out.append('Lemma pg%d : forall {A : Type} (g : Z -> A), agen %d g = [%s].\nProof. intros. reflexivity. Qed.' % (n, n, '; '.join('g %d' % i for i in range(n))))
    if pk in VGEN:
        for n in (8, 4):
            call = 'vgen g %d' % n if pk == 'W12' else 'vgen %d g' % n
            out.append('Lemma vg%d : forall (g : Z -> Z), %s = [%s].\nProof. intros. reflexivity. Qed.' % (n, call, '; '.join('g %d' % i for i in range(n))))
    return '\n'.join(out) + '\n' if out else ''
LIBNAME = lambda it: 'X86Lib.x86' + it['cname']


def split_top(s, sep=','):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([': d += 1
        if ch in ')]': d -= 1
        if ch == sep and d == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


def parse_params(ps):
    res = []
    for p in split_top(ps):
        p = p.strip()
        m = re.match(r'(.*?)(\w+)\s*$', p)
        res.append((m.group(1).strip(), m.group(2)))
    return res


def tr_pure(c):
    c = c.replace('@pre', '').replace('&&', '/\\').replace('==', '=').replace('%', ' mod ').replace('!=', '<>')
    return c


def lib_pre(o, scal):
    if 'imm' not in o['params']:
        return None
    return '0 <= %s < %d' % (scal, IMM_MAX.get(o['cname'], 256))


def process(pk, key, cname, e):
    o = LIB.get(cname.replace('qcpo_', '', 1))
    if o is None or o['cls'] == 'ex':
        return None, 'not a register-level library op'
    ctr = e['contract']
    m = re.match(r'/\*@\s*(With (.*?))?\s*Require (.*?) Ensure (.*) \*/$', ctr)
    if not m:
        return None, 'unparsable contract'
    wth, req, ens = m.group(2) or '', m.group(3), m.group(4)
    binders = re.findall(r'\((\w+)\s*:\s*([^)]*?)\)', wth)
    params = parse_params(e['params'])
    if o['ret'] in W:
        params = params[1:]          # qcp_r
    pnames = [p[1] for p in params]
    ptypes = [p[0] for p in params]
    # register bindings  a0->s -> var
    regvar = {}
    is64 = 'UInt64Array' in req
    for pn, w, var in re.findall(r'U(?:Int|Int64)Array::full\((\w+)->s, (\d+), (\w+)\)', req):
        regvar[pn] = (var, int(w))
    # ensure call (a named function with arguments, or a bare identifier: identity / constant)
    CALL = r'((?:\w+)\((?:[^()]|\([^()]*\))*\)|\w+)'
    if o['ret'] in W:
        mm = re.search(r'qcp_r@pre->s, \d+, ' + CALL + r'\)', ens)
    elif o['ret'] == 'int':
        mm = re.search(r'__return == ' + CALL, ens)
    else:
        mm = re.search(r'bits32\(__return\) == ' + CALL, ens)
    if not mm:
        return None, 'no named-function call in Ensure'
    call = mm.group(1)
    mc = re.match(r'(\w+)\((.*)\)$', call)
    if mc:
        pf, pargs = mc.group(1), split_top(mc.group(2)) if mc.group(2).strip() else []
    else:
        pf, pargs = call, []
    if pf in ('app',):
        return None, 'composite'
    if any('Znth' in a for a in pargs):
        return None, 'Znth-pattern arguments (manual statement)'
    identity = bool(mc is None and call in [v for v, _ in binders])
    # package -> Coq arg expression
    scal = {}
    pargs_c = []
    for a in pargs:
        if a.endswith('@pre'):
            pn = a[:-4]
            if pn not in pnames: return None, 'unknown scalar ' + a
            idx = pnames.index(pn)
            scal[pn] = ptypes[idx]
            pargs_c.append(pn)
        else:
            pargs_c.append(a)
    # constants from `p == c`
    consts = dict(re.findall(r'\b(\w+) == (-?\d+)\b', req))
    # library args in library param order
    largs = []
    ri = 0
    for j, p in enumerate(o['params']):
        pn = pnames[j] if j < len(pnames) else None
        if p in W:
            if pn not in regvar: return None, 'register %s not bound' % pn
            largs.append('(X86Lib.split64 %s)' % regvar[pn][0] if is64 else regvar[pn][0])
        else:
            if pn in scal: largs.append(pn)
            elif pn in consts: largs.append(consts[pn])
            else: return None, 'scalar %s has no value' % pn
    # statement
    qv = ['(%s : %s)' % (v, t.strip()) for v, t in binders]
    for pn, t in scal.items():
        if pn not in [v for v, _ in binders]:
            qv.append('(%s : %s)' % (pn, 'fp32' if t.strip() == 'float' else 'Z'))
    hyps = []
    for pn, (var, w) in regvar.items():
        if var in [v for v, _ in binders]:
            hyps += ['Zlength %s = %d' % (var, w), ('lanes64_ok %s' if is64 else 'lanes_ok %s') % var]
    pure = []
    for c in split_top(req, '&'):   # crude: split on single & of &&
        pass
    for c in re.split(r'\s&&\s', req):
        if '::' in c or ' * ' in c:
            c = c.split(' * ')[0] if '::' not in c.split(' * ')[0] else ''
        c = c.strip()
        if c and '::' not in c and not re.search(r'\bpointer_offset\b', c):
            ids = set(re.findall(r'[A-Za-z_]\w*', tr_pure(c)))
            if ids <= (set(scal) | {'mod'}) and ids:
                pure.append(tr_pure(c))
    lp = None
    scalar_imm = [pn for pn in scal if o['params'][pnames.index(pn)] == 'imm'] if scal else []
    if scalar_imm:
        lp = '0 <= %s < %d' % (scalar_imm[0], IMM_MAX.get(o['cname'], 256))
    cx = o['cname']
    libfn = 'X86Lib.x86' + cx
    libcall = '%s %s' % (libfn, ' '.join(largs)) if largs else libfn
    pkcall = '%s %s' % (pf, ' '.join(pargs_c)) if pargs_c else pf
    if is64 and o['ret'] in W:
        pkcall = 'X86Lib.split64 (%s)' % pkcall
    ident = '%s_%s' % (pk, cx.lstrip('_'))
    if key != pk:
        ident += '_' + re.sub(r'\W', '_', key.split(':')[1].split('/')[-1])
    names = set(n for n, d in e['defs'].items() if d['text'].lstrip().startswith(('Definition', 'Fixpoint')))
    return dict(id=ident, pk=pk, cname=cx, op=o, qv=qv, hyps=hyps, pure=pure, lp=lp, libcall=libcall, pkcall=pkcall,
                pf=pf, names=sorted(names), rel=(o['cls'] == 'rel'), ret=o['ret'], w=W.get(o['ret'], 0),
                regs=[v for pn, (v, w_) in regvar.items()], scal=list(scal)), None


def emit():
    per = {}
    skipped = []
    for cname, ents in inv['functions'].items():
        for key, e in ents.items():
            pk = key.split(':')[0]
            r, why = process(pk, key, cname, e)
            if r is None:
                skipped.append((pk, cname, why))
            else:
                per.setdefault(pk, []).append(r)
    manifest = dict(statements=[], skipped=skipped)
    for pk, items in sorted(per.items()):
        L = ['(* GENERATED by lib/x86/xcheck/xcheck_gen.py: package %s named functions vs the library (register-level contracts). *)' % pk,
             'From Coq Require Import ZArith List Lia Bool.', 'From AUXLib Require Import ListLib.', 'From SimpleC.SL Require Import FloatLib.',
             IMPORTS[pk], 'Require X86Lib.X86Base. Require X86Lib.X86Lib. From X86Lib Require Import Xtac.',
             'Import ListNotations.', 'Local Open Scope Z_scope.', '']
        for it in items:
            hyp = it['hyps'] + it['pure']
            if it['lp']: hyp.append(it['lp'])
            hs = ' -> '.join(hyp + ['']) if hyp else ''
            key = (it['pk'], it['cname'])
            if key in CEX:
                ws = ['(repeat 0 %d)' % it['w'], '(repeat 2143289344 %d)' % it['w'], '(repeat 0 %d)' % it['w']]
                sub = lambda s: re.sub(r'\b(%s)\b' % '|'.join(re.escape(r) for r in it['regs']), lambda m_: ws[it['regs'].index(m_.group(1))], s)
                if it['rel']:
                    rel = 'X86Lib.R%s %s (%s)' % (it['cname'], ' '.join(sub(r) for r in it['regs']), sub(it['pkcall']))
                    L.append('Lemma xcx_%s : ~ %s.' % (it['id'], rel))
                    L.append('Proof. intros [_ H]. specialize (H 0 ltac:(lia)). vm_compute in H. first [discriminate | (destruct H as [H|H]; discriminate)]. Qed.\n')
                    kind = 'cex-rel'
                else:
                    L.append('Lemma xcx_%s : Znth 0 (%s) 0 <> Znth 0 (%s) 0.' % (it['id'], sub(it['pkcall']), sub(it['libcall'])))
                    L.append('Proof. vm_compute. intro H. discriminate H. Qed.\n')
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
                nm = [n for n in it['names'] if n not in ('agen', 'vgen')]
                unf = ', '.join(nm + [LIBNAME(it)] + ['X86Base.' + n for n in BASE if n != 'agen'])
                rws = ['agen8_base', 'agen4_base', 'agen2_base']
                if 'agen' in it['names']: rws += ['pg8', 'pg4', 'pg2']
                if it['pk'] in VGEN: rws += ['vg8', 'vg4']
                if it['rel']:
                    L.append('Proof. (* XPROOF %s *) Admitted.\n' % it['id'])
                else:
                    L.append('Proof. intros; xdestr; unfold %s; rewrite ?%s; xfin. Qed.\n' % (unf, ', ?'.join(rws)))
            manifest['statements'].append(dict(id=it['id'], pk=it['pk'], cname=it['cname'], kind=kind, names=it['names'], lp=it['lp'],
                                              nhyp=len(hyp), pure=it['pure'], pf=it['pf']))
        text = '\n'.join(L) + '\n'
        i0 = text.index('Lemma ')
        header, rest = text[:i0], text[i0:]
        for blk in re.split(r'(?m)^(?=Lemma )', rest):
            if not blk.strip(): continue
            nm = re.match(r'Lemma (\w+)', blk).group(1)
            names_used = []
            mm_ = [s for s in manifest['statements'] if s['id'] == nm[3:] or 'xc_' + s['id'] == nm or 'xcx_' + s['id'] == nm]
            if mm_: names_used = mm_[0]['names']
            open(os.path.join(outdir, 'XCL_%s.v' % nm), 'w').write(header + gen_lemmas(pk, names_used) + blk)
            manifest.setdefault('files', []).append(dict(pk=pk, file='XCL_%s.v' % nm, lemma=nm))
    json.dump(manifest, open(os.path.join(outdir, 'xc_manifest.json'), 'w'), indent=1)
    print({pk: len(v) for pk, v in per.items()}, 'skipped', len(skipped))
    from collections import Counter
    print(Counter(s[2] for s in skipped))


emit()
