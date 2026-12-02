#!/usr/bin/env python3
"""Backward-compatibility check of the x86 library against the published v1.6.6 baseline (x86/baseline-v166/).
  compat_check.py <new x86 dir> <baseline dir> <out.json>
Rules (all must hold, exit 1 otherwise):
  C1  X86Base.v / X86Lib.v / X86Range.v: the baseline file is obtained from the new file by deleting lines only
      (no baseline line is changed or removed; the new file only adds lines)
  C2  x86_contracts.h: for every memory-variant configuration of v1.6.6 (macros VEKTO_X86_*), the preprocessed baseline header
      and the preprocessed new header satisfy: every baseline declaration block (signature + /*@ ... */ contract, whitespace-normalised)
      occurs verbatim in the new header, and every baseline 'Extern Coq' entry occurs in the new header
  C3  the new flags (STORE_WORDS, MIXED_FULL) are off in all v1.6.6 configurations: with them undefined the set of declared
      function names of the new header is a superset of the baseline's and the contract text of every old name is unchanged (C2)
"""
import difflib, json, os, re, subprocess, sys

new, base, out = sys.argv[1:4]
res = dict(ok=True, checks=[])


def note(name, ok, detail=''):
    res['checks'].append(dict(name=name, ok=bool(ok), detail=str(detail)[:600]))
    if not ok:
        res['ok'] = False
    print(('PASS ' if ok else 'FAIL ') + name, str(detail)[:200])


for f in ('X86Base.v', 'X86Lib.v', 'X86Range.v'):
    a = open(os.path.join(base, f)).read().splitlines()
    b = open(os.path.join(new, f)).read().splitlines()
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    bad = [op for op in sm.get_opcodes() if op[0] in ('replace', 'delete')]
    note('C1 %s: baseline lines all kept unchanged (only additions)' % f, not bad, bad[:3])


def pp(hdr_dir, defs, tag):
    src = os.path.join(os.environ.get('TMPDIR', '/tmp'), 'compat_%s_%d.c' % (tag, os.getpid()))
    open(src, 'w').write(''.join('#define %s\n' % d for d in defs) + '#include "x86_contracts.h"\n')
    r = subprocess.run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', hdr_dir, src], capture_output=True, text=True)
    os.unlink(src)
    if r.returncode:
        sys.exit('preprocess failed: ' + r.stderr[:500])
    return r.stdout


def blocks(t):
    """declaration blocks: '<signature> /*@ ... */;'  -> normalised strings"""
    out = []
    for m in re.finditer(r'((?:void|int|float)\s+qc\w+\([^;{}]*?\)\s*/\*@.*?\*/;)', t, re.S):
        out.append(' '.join(m.group(1).split()))
    return out


def externs(t):
    m = re.search(r'/\*@ Extern Coq(.*?)\*/', t, re.S)
    return set(re.findall(r'\(([^()]*?:[^()]*?(?:\([^()]*\)[^()]*?)*)\)', m.group(1))) if m else set()


CONFIGS = {'uchar': ['VEKTO_X86_BYTES_UCHAR'], 'char_i32': ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_LOADU_SI256_I32'],
           'char': ['VEKTO_X86_BYTES_CHAR'], 'uchar_i32': ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_LOADU_SI256_I32'], 'none': []}
if os.path.exists(os.path.join(base, 'x86_contracts.h')) and 'STORE_WORDS' in open(os.path.join(base, 'x86_contracts.h')).read():       # v1.7.0 flags exist in this baseline
    if 'LOADU_SI256_U32' in open(os.path.join(base, 'x86_contracts.h')).read():
        CONFIGS.update({'uchar_u32': ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_LOADU_SI256_U32'], 'u32_only': ['VEKTO_X86_LOADU_SI256_U32']})
    CONFIGS.update({'uchar_words_mixed': ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_STORE_WORDS', 'VEKTO_X86_MIXED_FULL'], 'char_mixed': ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_MIXED_FULL']})
for tag, defs in CONFIGS.items():
    ob = pp(base, defs, 'o' + tag)
    nb = pp(new, defs, 'n' + tag)
    oset = blocks(ob)
    nset = set(blocks(nb))
    missing = [x for x in oset if x not in nset]
    note('C2[%s] all %d baseline declaration blocks occur verbatim in the new header' % (tag, len(oset)), not missing and len(oset) > 20, missing[:2])
    oe, ne = externs(ob), externs(nb)
    note('C2[%s] all %d baseline Extern Coq entries occur in the new header' % (tag, len(oe)), oe <= ne and len(oe) > 50, sorted(oe - ne)[:5])
    names_o = set(re.findall(r'qc\w+(?=\()', ' '.join(oset)))
    names_n = set(re.findall(r'qc\w+(?=\()', ' '.join(nset)))
    note('C3[%s] declared names: baseline subset of new; new adds %d names' % (tag, len(names_n - names_o)), names_o <= names_n, len(names_n - names_o))
json.dump(res, open(out, 'w'), indent=1)
sys.exit(0 if res['ok'] else 1)
