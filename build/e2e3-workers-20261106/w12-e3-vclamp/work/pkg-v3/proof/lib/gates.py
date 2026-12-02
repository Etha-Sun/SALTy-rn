"""Gates of proof/check.py for the vclamp package: identity, forbidden text, token identity, call closure,
Print Assumptions, non-emptiness witness."""
from pathlib import Path
import hashlib
import re

LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)
KEYWORDS = {'if', 'while', 'for', 'return', 'sizeof', 'switch', 'do', 'else'}


def tokens(text):
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


def sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def tree_sha(root):
    root = Path(root)
    lines = ''.join(p.relative_to(root).as_posix() + '\0' + sha_file(p) + '\n'
                    for p in sorted(root.rglob('*')) if p.is_file())
    return hashlib.sha256(lines.encode()).hexdigest()


def check_identity(pkg, ledger):
    for name, info in ledger['sources'].items():
        assert sha_file(pkg / info['path']) == info['sha256'], 'Source changed: ' + name
    for name, info in ledger['trees'].items():
        assert tree_sha(pkg / info['path']) == info['tree_sha256'], 'Tree changed: ' + name


FORBIDDEN = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Hypotheses|Variable|Variables)\b')
# the only permitted declarations: the ABI size of the opaque struct type __m256i (ledger: environment premise x86_64 SysV ABI)
HSZ_AXIOM = 'Axiom Hsz : sizeof("__m256i") = 32.'
HSZ_HYP = 'Hypothesis Hsz : sizeof("__m256i") = 32.'


def check_no_forbidden_text(source, generated_goal=False):
    text = re.sub(r'\(\*.*?\*\)', '', Path(source).read_text(), flags=re.S)
    if generated_goal:
        return
    lines = text.splitlines()
    kept = []
    stack = []      # open Section / Module blocks; Variable(s)/Hypothesis(es) are only tolerated directly inside a Section (discharged at End)
    for l in lines:
        if l.strip() in (HSZ_AXIOM, HSZ_HYP):
            continue
        opener = re.match(r'\s*(Section|Module(?: Type)?)\s+(\w+)\b(?!.*:=).*\.\s*$', l)
        if opener:
            stack.append((opener.group(1), opener.group(2)))
        closer = re.match(r'\s*End\s+(\w+)\s*\.\s*$', l)
        if closer:
            assert stack and stack[-1][1] == closer.group(1), 'Unbalanced End %s in %s' % (closer.group(1), source)
            stack.pop()
        if re.match(r'\s*(Variables?|Hypothes[ie]s)\b', l) and stack and stack[-1][0] == 'Section':
            continue
        kept.append(re.sub(r'^(From AUXLib Require Import .*?)\bAxioms\b', r'\1', l))
    assert not FORBIDDEN.search('\n'.join(kept)), 'Forbidden declaration in ' + str(source)
    assert 'Declare Module' not in text and 'Unset Universe Checking' not in text, str(source)
    n_ax = sum(l.strip() == HSZ_AXIOM for l in lines)
    assert n_ax == 0 or Path(source).name == 'HszAx.v', 'Axiom Hsz outside HszAx.v: ' + str(source)


def function_defs(text):
    """{name: (signature+contract text, body text)} of every function *defined* in preprocessed C text."""
    result = {}
    for match in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', text, re.S):
        name = match.group(1)
        position = match.end()
        depth = 1
        while depth:
            depth += (text[position] == '{') - (text[position] == '}')
            position += 1
        result[name] = (text[match.start():match.end() - 1], text[match.end():position - 1])
    return result


DECL = re.compile(r'(?ms)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(/\*@(?:(?!\*/).)*\*/)\s*;')


def declared_functions(text):
    """Functions declared with a contract and no body (intrinsic contracts) in preprocessed C text."""
    return {m.group(1) for m in DECL.finditer(text)}


def callees(body):
    code = re.sub(r'/\*.*?\*/', '', body, flags=re.S)
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', code) if n not in KEYWORDS}


def proved_functions(goal_text):
    """Functions with a body that has verification conditions in this goal file (witness names `<fn>_<kind>_wit_<n>`)."""
    return set(re.findall(r'(?m)^Definition (\w+?)_(?:safety|return|entail|partial_solve)_wit_\d+(?:_pure|_aux)? ', goal_text))


def _module_type_fields(texts):
    table = {}
    for text in texts:
        for match in re.finditer(r'Module Type (\w+)\.(.*?)End \1\.', text, re.S):
            table[match.group(1)] = (re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', match.group(2)),
                                     re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', match.group(2)))
    return table


def vc_fields(goal_texts, goal):
    """Names of all fields of VC_Correct of `goal` (own axioms and included strategy modules)."""
    table = _module_type_fields(goal_texts)
    match = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal, re.S)
    assert match
    axioms = re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', match.group(1))

    def fields(name, seen=()):
        own, includes = table[name]
        out = list(own)
        for inc in includes:
            assert inc not in seen
            out += fields(inc, seen + (name,))
        return out

    for inc in re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', match.group(1)):
        axioms += fields(inc)
    return axioms


def read_allowlist(path):
    names = {}
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        name, _, why = line.partition('#')
        names[name.split()[0]] = why.strip()
    return names


def axiom_names(output):
    header = re.search(r'(?m)^Axioms:', output)
    if not header:
        assert 'Closed under the global context' in output, 'Unrecognised Print Assumptions output: ' + output[:300]
        return set()
    names = set(re.findall(r'(?m)^(\S+)\s*:', output[header.end():])) - {'Axioms'}
    assert names, 'Axioms block without names: ' + output[:300]
    assert 'Section Variables' not in output and 'Opaque' not in output, 'Unexpected assumption kind'
    return names


def allowed(name, allowlist):
    return any(a == name or a.endswith('.' + name) for a in allowlist)


WITNESS_HEADER = """From Coq Require Import ZArith Lia List.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope sets.
"""


def _groups(text, pos):
    res = []
    while True:
        while text[pos].isspace():
            pos += 1
        if text[pos] != '(':
            return res, pos
        depth, begin = 0, pos
        while True:
            depth += (text[pos] == '(') - (text[pos] == ')')
            pos += 1
            if depth == 0:
                break
        res.append(text[begin + 1:pos - 1])


def witness_statement(goal_text, fn, params_struct):
    """Statement of the non-emptiness of spec.c::<fn>'s Require, read off the QCP goal `<fn>_partial_solve_wit_1_aux`:
    every PreH hypothesis is a conjunct; the array atoms and the two params-field stores are the spatial part (the
    local-variable cells of the function frame are not part of the Require).  The address of a params field is an
    uninterpreted QCP parameter (eval_addr_expr), so the statement is relative to the layout of the params struct:
    scalar.min at params_pre+0 and scalar.max at params_pre+4 (two 4-byte fields)."""
    i = goal_text.index('Definition %s_partial_solve_wit_1_aux' % fn)
    body = goal_text[i:goal_text.index('\n.\n', i)]
    binders, pos = _groups(body, body.index('forall') + 6)
    assert body[pos] == ','
    lhs = body[pos + 1:body.index('|--')]
    variables = [b for b in binders if not b.startswith('PreH') and not b.startswith('params_pre')]
    pre = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    atoms = [re.sub(r'\s+', ' ', l.strip().lstrip('*').strip()) for l in lhs.splitlines() if l.strip()]
    spatial = [a for a in atoms if a.startswith('(CharArray.') or a.startswith('(UCharArray.') or a.startswith('((&((params_pre)')]
    assert len(spatial) == len(atoms) == 5, atoms
    stores = [a for a in spatial if a.startswith('((&')]
    assert len(stores) == 2 and '"min"' in stores[0] and '"max"' in stores[1], stores
    addr = lambda a: re.match(r'^\(\((&\(.*?\))\) # ', a).group(1)
    layout = ' /\\\n    '.join('(%s) = params_pre + %d' % (addr(a), 4 * k) for k, a in enumerate(stores))
    ex = ' '.join('(%s: %s)' % tuple(x.strip() for x in b.split(':', 1)) for b in variables)
    text = ('Definition equivalent_pre_satisfiable : Prop :=\n'
            '  forall (params_pre : Z),\n'
            '    params_pre mod 4 = 0 -> 64 <= params_pre -> params_pre <= 4294967296 ->\n'
            '    %s ->\n'
            '  exists %s (s : model),\n'
            '    %s /\\\n'
            '    (%s) s.\n') % (layout, ex, ' /\\\n    '.join(pre), '\n     ** '.join(spatial))
    return text, [v.split(':')[0].strip() for v in variables]
