"""Gates of proof/check.py for the f32-ibilinear package: identity, forbidden text, token identity, call closure,
Print Assumptions, non-emptiness witness."""
from pathlib import Path
import hashlib
import re

LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)
KEYWORDS = {'if', 'while', 'for', 'return', 'sizeof', 'switch', 'do', 'else'}


def tokens(text):
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


def fn_tokens(text, name):
    m = re.search(r'(?m)^static XNN_INLINE[^;{]*?\b' + name + r'\s*\(', text)
    assert m, 'function not found: ' + name
    i = text.index('{', m.end())
    depth = 0
    for j in range(i, len(text)):
        depth += {'{': 1, '}': -1}.get(text[j], 0)
        if depth == 0:
            return tokens(text[m.start():j + 1])
    raise AssertionError('unbalanced braces: ' + name)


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


def check_no_forbidden_text(source, generated_goal=False):
    text = re.sub(r'\(\*.*?\*\)', '', Path(source).read_text(), flags=re.S)
    # library names in import sentences (AUXLib's module `Axioms`) are not declarations
    text = re.sub(r'(?:From\s+\S+\s+)?Require\s+(?:Import|Export)?[^.]*\.', '', text)
    if generated_goal:
        return
    assert not FORBIDDEN.search(text), 'Forbidden declaration in ' + str(source)
    assert 'Declare Module' not in text and 'Unset Universe Checking' not in text, str(source)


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


def callees(body):
    code = re.sub(r'/\*.*?\*/', '', body, flags=re.S)
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', code) if n not in KEYWORDS}


def proved_functions(goal_text):
    """Functions with a body that has verification conditions in this goal file (witness names `<fn>_<kind>_wit_<n>`)."""
    return set(re.findall(r'(?m)^Definition (\w+?)_(?:safety|return|entail|partial_solve)_wit_\d+(?:_pure|_aux)? ', goal_text))


def contract(text):
    m = re.search(r'/\*@ With.*?\*/|/\*@ Require.*?\*/', text, re.S)
    assert m, 'no contract'
    return re.sub(r'\s+', ' ', m.group())


def _module_type_fields(texts):
    table = {}
    for text in texts:
        for match in re.finditer(r'Module Type (\w+)\.(.*?)End \1\.', text, re.S):
            table[match.group(1)] = (re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', match.group(2)),
                                     re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', match.group(2)))
    return table


def proof_obligations(run, units):
    """units: [(namespace, stem, checked-module path)] -> [(namespace, stem, field)] over every field of VC_Correct incl. strategies."""
    texts = [p.read_text() for p in sorted((run / 'coq').glob('*/*_goal.v'))]
    table = _module_type_fields(texts)

    def fields(name, seen=()):
        axioms, includes = table[name]
        out = list(axioms)
        for inc in includes:
            assert inc not in seen
            out += fields(inc, seen + (name,))
        return out

    result = []
    for namespace, stem, _ in units:
        goal = (run / 'coq' / namespace / (stem + '_goal.v')).read_text()
        match = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal, re.S)
        assert match, namespace + '/' + stem
        axioms = re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', match.group(1))
        for inc in re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', match.group(1)):
            axioms += fields(inc)
        result += [(namespace, stem, a) for a in axioms]
    assert result, 'No proof obligations'
    return result


def final_check_text(units, obligations):
    lines = []
    for namespace, stem, module in units:
        lines.append('Require %s.%s_goal.' % (namespace, stem))
        lines.append('Require %s.%s.' % (namespace, module[0]))
    for namespace, stem, module in units:
        lines.append('Module Check_%s_%s : %s.%s_goal.VC_Correct := %s.%s.%s.' % (
            namespace, stem, namespace, stem, namespace, module[0], module[1]))
    for index, (namespace, stem, field) in enumerate(obligations):
        lines.append('Redirect "pa_%d" Print Assumptions Check_%s_%s.%s.' % (index, namespace, stem, field))
    return '\n'.join(lines) + '\n'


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
    if 'Closed under the global context' in output:
        return set()
    header = re.search(r'(?m)^Axioms:', output)
    assert header, 'Unrecognised Print Assumptions output: ' + output[:300]
    names = set(re.findall(r'(?m)^(\S+)\s*:', output[header.end():]))
    assert names, 'Axioms block without names: ' + output[:300]
    assert 'Section Variables' not in output and 'Opaque' not in output, 'Unexpected assumption kind'
    return names


def check_assumptions(run, obligations, allowlist_path):
    allowed = read_allowlist(allowlist_path)
    seen = {}
    for index, (namespace, stem, field) in enumerate(obligations):
        path = run / 'jobs' / 'FinalCheck' / ('pa_%d.out' % index)
        assert path.is_file(), 'Missing Print Assumptions output for ' + field
        for name in axiom_names(path.read_text()):
            seen.setdefault(name, []).append(field)
    unknown = sorted(set(seen) - set(allowed))
    assert not unknown, 'Axioms outside the allowlist: ' + ', '.join(unknown)
    return {'obligations': len(obligations), 'axioms_used': {k: len(v) for k, v in sorted(seen.items())}}


WITNESS_HEADER = """From Coq Require Import ZArith Lia List.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
From AUXLib Require Import ListLib.
From IbSpec Require Import IbSpec.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Open Scope sets.
"""


def _binders(body):
    position = body.index('forall') + len('forall')
    out = []
    while True:
        while body[position].isspace():
            position += 1
        if body[position] != '(':
            break
        depth, begin = 0, position
        while True:
            depth += (body[position] == '(') - (body[position] == ')')
            position += 1
            if depth == 0:
                break
        out.append(body[begin + 1:position - 1])
    return out, position


def build_witness(pkg, run, goal_path):
    """Witness.v: the statement is generated from the QCP goal `equivalent_partial_solve_wit_1_pure` (hypotheses = Require of
    spec.c::equivalent; spatial = the Require's heap atoms, local-variable cells of the function frame dropped),
    followed by proof/witness/NonEmpty.v (a concrete instance)."""
    goal = Path(goal_path).read_text()
    start = goal.index('Definition equivalent_partial_solve_wit_1_pure')
    body = goal[start:goal.index('|--', start)]
    binders, position = _binders(body)
    variables = [b.split(':', 1) for b in binders if not b.startswith('PreH')]
    pure = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    lines = [l.strip().lstrip('*').strip() for l in body[position:].splitlines()]
    spatial = [l for l in lines if l.startswith('(') and not l.startswith('((( &(')]
    assert pure and spatial, 'witness: empty hypotheses'
    names = ' '.join('(%s: %s)' % (n.strip(), t.strip()) for n, t in variables)
    statement = ('Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n'
                 % (names, ' /\\ '.join(pure), ' **\n     '.join(spatial)))
    proof = (pkg / 'proof/witness/NonEmpty.v').read_text()
    code = re.sub(r'\(\*.*?\*\)', '', proof, flags=re.S)
    assert not FORBIDDEN.search(code) and 'Declare Module' not in code, 'Forbidden declaration in witness proof'
    text = (WITNESS_HEADER + statement + '\n' + proof +
            '\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\n'
            'Print Assumptions witness_check.\n')
    path = run / 'Witness.v'
    path.write_text(text)
    return path, statement


def check_witness_log(run, allowlist_path):
    allowed = set(read_allowlist(allowlist_path))
    names = axiom_names((run / 'Witness.log').read_text())
    unknown = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
    assert not unknown, 'Witness uses axioms outside the allowlist: ' + ', '.join(unknown)
    return sorted(names)


DECL = re.compile(r'(?ms)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(/\*@(?:(?!\*/).)*\*/)\s*;')
DEF = re.compile(r'(?ms)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(/\*@(?:(?!\*/).)*\*/)\s*\{')


def _norm(text):
    return re.sub(r'\s+', ' ', text).strip()


def check_neon_contracts(pkg, stems):
    """Contract identity of the NEON shim: shim/neon/decls.h (what the kernel unit sees) == the contract of the
    unit that defines the function == every callee declaration inside the other units."""
    decls = {m.group(1): (_norm(m.group(2)), _norm(m.group(3)))
             for m in DECL.finditer((pkg / 'shim/neon/decls.h').read_text())}
    defined = {}
    declared = []
    for stem in stems:
        text = (pkg / 'shim/neon/units' / (stem + '.c')).read_text()
        for m in DEF.finditer(text):
            assert m.group(1) not in defined, 'defined twice: ' + m.group(1)
            defined[m.group(1)] = (stem, _norm(m.group(2)), _norm(m.group(3)))
        for m in DECL.finditer(text):
            declared.append((stem, m.group(1), _norm(m.group(2)), _norm(m.group(3))))
    assert set(defined) == set(stems), 'unit stem does not define exactly its function: ' + str(set(defined) ^ set(stems))
    for stem, name, params, contract_text in declared:
        assert name in defined, 'declaration of undefined function %s in %s' % (name, stem)
        assert (params, contract_text) == defined[name][1:], 'callee declaration of %s in %s differs from its definition' % (name, stem)
    for name, (params, contract_text) in decls.items():
        assert name in defined, 'decls.h declares %s with no proved definition' % name
        assert (params, contract_text) == defined[name][1:], 'decls.h contract of %s differs from its unit' % name
    return sorted(decls)


def declared_functions(text):
    """Names of the functions declared with a contract (no body) in a header such as decls.h."""
    return [m.group(1) for m in DECL.finditer(text)]
