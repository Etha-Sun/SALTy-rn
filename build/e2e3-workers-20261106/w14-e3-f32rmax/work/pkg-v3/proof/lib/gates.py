"""Gates of proof/check.py for the f32-rmax package: identity, forbidden text, token identity, call closure,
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
    text = re.sub(r'(?:From\s+\S+\s+)?Require\s[^.]*\.', '', text)   # library names such as AUXLib.Axioms are not declarations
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


def signature(text, name):
    """Whitespace-normalised `<return type> name(<params>)` of the function `name` (first definition/declaration in text)."""
    m = re.search(r'(?m)^[ \t]*((?:static[ \t]+)?(?:XNN_INLINE[ \t]+)?[A-Za-z_][\w \t\*]*?\b' + re.escape(name) + r'\s*\([^)]*\))\s*(?=/\*@|\{|;)', text)
    assert m, 'no signature of ' + name
    text = re.sub(r'\brestrict\b', '', m.group(1))
    return re.sub(r'\s*([*(),])\s*', r'\1', re.sub(r'\s+', ' ', text)).strip()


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
From VektoSpec Require Import Observation.
From RmaxF32 Require Import LaneBase Core.
From RvvLib Require Import RvvLanes.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope sets.
Local Open Scope list.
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


def witness_statement(goal_text, name='equivalent_safety_wit_1'):
    """exists the universally quantified variables and a memory state satisfying the pure hypotheses and the heap atoms
    of the Require of spec.c::equivalent (cells of the function's own locals / parameter struct are dropped)."""
    start = goal_text.index('Definition ' + name + ' ')
    body = goal_text[start:goal_text.index('|--', start)]
    binders, position = _binders(body)
    variables = [b.split(':', 1) for b in binders if not b.startswith('PreH')]
    pure = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    rest = body[position:].lstrip()
    assert rest.startswith(','), 'witness: unexpected goal shape'
    atoms = [a.strip() for a in re.split(r'\*\*', rest[1:]) if a.strip()]
    atoms = [a for a in atoms if '"' not in a]
    assert pure and atoms, 'witness: empty hypotheses'
    names = ' '.join('(%s: %s)' % (n.strip(), t.strip()) for n, t in variables)
    return ('Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n'
            % (names, ' /\\ '.join(pure), ' **\n     '.join(atoms)))


def build_witness(pkg, run, goal_path):
    """Witness.v = header + statement generated from the QCP goal + proof/witness/NonEmpty.v + closing check."""
    statement = witness_statement(Path(goal_path).read_text())
    proof = (pkg / 'proof/witness/NonEmpty.v').read_text()
    code = re.sub(r'\(\*.*?\*\)', '', proof, flags=re.S)
    assert not FORBIDDEN.search(code) and 'Declare Module' not in code and 'Abort' not in code, 'Forbidden declaration in witness proof'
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


def norm(text):
    return re.sub(r'\s+', ' ', text).strip()


def declared_contracts(text):
    """{name: (params, contract)} of every contract-only declaration in a decls.h text."""
    return {m.group(1): (norm(m.group(2)), norm(m.group(3))) for m in DECL.finditer(text)}


def audit_contract_library(name, text, allowed_exists):
    """Functional contracts: no `False`, no `exists` except the listed tail existentials."""
    problems = []
    for fn, (_params, contract_text) in declared_contracts(text).items():
        if re.search(r'\bFalse\b', contract_text):
            problems.append(fn + ': False in contract')
        if re.search(r'\bexists\b', contract_text) and fn not in allowed_exists:
            problems.append(fn + ': existential not on the allow-list')
    assert not problems, name + ': ' + '; '.join(problems)


def forwarder_check(preprocessed, wrapper, params_count):
    """After preprocessing, the body of `wrapper` is exactly `return INTRIN(p1,...,pn);` with the formal parameters
    in the original order (no constants, casts, swaps, repeats, other statements). Returns the INTRIN name."""
    flat = re.sub(r'\s+', ' ', preprocessed)
    m = re.search(r'\b' + wrapper + r' ?\(([^()]*)\) ?\{ ?(.*?) ?\}', flat)
    assert m, 'forwarder: definition not found: ' + wrapper
    params = [re.sub(r'^.*?([A-Za-z_]\w*)\s*$', r'\1', p.strip()) for p in m.group(1).split(',')]
    assert len(params) == params_count and len(set(params)) == len(params), 'forwarder: unexpected parameter list of ' + wrapper
    body = m.group(2).strip()
    m2 = re.fullmatch(r'return ([A-Za-z_]\w*) ?\(([^()]*)\) ?;', body)
    assert m2, 'not a trivial forwarder (body is not `return INTRIN(params);`): ' + wrapper + ': ' + body
    args = [a.strip() for a in m2.group(2).split(',')]
    assert args == params, 'forwarder %s: arguments %s are not the parameters %s in order' % (wrapper, args, params)
    return m2.group(1)


def param_names(params):
    return [re.sub(r'^.*?([A-Za-z_]\w*)\s*$', r'\1', p.strip()) for p in params.split(',')]


def param_types(params):
    return [re.sub(r'\s+', '', re.sub(r'([A-Za-z_]\w*)\s*$', '', p.strip())) for p in params.split(',')]


def contract_renamed_equal(wrapper_decl, intrin_decl):
    """The wrapper's contract is the INTRIN contract with the formal parameters renamed positionally (same parameter
    types and the same contract text otherwise)."""
    (wp, wc), (ip, ic) = wrapper_decl, intrin_decl
    wn, inn = param_names(wp), param_names(ip)
    if len(wn) != len(inn) or param_types(wp) != param_types(ip):
        return False
    mapping = dict(zip(wn, inn))
    renamed = re.sub(r'\b[A-Za-z_]\w*\b', lambda m: mapping.get(m.group(), m.group()), wc)
    return renamed == ic


def proof_fn_tokens(text, name):
    """Tokens of a whole function definition `<ret> name(params) {...}` (comments dropped)."""
    m = re.search(r'(?m)^(?:static[ \t]+)?(?:XNN_INLINE[ \t]+)?[A-Za-z_][\w \t\*]*?\b' + name + r'\s*\(', text)
    assert m, 'function not found: ' + name
    i = text.index('{', m.end())
    depth = 0
    for j in range(i, len(text)):
        depth += {'{': 1, '}': -1}.get(text[j], 0)
        if depth == 0:
            return tokens(text[m.start():j + 1])
    raise AssertionError('unbalanced braces: ' + name)


def check_proto_against_decls(proto_text, decls_text):
    """Every pointer-form prototype emitted by the rule tool (proof/lowered/{rvv,neon}/*.proto.h) has a contract in the
    library with the same return type, parameter count and parameter types (names ignored; unsigned long = size_t)."""
    decls = {name: params for name, (params, _c) in declared_contracts(decls_text).items()}
    seen = []
    for m in re.finditer(r'(?m)^([A-Za-z_][\w \t\*]*?)\b(qcp_p_\w+|qcpo_\w+|qcp_copy_\w+)\s*\(([^;]*)\)\s*;', proto_text):
        ret, name, params = m.group(1), m.group(2), norm(m.group(3))
        assert name in decls, 'tool prototype without library contract: ' + name
        dp = decls[name]
        dret = re.search(r'(?m)^([A-Za-z_][\w \t\*]*?)\b' + name + r'\s*\(', decls_text).group(1)
        assert re.sub(r'\s+', '', dret) == re.sub(r'\s+', '', ret), 'return type differs: ' + name
        assert len(param_types(dp)) == len(param_types(params)), 'parameter count differs: ' + name
        want = [re.sub(r'unsignedlong', 'size_t', t) for t in param_types(params)]
        have = [re.sub(r'unsignedlong', 'size_t', t) for t in param_types(dp)]
        assert want == have, 'parameter types differ for %s: %s vs %s' % (name, want, have)
        seen.append(name)
    assert seen, 'no prototypes found'
    return sorted(seen)
