"""Gates of proof/check.py (qs8-f32-vcvt NEON u32 vs AVX2 u16): identity, forbidden text, token identity, contract
identity, call closure with the reviewed intrinsic contract libraries, Print Assumptions, non-emptiness witness."""
from pathlib import Path
import hashlib
import re

import witness_gate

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


FORBIDDEN = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Hypotheses|Variable|Variables|Abort|Declare)\b')


def strip_requires(text):
    """Remove `[From X] Require [Import|Export] M1 M2 ... .` sentences (module names such as AUXLib's `Axioms` are not declarations)."""
    return re.sub(r'(?m)^[ \t]*(?:From\s+\S+\s+)?Require\s+(?:Import\s+|Export\s+)?(?:[^.]|\.(?=\w))*\.(?=\s|$)', '', text)


def check_no_forbidden_text(source, generated_goal=False):
    text = strip_requires(witness_gate.strip_comments(Path(source).read_text()))
    if generated_goal:
        return
    bad = FORBIDDEN.findall(text)
    assert not bad, 'Forbidden word %s in %s' % (sorted(set(bad)), source)
    assert 'Unset Universe Checking' not in text, str(source)


def check_no_forbidden_text_str(text, what):
    code = strip_requires(witness_gate.strip_comments(text))
    bad = FORBIDDEN.findall(code)
    assert not bad, 'Forbidden word %s in %s' % (sorted(set(bad)), what)


def function_defs(text):
    """{name: (signature+contract text, body text)} of every function *defined* in preprocessed C text."""
    result = {}
    for match in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*(?:XNN_OOB_READS\s*)?(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', text, re.S):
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


DECL = re.compile(r'(?ms)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(/\*@(?:(?!\*/).)*\*/)\s*;')


def library_declarations(text):
    """{name: normalised (params, contract)} of the contract declarations of an intrinsic contract library header."""
    norm = lambda t: re.sub(r'\s+', ' ', t).strip()
    return {m.group(1): (norm(m.group(2)), norm(m.group(3))) for m in DECL.finditer(text)}


def check_closure(unit_texts, goal_texts, library, roots, intrinsics):
    """unit_texts: {(ns, stem): preprocessed C text}; goal_texts: {(ns, stem): goal .v text};
    library: {isa: {name: contract}} (frontend declarations); intrinsics: set of names the ledger lists as reviewed.
    Every function reachable from the roots must have a proved body (witnesses in a goal file) or be a reviewed library
    intrinsic whose declaration is exactly the one in the library header."""
    proved = {}
    for key, goal in goal_texts.items():
        for fn in proved_functions(goal):
            proved.setdefault(fn, set()).add(key)
    defs = {}
    for key, text in unit_texts.items():
        for fn, (_sig, body) in function_defs(text).items():
            defs.setdefault(fn, []).append((key, body))
    lib_names = {n for isa in library.values() for n in isa}
    closure, queue = {}, list(roots)
    problems = []
    while queue:
        fn = queue.pop()
        if fn in closure:
            continue
        bodies = [(k, b) for k, b in defs.get(fn, []) if k in proved.get(fn, set())]
        if bodies:
            closure[fn] = {'kind': 'proved', 'units': sorted('%s/%s' % k for k, _ in bodies)}
            for _k, body in bodies:
                queue += sorted(callees(body))
        elif fn in lib_names and fn in intrinsics:
            closure[fn] = {'kind': 'intrinsic', 'library': sorted(isa for isa in library if fn in library[isa])}
        else:
            closure[fn] = None
            problems.append(fn)
    assert not problems, 'Call closure: neither a proved body nor a reviewed library intrinsic: ' + ', '.join(sorted(problems))
    return closure


def _module_type_fields(texts):
    table = {}
    for text in texts:
        for match in re.finditer(r'Module Type (\w+)\.(.*?)End \1\.', text, re.S):
            table[match.group(1)] = (re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', match.group(2)),
                                     re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', match.group(2)))
    return table


def proof_obligations(run, units):
    """units: [(namespace, stem, checked-module)] -> [(namespace, stem, field)] over every field of VC_Correct incl. strategies."""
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


def witness_files(pkg, spec_goal_path):
    """(Statement.v text, NonEmpty.v text): the statement is generated from the QCP goal of spec.c::equivalent."""
    statement, _names = witness_gate.statement(Path(spec_goal_path).read_text())
    proof = (pkg / 'proof/witness/NonEmpty.v').read_text()
    witness_gate.check_source(proof)
    return witness_gate.HEADER + '\n' + statement, proof + '\nPrint Assumptions equivalent_pre_nonempty.\n', statement


def check_witness_log(log_path, allowlist_path):
    allowed = set(read_allowlist(allowlist_path))
    names = axiom_names(Path(log_path).read_text())
    unknown = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
    assert not unknown, 'Witness uses axioms outside the allowlist: ' + ', '.join(unknown)
    return sorted(names)
