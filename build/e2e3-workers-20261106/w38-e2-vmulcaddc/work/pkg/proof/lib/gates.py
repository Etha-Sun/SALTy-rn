"""Mechanical gates used by proof/check.py: call closure and contract equality (COMMON-RULES audit 11-09, items 1 and 6)."""
import hashlib
import re
from pathlib import Path

KEYWORDS = {'if', 'while', 'for', 'switch', 'return', 'sizeof', 'else', 'do'}
# callees that are not intrinsics of the unified library but are declared in the unit prefix by gen_unit.py
LOCAL = {'doz': 'function body present in the unit and proved (its VCs are in VC_Correct)',
         'qcp_assert': 'assert(c) as a proof obligation: the contract requires c != 0, proved at every call site'}


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def strip_comments(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    return re.sub(r'//[^\n]*', ' ', text)


def function_text(unit, name):
    """(signature and contract, body or None) of the function `name` in a unit file."""
    i = unit.index('void %s(' % name) if ('void %s(' % name) in unit else unit.index('size_t %s(' % name)
    j = unit.index('/*@ With', i) if '/*@ With' in unit[i:i + 4000] else unit.index('/*@ Require', i)
    k = unit.index('*/', j) + 2
    head = unit[i:k]
    rest = unit[k:].lstrip()
    if not rest.startswith('{'):
        return head, None
    depth = 0
    for p, c in enumerate(rest):
        depth += c == '{'
        depth -= c == '}'
        if depth == 0:
            return head, rest[:p + 1]
    raise ValueError('unbalanced braces in ' + name)


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def check_closure(unit_text, header_text, kernel):
    """Every callee of `kernel` is either an intrinsic whose prototype and contract are in the library header (the unit starts
    with that header verbatim) or one of the LOCAL names declared by gen_unit.py.  Returns {callee: provenance}."""
    assert unit_text.startswith(header_text), 'unit does not start with the verbatim library header'
    _, body = function_text(unit_text, kernel)
    assert body is not None, 'kernel has no body in the unit'
    code = strip_comments(body)
    macros = set(re.findall(r'(?m)^\s*#\s*define\s+([A-Za-z_]\w*)\s*\(', unit_text))   # function-like macros are expanded by the preprocessor
    callees = sorted({m.group(1) for m in re.finditer(r'\b([A-Za-z_]\w*)\s*\(', code)} - KEYWORDS - macros)
    out = {}
    for c in callees:
        if c in LOCAL:
            _, b = function_text(unit_text, c) if c == 'doz' else (None, 'declared')
            assert b is not None, 'local callee without a body: ' + c
            out[c] = LOCAL[c]
        else:
            m = re.search(r'\b%s\s*\([^;{}]*?\)\s*/\*@' % re.escape(c), header_text)
            assert m, 'callee %s has no contract in the reviewed intrinsic library header' % c
            # the declaration in the unit is the library's text, and it has no body there
            assert re.search(r'\b%s\s*\([^;{}]*?\)\s*/\*@.*?\*/\s*;' % re.escape(c), header_text, re.S), 'callee %s: not a bodiless contract' % c
            out[c] = 'intrinsic (library header)'
    return out


def check_kernel_contract_equal(proof_unit, spec_unit, name):
    """The contract the spec unit uses for kernel `name` equals, whitespace-normalised, the contract under which the kernel
    body was proved (same function name and signature)."""
    a, body = function_text(proof_unit, name)
    b, nobody = function_text(spec_unit, name)
    assert body is not None and nobody is None
    assert norm(a) == norm(b), 'contract of %s differs between the proof unit and the spec unit' % name
    return len(norm(a))
