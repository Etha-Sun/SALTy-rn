"""Mechanical gates used by proof/check.py: call closure and contract equality (COMMON-RULES audit 11-09, items 1 and 6)."""
import hashlib
import re
from pathlib import Path

KEYWORDS = {'if', 'while', 'for', 'switch', 'return', 'sizeof', 'else', 'do'}
# callees that are not intrinsics of the unified library
LOCAL_BUILTIN = {'qcp_assert': 'assert(c) as a proof obligation: the contract requires c != 0, proved at every call site'}


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def strip_comments(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    return re.sub(r'//[^\n]*', ' ', text)


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def find_function(unit, name):
    """(head incl. contract, body or None) of the first definition or declaration of `name` in a unit text (comments kept)."""
    m = re.search(r'(?m)^(?:static\s+)?(?:XNN_INLINE\s+)?[A-Za-z_][\w \*]*?\b%s\s*\(' % re.escape(name), unit)
    if not m:
        return None, None
    i = m.start()
    k = unit.find('/*@', i)
    j = unit.find('{', i)
    sem = unit.find(';', i)
    # contract between the signature and the body / semicolon
    c = None
    if k != -1 and (j == -1 or k < j) and (sem == -1 or k < sem or sem > unit.find('*/', k)):
        e = unit.index('*/', k) + 2
        c = e
    head_end = c if c else (j if j != -1 and (sem == -1 or j < sem) else sem)
    head = unit[i:head_end]
    rest = unit[head_end:].lstrip()
    if not rest.startswith('{'):
        return head, None
    depth = 0
    for p, ch in enumerate(rest):
        depth += ch == '{'
        depth -= ch == '}'
        if depth == 0:
            return head, rest[:p + 1]
    raise ValueError('unbalanced braces in ' + name)


def callees(body, macros):
    code = strip_comments(body)
    return sorted({m.group(1) for m in re.finditer(r'\b([A-Za-z_]\w*)\s*\(', code)} - KEYWORDS - macros)


def check_closure(unit_raw, header_text, kernel):
    """Every function called (transitively through functions that have a body in the unit) by `kernel` is either a function with a body
    in the unit (its obligations are in VC_Correct: proved) or an intrinsic whose prototype and contract are in the library header text,
    and the unit starts with that header verbatim.  Returns {callee: provenance}."""
    assert unit_raw.startswith(header_text), 'unit does not start with the verbatim library header'
    macros = set(re.findall(r'(?m)^\s*#\s*define\s+([A-Za-z_]\w*)\s*\(', unit_raw))
    head, body = find_function(unit_raw, kernel)
    assert body is not None, 'kernel has no body in the unit'
    out, todo, seen = {}, [kernel], {kernel}
    if re.search(r'(?m)^\s*#\s*define\s+assert\s*\(\s*c\s*\)\s*qcp_assert\s*\(\s*c\s*\)', unit_raw):
        out['assert'] = LOCAL_BUILTIN['qcp_assert']
    local_bodies = {}
    while todo:
        f = todo.pop()
        _, b = find_function(unit_raw, f)
        for c in callees(b, macros):
            if c in seen:
                continue
            seen.add(c)
            if c in LOCAL_BUILTIN:
                out[c] = LOCAL_BUILTIN[c]
                continue
            _, cb = find_function(unit_raw[len(header_text):], c)
            if cb is not None:
                out[c] = 'function body in the unit, obligations proved'
                local_bodies[c] = True
                todo.append(c)
                continue
            m = re.search(r'\b%s\s*\([^;{}]*?\)\s*/\*@' % re.escape(c), header_text)
            assert m, 'callee %s has no contract in the reviewed intrinsic library header' % c
            assert re.search(r'\b%s\s*\([^;{}]*?\)\s*/\*@.*?\*/\s*;' % re.escape(c), header_text, re.S), 'callee %s: not a bodiless contract' % c
            out[c] = 'intrinsic (library header)'
    return out


def check_kernel_contract_equal(proof_unit, spec_unit, name):
    """The contract the spec unit uses for kernel `name` equals, whitespace-normalised, the contract under which the kernel body was
    proved (same function name and signature)."""
    a, body = find_function(proof_unit, name)
    b, nobody = find_function(spec_unit, name)
    assert body is not None and nobody is None, 'kernel %s: proof unit needs a body and the spec unit must not have one' % name
    na, nb = norm(a), norm(b).rstrip(';').strip()
    assert na == nb, 'contract of %s differs between the proof unit and the spec unit' % name
    return len(na)
