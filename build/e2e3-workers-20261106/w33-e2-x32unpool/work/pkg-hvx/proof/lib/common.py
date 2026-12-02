"""Shared helpers of proof/check.py (x32-unpool, SSE2 vs RVV m8)."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

PROOF = Path(__file__).resolve().parent.parent
PKG = PROOF.parent


class GateError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise GateError(message)


def sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def norm(text):
    """whitespace-normalised text (the only normalisation allowed when comparing contracts)."""
    return re.sub(r'\s+', ' ', text).strip()


def run(cmd, cwd=None, env=None, log=None, check=True, timeout=None, record=None):
    """Run a command, return (rc, output); the full command line is appended to `record` (a list) if given."""
    cmd = [str(c) for c in cmd]
    if record is not None:
        record.append({'cmd': cmd, 'cwd': str(cwd) if cwd else None})
    t0 = time.time()
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    out = p.stdout.decode(errors='replace')
    if log is not None:
        Path(log).parent.mkdir(parents=True, exist_ok=True)
        Path(log).write_text(out)
    if check and p.returncode != 0:
        raise GateError('command failed (rc=%d, %.0fs): %s\n%s' % (p.returncode, time.time() - t0, ' '.join(cmd), out[-3000:]))
    return p.returncode, out


def repo_root():
    """Nearest parent containing .local/qcp/env-exec.sh and benchmark/XNNPACK."""
    for parent in [PKG] + list(PKG.parents):
        if (parent / '.local/qcp/env-exec.sh').is_file() and (parent / 'benchmark/XNNPACK').is_dir():
            return parent
    raise GateError('repository root (.local/qcp, benchmark/XNNPACK) not found above ' + str(PKG))


LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*'
                   r'|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)


def tokens(text):
    """C tokens without comments (annotations are comments `/*@ ... */`)."""
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


def function_defs(text):
    """{name: (header text, body text)} of every function defined (with a body); a contract comment between header and body
    belongs to the header."""
    result = {}
    for m in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', text, re.S):
        name = m.group(1)
        pos = m.end()
        depth = 1
        while depth:
            depth += (text[pos] == '{') - (text[pos] == '}')
            pos += 1
        result[name] = (text[m.start():m.end() - 1], text[m.end():pos - 1])
    return result


def function_decls(text):
    """{name: (signature text, contract)} of every function declared with a contract and no body."""
    out = {}
    for m in re.finditer(r'(?ms)^([A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\([^;{}]*?\))\s*(/\*@(?:(?!\*/).)*\*/)\s*;', text):
        out[m.group(2)] = (norm(m.group(1)), norm(m.group(3)))
    return out


KEYWORDS = {'if', 'while', 'for', 'return', 'sizeof', 'switch', 'do', 'else'}


def callees_of(body):
    code = re.sub(r'/\*.*?\*/', '', body, flags=re.S)
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', code) if n not in KEYWORDS}


def strip_coq_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth += 1
            i += 2
        elif text.startswith('*)', i) and depth:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return ''.join(out)
