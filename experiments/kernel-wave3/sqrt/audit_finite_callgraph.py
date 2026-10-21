"""Audit private finite-prototype call reachability, without proving anything."""
from pathlib import Path
import argparse
import collections
import hashlib
import json
import re
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--candidate', required=True)
p.add_argument('--entry', required=True)
p.add_argument('--run', required=True)
p.add_argument('--name', required=True)
p.add_argument('--unproved-preview', action='store_true',
               help='No WP raw exists: mark every reachable body as unverified.')
a = p.parse_args()
if not all(re.fullmatch(r'[A-Za-z0-9_-]+', x)
           for x in vars(a).values() if isinstance(x, str)):
    raise ValueError('Unsafe audit argument')
here = Path(__file__).resolve().parent
v = here / a.candidate
lock = json.loads((v / 'input-lock.json').read_text())
sha = lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
assert sha(v / 'prototype.c') == lock['prototype_sha256']
assert {f.name: sha(f) for f in (v/'source').iterdir() if f.is_file()} == lock['source_sha256']
out = v / 'diagnostics' / a.name
out.mkdir(exist_ok=False)
target = out / 'c-with-ghost'
target.mkdir()
shutil.copytree(v/'source', target/'source')
shutil.copyfile(v/'prototype.c', target/'prototype.c')
for f in target.rglob('*'):
    if f.suffix not in {'.c', '.h'}:
        continue
    s = f.read_text()
    s = re.sub(r'/\*@\s*ghost\b(.*?)\*/', lambda m: re.sub(r'/@.*?@/', ' ', m[1], flags=re.S), s, flags=re.S)
    s = re.sub(r'/\*@.*?\*/', ' ', s, flags=re.S)
    s = re.sub(r'//@\s*ghost\s*', '', s)
    s = re.sub(r'//@[^\n]*', '', s)
    f.write_text(s)
command = ['clang-14', '-std=c11', '-Xclang', '-ast-dump=json', '-fsyntax-only', 'prototype.c']
r = subprocess.run(command, cwd=target, text=True, capture_output=True, timeout=60)
(out/'clang.stderr').write_text(r.stderr)
if r.returncode:
    raise RuntimeError(r.stderr[-4000:])
def nodes(n):
    yield n
    for x in n.get('inner', []):
        yield from nodes(x)
graph = {}
unresolved = []
for n in nodes(json.loads(r.stdout)):
    if n.get('kind') != 'FunctionDecl':
        continue
    body = next((x for x in n.get('inner', []) if x.get('kind') == 'CompoundStmt'), None)
    if body is None:
        continue
    calls = collections.Counter()
    for x in nodes(body):
        if x.get('kind') != 'CallExpr':
            continue
        callee = next((y.get('referencedDecl', {}) for y in nodes(x.get('inner', [{}])[0]) if y.get('kind') == 'DeclRefExpr'), {})
        if callee.get('kind') == 'FunctionDecl':
            calls[callee['name']] += 1
        else:
            unresolved.append({'function': n['name'], 'location': x.get('range', {})})
    graph[n['name']] = dict(calls)
reachable = set()
stack = [a.entry]
while stack:
    n = stack.pop()
    if n in reachable:
        continue
    reachable.add(n)
    stack += list(graph.get(n, {}))
rows = [] if a.unproved_preview else json.loads((v/'diagnostics'/a.run/'raw.json').read_text())
selected = {row['function'] for row in rows}
def step_count(n, active=frozenset()):
    if n == 'dag_step_native':
        return 1
    if n in active:
        raise RuntimeError('Recursive call graph: ' + n)
    return sum(mult * step_count(child, active | {n}) for child, mult in graph.get(n, {}).items())
report = {'entry': a.entry, 'prototype_sha256': lock['prototype_sha256'],
          'unproved_preview': a.unproved_preview,
          'audit_script_sha256': sha(Path(__file__).resolve()),
          'method': 'Clang AST on diagnostic ghost-materialized copy, not proof evidence.',
          'command': command, 'callgraph_with_static_call_multiplicity': graph,
          'reachable_defined_functions': sorted(reachable & set(graph)),
          'external_calls': sorted(reachable - set(graph)),
          'selected_raw_functions': sorted(selected),
          'missing_reachable_bodies': sorted((reachable & set(graph)) - selected),
          'unresolved_or_indirect_calls': unresolved,
          'syntactic_step_call_count': step_count(a.entry),
          'step_count_boundary': 'Static composition count for straight-line wrappers; counts guarded step calls, not active floating comparisons or arbitrary loop iterations.',
          'source_unchanged': sha(v/'prototype.c') == lock['prototype_sha256'] and {f.name: sha(f) for f in (v/'source').iterdir() if f.is_file()} == lock['source_sha256']}
(out/'review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: x for k, x in report.items() if k not in {'callgraph_with_static_call_multiplicity', 'selected_raw_functions'}}, indent=2))
