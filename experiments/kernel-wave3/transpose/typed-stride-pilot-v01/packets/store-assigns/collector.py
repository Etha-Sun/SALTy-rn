"""Collect immutable WP evidence for one exact goal; interpretation stays separate."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--report', type=Path, required=True)
parser.add_argument('--log', type=Path, required=True)
parser.add_argument('--goal', required=True)
parser.add_argument('--sources', type=Path, required=True)
parser.add_argument('--model-lock', type=Path, required=True)
parser.add_argument('--model-file', type=Path, action='append', default=[])
parser.add_argument('--symbol', action='append', default=[])
parser.add_argument('--dependencies', type=Path)
parser.add_argument('--command', type=Path)
parser.add_argument('--status', type=Path)
parser.add_argument('--smt-file', type=Path, action='append', default=[])
parser.add_argument('--symbol-view', type=Path,
                    help='Directory produced by run_symbol_view.py for this exact goal/source/model')
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def save(name, data):
    (args.out / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


rows = json.loads(args.report.read_text())
selected = [r for r in rows if r['goal'] == args.goal]
if len(selected) != 1:
    raise SystemExit('Goal must occur exactly once in the raw report.')
goal = selected[0]
text = args.log.read_text()
blocks = re.findall(r'^Goal .*?(?=\n-{12,}|\Z)', text, re.M | re.S)
file = Path(goal['file']).name
line = goal['line']
matches = [b for b in blocks if file in b.splitlines()[0] and
           re.search(r'\bline\s+' + str(line) + r'\b', b.splitlines()[0])]
filters = []
property_name = goal['property']
for suffix, phrase in [('_established', 'Establishment'), ('_preserved', 'Preservation')]:
    if goal['goal'].endswith(suffix):
        matches = [b for b in matches if phrase in b.splitlines()[0]]
        filters.append(phrase)
for marker in ['_requires_', '_assert_']:
    if marker in property_name:
        label = property_name.split(marker, 1)[1]
        named = [b for b in matches if "'" + label + "'" in b.splitlines()[0]]
        if named:
            matches = named
            filters.append('named property ' + label)
# Multiple assertions/invariants can share a logical source line. Preserve every
# candidate and explicitly avoid pretending a location is an exact goal ID.
args.out.mkdir(parents=True, exist_ok=False)
(args.out / 'collector.py').write_bytes(Path(__file__).read_bytes())
save('invocation.json', sys.argv)
(args.out / 'sequent.txt').write_text('\n\n'.join(matches) + '\n')
windows = []
directive = re.compile(r'^\s*#\s*(?:line\s+)?(\d+)(?:\s+"([^"]+)")?')
for path in sorted(args.sources.iterdir()):
    if not path.is_file() or path.suffix not in {'.c', '.h'}:
        continue
    lines = path.read_text().splitlines()
    logical_file, logical_line = path.name, 1
    for index, contents in enumerate(lines):
        mark = directive.match(contents)
        if mark:
            logical_line = int(mark[1])
            if mark[2]:
                logical_file = Path(mark[2]).name
            continue
        if logical_file == file and logical_line == line:
            start, end = max(0, index - 12), min(len(lines), index + 13)
            windows.append({'file': str(path.resolve()), 'sha256': sha(path),
                            'physical_line': index + 1, 'logical_file': logical_file,
                            'logical_line': logical_line, 'start_physical_line': start + 1,
                            'text': '\n'.join(lines[start:end])})
        logical_line += 1
save('source.json', windows)
lock = json.loads(args.model_lock.read_text())
pins = lock['files']
snippets = []
for path in args.model_file:
    path = path.resolve()
    digest = sha(path)
    pin = pins.get(str(path))
    lines = path.read_text().splitlines()
    for index, contents in enumerate(lines):
        if any(symbol in contents for symbol in args.symbol):
            start, end = max(0, index - 4), min(len(lines), index + 7)
            snippets.append({'file': str(path), 'sha256': digest, 'runtime_pin': pin,
                             'runtime_pin_matches': digest == pin if pin else None,
                             'line': index + 1, 'start_line': start + 1,
                             'text': '\n'.join(lines[start:end])})
save('model-snippets.json', snippets)
smt_tasks = []
if args.smt_file:
    (args.out/'smt').mkdir()
    for path in args.smt_file:
        target = args.out/'smt'/path.name
        if target.exists():
            raise SystemExit('Duplicate SMT basename')
        shutil.copyfile(path,target)
        stem = path.stem.split('_Why3_',1)[0]
        smt_tasks.append({'source':str(path.resolve()), 'snapshot':'smt/'+path.name,
                          'sha256':sha(path),
                          'exported_name_is_raw_goal_suffix':goal['goal'].endswith(stem),
                          'note':'Filename correlation only; caller must verify actual export provenance.'})
evidence = {'goal': goal,
            'inputs': {str(p.resolve()): sha(p) for p in [Path(__file__), args.report, args.log, args.model_lock]},
            'sequent_match': {'method': 'exact raw goal ID, then printed logical file/line',
                              'additional_filters': filters,
                              'location_candidates': len(matches),
                              'unique_location': len(matches) == 1,
                              'manual_property_check_required': True},
            'source_windows': len(windows),
            'model_files': [str(p.resolve()) for p in args.model_file],
            'smt_tasks': smt_tasks,
            'scope': 'Evidence collection only. No proof result, model consistency, or C counterexample inferred.'}
if args.symbol_view:
    view = args.symbol_view
    status = json.loads((view/'status.json').read_text())
    command = json.loads((view/'command.json').read_text())
    symbols = json.loads((view/'symbols.json').read_text())
    if not (status['exit'] == 0 and status['goal_found'] and status['goal'] == args.goal
            and status['inputs_unchanged'] and status['model_unchanged']):
        raise SystemExit('Symbol view is incomplete or belongs to a different goal.')
    if command['inputs'].get(str(args.model_lock.resolve())) != sha(args.model_lock):
        raise SystemExit('Symbol view model lock does not match this packet.')
    for path in args.sources.iterdir():
        if path.is_file() and path.suffix in {'.c','.h','.driver'}:
            if command['inputs'].get(str(path.resolve())) != sha(path):
                raise SystemExit('Symbol view source does not match: '+str(path))
    if any(record['goal'] != args.goal for record in symbols):
        raise SystemExit('Symbol records belong to another goal.')
    save('symbols.json', symbols)
    if (view/'dependencies-actual.json').exists():
        save('dependencies-actual.json', json.loads((view/'dependencies-actual.json').read_text()))
    if (view/'sequent.txt').exists():
        exact = (view/'sequent.txt').read_text()
        if not exact.startswith('Exact generated goal: '+args.goal+'\n'):
            raise SystemExit('Exact sequent header does not match the raw goal.')
        (args.out/'exact-sequent.txt').write_text(exact)
        evidence['exact_sequent'] = {
            'source':str((view/'sequent.txt').resolve()),'sha256':sha(view/'sequent.txt'),
            'method':'Wpo.compute on the exact generated goal ID; no printed-location ambiguity.',
            'scope':'Reconstructed root VC with matching source/model; no independent semantic equality claim for a historical SMT export.'}
    evidence['symbol_view'] = {
        'directory':str(view.resolve()),
        'inputs':{str((view/name).resolve()):sha(view/name)
                  for name in ['status.json','command.json','symbols.json','symbols.jsonl']},
        'status':status,
        'scope':'Actual Term.Fun identities in generated goal hypotheses/conclusion; does not expand definitions or map every SMT symbol. External links are direct Qed values, not guessed from printed names.'}
diagnostic_lines = text.splitlines()
diagnostics = []
for index, contents in enumerate(diagnostic_lines):
    if re.search(r'out of memory|returns Failed|\[Failure\]|EPERM|Permission denied|Error:', contents, re.I):
        diagnostics.append({'log_line': index + 1,
                            'text': '\n'.join(diagnostic_lines[max(0, index-2):index+3])})
save('execution-diagnostics.json', {
    'scope': 'Whole-run diagnostics; a nearby failure is not automatically attributed to this goal.',
    'matches': diagnostics})
for label, path in [('command', args.command), ('status', args.status)]:
    if path:
        evidence[label] = {'path': str(path.resolve()), 'sha256': sha(path),
                           'contents': json.loads(path.read_text())}
if args.dependencies:
    evidence['dependencies'] = {'path': str(args.dependencies.resolve()),
                                'sha256': sha(args.dependencies),
                                'declared': json.loads(args.dependencies.read_text())}
save('evidence.json', evidence)
save('analysis.json', {'classification': None, 'hypothesis': None, 'supporting_evidence': [],
                       'next_falsifiable_check': None,
                       'allowed_classes': ['missing_loop_relation', 'unused_fact_or_instantiation',
                                           'model_expression_gap', 'program_or_contract_bug',
                                           'resource_or_tool_failure', 'undetermined'],
                       'note': 'Human/LLM interpretation; separate from immutable evidence.'})
print(json.dumps({'goal': args.goal, 'printed_candidates': len(matches),
                  'source_windows': len(windows), 'out': str(args.out)}))
