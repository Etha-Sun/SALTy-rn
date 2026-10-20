"""Run a bounded qs8 diagnostic only after its same-context controls pass."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
case = root / 'qs8-f32-vcvt-v1'
runner = root / 'run_qs8.py'
subprocess.run([sys.executable, str(runner), 'controls', 'controls02'], check=True)
directory = case / 'logs/controls02'
status = json.loads((directory / 'result.json').read_text())
rows = json.loads((directory / 'raw.json').read_text()) if (directory / 'raw.json').exists() else []
passed = {row['property']: row['passed'] for row in rows}
positive = ['correct_mod_ensures_exact_small_mod', 'correct_nan_ensures', 'shim_control_true_ensures']
negative = ['wrong_false_ensures', 'wrong_nan_ensures']
accepted = (status['exit'] == 0 and status['inputs_unchanged'] and
            all(passed.get(name) is True for name in positive) and
            all(passed.get(name) is False for name in negative))
(directory / 'gate.json').write_text(json.dumps({
    'accepted': accepted,
    'scope': 'Same-context rejection regression only, not a consistency theorem.'
}, indent=2) + '\n')
if not accepted:
    raise SystemExit('qs8 controls did not pass; selected check not launched')
subprocess.run([sys.executable, str(runner), 'selected', 'selected01'], check=True)
