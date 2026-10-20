"""Check every explicit lemma separately from selected-function diagnostics."""
from pathlib import Path
import json
import subprocess
import time

HERE = Path(__file__).resolve().parent
MODEL = HERE / 'model-native32-direct'
SOURCE = HERE / '.build/v06-points-annotated/unit.c'
OUT = HERE / 'diagnostics/global-v06-points'
OUT.mkdir(parents=True, exist_ok=False)
command = ['python3', str(MODEL / 'frama-c.py'), '-wp-why3-config', str(MODEL / 'why3.conf'),
           '-wp-no-why3-detect', '-wp', '-wp-rte', '-warn-special-float', 'none',
           '-wp-model', 'Bytes', '-wp-driver', str(SOURCE.parent / 'extensions.driver'),
           '-wp-prop', '@lemma', '-wp-prover', 'tip,z3,cvc5', '-wp-timeout', '30',
           '-wp-msg-key', 'shell', '-wp-memlimit', '1024', '-wp-par', '8',
           '-wp-auto-depth', '12', '-wp-report-json', str(OUT / 'raw.json'),
           '-wp-out', str(HERE / '.build/global-v06-points'), '-wp-cache', 'none', str(SOURCE)]
(OUT / 'command.json').write_text(json.dumps(command, indent=2) + '\n')
start = time.monotonic()
with (OUT / 'stdout.log').open('w') as log:
    result = subprocess.run(command, cwd=SOURCE.parent, stdout=log, stderr=subprocess.STDOUT, timeout=180)
rows = json.loads((OUT / 'raw.json').read_text()) if (OUT / 'raw.json').exists() else []
status = {'exit': result.returncode, 'elapsed_seconds': round(time.monotonic() - start, 3),
          'total': len(rows), 'passed': sum(bool(r['passed']) for r in rows),
          'scope': 'Explicit global lemmas only; no kernel acceptance.'}
(OUT / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
print(json.dumps(status, indent=2))
