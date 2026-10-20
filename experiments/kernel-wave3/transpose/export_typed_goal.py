"""Read actual Qed function identities from one generated goal, without proving it."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--command', type=Path, required=True)
p.add_argument('--goal', required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--budget', type=int, default=180)
p.add_argument('--model-lock',type=Path)
p.add_argument('--functions', help='Optional diagnostic function selection')
p.add_argument('--properties', help='Optional diagnostic property selection, e.g. @requires')
p.add_argument('--only-target', action='store_true', help='Print only the exact goal through the diagnostic hook')
a = p.parse_args()
here = Path(__file__).resolve().parents[1]
root = here.parents[1]
model = root.parent/'shim-c/experiments/shim-c-v2/handoff-model-front'
install = model.parent/'environment-recovery-local/.build/install'
opam = root.parent/'shim-c/experiments/shim-c-v2/environment-recovery-local/.build/opam/shim-local'
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
shutil.copyfile(Path(__file__), out/'runner.py')
shutil.copyfile(Path(__file__).with_name('typed-goal-symbols.ml'), out/'symbol_view.ml')
build = out/'.build'
build.mkdir()
source = build/'symbol_view.ml'
shutil.copyfile(Path(__file__).with_name('typed-goal-symbols.ml'), source)
sha = lambda x: hashlib.sha256(Path(x).read_bytes()).hexdigest()
env = dict(os.environ, PATH=str(opam/'bin')+':'+os.environ['PATH'],
           OCAMLPATH=str(install/'lib')+':'+str(opam/'lib'))
compile_command = [str(opam/'bin/ocamlfind'), 'ocamlopt', '-thread', '-shared',
                   '-package', 'frama-c-wp.core', '-open', 'Frama_c_kernel',
                   '-o', str(build/'symbol_view.cmxs'), str(source)]
c = subprocess.run(compile_command, env=env, capture_output=True, text=True, timeout=60)
(out/'compile.json').write_text(json.dumps({'command':compile_command, 'exit':c.returncode,
    'stdout':c.stdout, 'stderr':c.stderr}, indent=2)+'\n')
if c.returncode:
    raise SystemExit('Diagnostic plugin compilation failed; see compile.json')
command = json.loads(a.command.read_text())
if isinstance(command,dict): command=command['command']
if command[0] == 'bwrap':
    command = command[command.index('python3'):]
if command[0]=='python3':
    assert command[1]==str(model/'frama-c.py')
else:
    assert Path(command[0]).name=='frama_c.py'
    command[:1]=['python3',str(model/'frama-c.py')]
unit=Path(command[-1]).resolve()
assert unit.is_file()

def replace(flag, value):
    if flag in command:
        command[command.index(flag)+1] = str(value)
    else:
        command[-1:-1] = [flag,str(value)]
replace('-wp-prover','none')
replace('-wp-report-json',out/'raw.json')
replace('-wp-out',build/'wp')
replace('-wp-session',build/'session')
if a.functions:
    replace('-wp-fct',a.functions)
if a.properties:
    replace('-wp-prop',a.properties)
if a.only_target:
    command = [x for x in command if x != '-wp-print']
elif '-wp-print' in command:
    command.remove('-wp-print')
command[2:2] = ['-load-module',str(build/'symbol_view.cmxs')]
env.update(WP_SYMBOL_GOAL=a.goal, WP_SYMBOL_OUT=str(out/'symbols.jsonl'))
pin_paths = [Path(__file__).with_name('typed-goal-symbols.ml'), out/'symbol_view.ml', out/'runner.py', source,
             build/'symbol_view.cmxs', Path(__file__), a.command, model/'float_model_lock.json']
pin_paths += list(unit.parent.glob('*'))
pins = {str(x.resolve()):sha(x) for x in pin_paths if x.is_file()}
lock_path=a.model_lock.resolve() if a.model_lock else model/'float_model_lock.json'
pins[str(lock_path)]=sha(lock_path)
model_pins={str(Path(x) if Path(x).is_absolute() else model.parents[2]/x):h for x,h in json.loads(lock_path.read_text())['files'].items()}
assert all(sha(x)==h for x,h in model_pins.items())
(out/'command.json').write_text(json.dumps({'command':command, 'cwd':str(unit.parent),
    'environment':{x:env[x] for x in ['WP_SYMBOL_GOAL','WP_SYMBOL_OUT','OCAMLPATH']},
    'inputs':pins, 'scope':'Read-only diagnostic hook, no proof verdict inferred.'},indent=2)+'\n')
start = time.monotonic()
with (out/'stdout.log').open('w') as log:
    process = subprocess.Popen(command, env=env, cwd=unit.parent, stdout=log,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=a.budget)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGTERM)
        code = process.wait()
text = (out/'symbols.jsonl').read_text() if (out/'symbols.jsonl').exists() else ''
records = [json.loads(line) for line in text.splitlines()]
symbols = {}
for record in records:
    if record['record'] == 'symbol':
        key = json.dumps(record,sort_keys=True)
        if key not in symbols:
            symbols[key] = dict(record,term_occurrences=0)
        symbols[key]['term_occurrences'] += 1
(out/'symbols.json').write_text(json.dumps(list(symbols.values()),indent=2)+'\n')
dependencies = [x for x in records if x['record']=='dependency']
(out/'dependencies-actual.json').write_text(json.dumps({
    'records':dependencies,
    'scope':'Direct WP dependency metadata only; generated_goal_ids may be empty when the corresponding body/property was not selected. Empty does not mean proved; this is not a complete transitive call closure or trust-boundary audit.'},indent=2)+'\n')
status = {'exit':code, 'seconds':round(time.monotonic()-start,3),
          'goal':a.goal, 'goal_found':sum(x['record']=='goal' for x in records)==1 and
              sum(x['record']=='end' for x in records)==1 and all(x['goal']==a.goal for x in records),
          'symbol_records':sum(x['record']=='symbol' for x in records),
          'unique_symbol_signatures':len(symbols),
          'dependency_records':len(dependencies),
          'inputs_unchanged':all(sha(x)==h for x,h in pins.items()),
          'model_files_checked':len(model_pins),
          'model_unchanged':all(sha(x)==h for x,h in model_pins.items()),
          'admitted':False, 'scope':'Generated goal term identities only; no axioms/definitions/tactics added.'}
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps(status))
