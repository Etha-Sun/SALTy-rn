"""Audit the original checker's canonical assertion location restoration."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from shim_c_campaign_closure import core, guard


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for argument in sys.argv[1:]:
    case = Path(argument).resolve()
    audit = case / 'source-audit'
    canonical = audit / 'canonical-restored'
    shutil.copytree(case / 'annotated', canonical)
    files = []
    for plain in sorted((case / 'plain').iterdir()):
        if plain.suffix not in {'.c', '.h'}:
            continue
        path = canonical / plain.name
        text = core.restore_assert_locations(plain.read_text(), path.read_text(), './' + plain.name)
        path.write_text(text)
        assert guard.raw_c_tokens(plain.read_text()) == guard.raw_c_tokens(text)
        files.append({'name': plain.name, 'ordinary_tokens_unchanged': True,
                      'live_sha256': sha(case / 'annotated' / plain.name),
                      'canonical_sha256': sha(path),
                      'bytes_equal_to_live': path.read_bytes() == (case / 'annotated' / plain.name).read_bytes()})
    before, _ = guard.clang_tokens(case / 'plain', 'clang-14')
    after, _ = guard.clang_tokens(canonical, 'clang-14')
    assert before == after
    assert (case / 'plain/spec.h').read_bytes() == (canonical / 'spec.h').read_bytes()
    command = ['clang-14', '-std=c11', '-S', '-emit-llvm', '-O0', '-g0', '-fno-ident',
               '-o', str(audit / 'canonical.ll'), 'unit.c']
    run = subprocess.run(command, cwd=canonical, capture_output=True, text=True, timeout=60)
    assert run.returncode == 0, run.stderr
    assert (audit / 'canonical.ll').read_bytes() == (audit / 'plain.ll').read_bytes()
    report = {'scope': 'Original checker restore_assert_locations; source/LLVM audit only',
              'audit_script_sha256': sha(Path(__file__)), 'checker_sha256': sha(ROOT / 'tools/shim_c_check.py'),
              'proof_sha256': sha(case / 'proof.patch'), 'files': files,
              'preprocessed_tokens_unchanged': True, 'tokens': len(before), 'spec_bytes_equal': True,
              'llvm_command': command, 'llvm_exit': run.returncode,
              'llvm_sha256': sha(audit / 'canonical.ll'), 'llvm_equal_to_plain': True,
              'notice': 'Canonical restoration adds another #line before each runtime assert in NEON/RVV. Those two files differ in bytes from the diagnostic runner inputs; this audit does not claim byte identity.'}
    (audit / 'canonical-report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'case': case.name, 'canonical_tokens': len(before), 'llvm_equal': True,
                      'byte_differences': [item['name'] for item in files if not item['bytes_equal_to_live']]}))
