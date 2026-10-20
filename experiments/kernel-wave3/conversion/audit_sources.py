"""Strict patch, unchanged-source, LLVM and direct-call-closure audit (not WP)."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from shim_c_campaign_closure import guard
import shim_c_call_closure as closure


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(case):
    case = case.resolve()
    output = case / 'source-audit'
    output.mkdir(exist_ok=False)
    report = {'case': str(case), 'scope': 'Source/compiler/call-graph audit only; not WP closure',
              'proof_sha256': sha(case / 'proof.patch'),
              'audit_script_sha256': sha(Path(__file__))}
    with tempfile.TemporaryDirectory(prefix='conversion-strict-replay-') as folder:
        replay = Path(folder) / 'replay'
        shutil.copytree(case / 'plain', replay)
        command = ['patch', '--batch', '--fuzz=0', '-p1', '-i', str(case / 'proof.patch')]
        run = subprocess.run(command, cwd=replay, capture_output=True, text=True, timeout=30)
        (output / 'patch.log').write_text(run.stdout + run.stderr)
        report['strict_patch'] = {'command': command, 'exit': run.returncode}
        assert run.returncode == 0
        identity = {p.name: p.read_bytes() == (replay / p.name).read_bytes()
                    for p in (case / 'annotated').iterdir()
                    if p.is_file() and (case / 'plain' / p.name).exists()}
        report['strict_patch']['patched_file_identity'] = identity
        assert all(identity.values())
    files = []
    for plain in sorted((case / 'plain').iterdir()):
        if plain.suffix not in {'.c', '.h'}:
            continue
        annotated = case / 'annotated' / plain.name
        assert guard.raw_c_tokens(plain.read_text()) == guard.raw_c_tokens(annotated.read_text())
        files.append({'name': plain.name, 'ordinary_tokens_equal': True,
                      'plain_sha256': sha(plain), 'annotated_sha256': sha(annotated)})
    before, _ = guard.clang_tokens(case / 'plain', 'clang-14')
    after, _ = guard.clang_tokens(case / 'annotated', 'clang-14')
    assert before == after
    assert (case / 'plain/spec.h').read_bytes() == (case / 'annotated/spec.h').read_bytes()
    report['sourceguard'] = {'files': files, 'preprocessed_tokens_equal': True,
                            'token_count': len(before), 'spec_bytes_equal': True,
                            'token_sha256': hashlib.sha256('\n'.join(before).encode()).hexdigest()}
    commands = []
    for mode in ('plain', 'annotated'):
        command = ['clang-14', '-std=c11', '-S', '-emit-llvm', '-O0', '-g0',
                   '-fno-ident', '-o', str(output / (mode + '.ll')), 'unit.c']
        run = subprocess.run(command, cwd=case / mode, capture_output=True, text=True, timeout=60)
        assert run.returncode == 0, run.stderr
        commands.append({'command': command, 'cwd': str(case / mode), 'exit': run.returncode,
                         'stderr': run.stderr, 'llvm_sha256': sha(output / (mode + '.ll'))})
    report['llvm'] = {'commands': commands,
                      'byte_identical': (output / 'plain.ll').read_bytes() == (output / 'annotated.ll').read_bytes()}
    definition = r'^\s*(?:(?:static|inline)\s+)*(?!(?:if|else|for|while|switch|return)\b)(?:\w+)(?:\s*\*)?\s+(\w+)\s*\([^;{}]*\)\s*\{'
    ghosts = set()
    for source in (case / 'annotated').iterdir():
        if source.suffix not in {'.c', '.h'}:
            continue
        for match in guard.LEX.finditer(source.read_text()):
            if re.match(r'/\*@\s*ghost\b', match.group()):
                ghosts.update(re.findall(definition, match.group(), re.M))
    graph = closure.closure(case / 'annotated/unit.c', ghosts)
    (output / 'call-closure.json').write_text(json.dumps(graph, indent=2) + '\n')
    report['call_closure'] = {'functions': len(graph['functions']),
                              'external_models': graph['external_models'],
                              'unreachable_definitions': graph['unreachable_definitions'],
                              'report_sha256': sha(output / 'call-closure.json')}
    (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    return {'case': case.name, 'strict_patch': True, 'tokens': len(before),
            'llvm_equal': report['llvm']['byte_identical'], 'functions': len(graph['functions'])}


if __name__ == '__main__':
    for name in sys.argv[1:]:
        print(json.dumps(audit(Path(name))))
