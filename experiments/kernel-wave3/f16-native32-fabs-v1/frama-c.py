#!/usr/bin/env python3
"""Isolated native32 Bytes codec + explicit external IEC fabs contract profile."""
from pathlib import Path
import hashlib
import json
import os
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / 'sqrt/model-native32-direct'
lock = json.loads((HERE / 'model-lock.json').read_text())
for name, digest in lock['files'].items():
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit('Pinned model input changed: ' + name)
args = sys.argv[1:]
if args.count('-wp-model') != 1 or args[args.index('-wp-model') + 1] != 'Bytes':
    raise SystemExit('This new qualification profile supports Bytes only')
for option, expected in [('-wp-share', HERE / 'wp-share'), ('-wp-why3-config', HERE / 'why3.conf')]:
    if option in args:
        index = args.index(option)
        if Path(args[index + 1]).resolve() != expected:
            raise SystemExit('Unexpected model selection: ' + option)
        del args[index:index + 2]
args = ['-wp-why3-config', str(HERE / 'why3.conf'), '-wp-no-why3-detect', *args,
        '-wp-share', str(HERE / 'wp-share'), '-wp-driver', str(PARENT / 'acsl-bits.driver'),
        '-wp-driver', str(HERE / 'fabs.driver')]
install = PARENT / '.build/install'
command = [str(install / 'bin/frama-c'), *args, '-cpp-command',
           'gcc -E -C -I' + str(HERE / 'libc') + ' -I.', '-cpp-frama-c-compliant']
print('# New native32/fabs model: ' + json.dumps(command), flush=True)
os.execve(command[0], command, dict(os.environ, OCAMLPATH=str(install / 'lib')))
