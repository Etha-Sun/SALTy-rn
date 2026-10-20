#!/usr/bin/env python3
"""Pinned, independent native32-direct diagnostic frontend."""
from pathlib import Path
import hashlib
import json
import os
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
lock_path = HERE / 'float_model_lock.json'
if not lock_path.is_file():
    raise SystemExit('Independent model must be pinned before use')
for name, digest in json.loads(lock_path.read_text())['files'].items():
    path = Path(name) if Path(name).is_absolute() else ROOT / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit('Independent model input changed: ' + name)
args = sys.argv[1:]
if args.count('-wp-model') > 1:
    raise SystemExit('Select exactly one memory model')
if '-wp-model' in args:
    if args[args.index('-wp-model') + 1] != 'Bytes':
        raise SystemExit('This independent model supports Bytes only')
else:
    args += ['-wp-model', 'Bytes']
if '-wp-share' in args:
    if Path(args[args.index('-wp-share') + 1]).resolve() != HERE / 'wp-share':
        raise SystemExit('Wrong independent share')
else:
    args += ['-wp-share', str(HERE / 'wp-share')]
if '-wp-why3-config' not in args:
    args = ['-wp-why3-config', str(HERE / 'why3.conf'), '-wp-no-why3-detect'] + args
args += ['-wp-driver', str(HERE / 'acsl-bits.driver')]
install = HERE / '.build/install'
libc = ROOT.parent / 'shim-c/experiments/shim-c-v2/model-plus/libc'
command = [str(install / 'bin/frama-c'), *args, '-cpp-command',
           'gcc -E -C -I' + str(libc) + ' -I.', '-cpp-frama-c-compliant']
env = dict(os.environ, OCAMLPATH=str(install / 'lib'))
print('# Independent native32-direct invocation: ' + json.dumps(command), flush=True)
os.execve(command[0], command, env)
