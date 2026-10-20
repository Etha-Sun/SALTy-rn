#!/usr/bin/env python3
"""Isolated WP frontend with pinned IEEE/FMA share and libc contracts."""
from pathlib import Path
import os,sys,json,hashlib
here=Path(__file__).resolve().parent
root=here.parents[2]
lockfile=here/'model-lock.json'
if lockfile.exists():
    for name,digest in json.loads(lockfile.read_text())['files'].items():
        path=Path(name) if Path(name).is_absolute() else root/name
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise SystemExit('Model input changed: '+name)
install=Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/environment-recovery-local/.build/install')
if '-wp-model' in sys.argv and sys.argv[sys.argv.index('-wp-model')+1].startswith('Bytes'):
    raise SystemExit('Byte-copy model is not qualified in this frontend release')
args,drivers=[],[str(Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/model-fma/fma.driver'))]
i=1
while i<len(sys.argv):
    if sys.argv[i]=='-wp-driver':drivers.extend(sys.argv[i+1].split(','));i+=2
    else:args.append(sys.argv[i]);i+=1
command=[str(install/'bin/frama-c'),*args,'-cpp-command',
         'gcc -E -C -I'+str(here/'libc')+' -I.',
         '-cpp-frama-c-compliant','-wp-driver',','.join(drivers)]
env=dict(os.environ);env['OCAMLPATH']=str(install/'lib')
print('# Patched WP underlying invocation: '+json.dumps(command),flush=True)
os.execve(command[0],command,env)
