#!/usr/bin/env python3
"""Independent IEC fabsf external-contract repair; not a libc body proof."""
from pathlib import Path
import os,sys,json,hashlib
HERE=Path(__file__).resolve().parent
lock=HERE/'model-lock.json'
if not lock.is_file(): raise SystemExit('Independent model lock required')
for name,digest in json.loads(lock.read_text())['files'].items():
 p=Path(name)
 if hashlib.sha256(p.read_bytes()).hexdigest()!=digest: raise SystemExit('Model input changed: '+name)
args=sys.argv[1:]
if args.count('-wp-model')!=1 or args[args.index('-wp-model')+1]!='Typed+float':
 raise SystemExit('This profile qualifies Typed+float only; no Bytes/Real model')
config=['-wp-why3-config',str(HERE/'why3.conf'),'-wp-no-why3-detect']
if '-wp-why3-config' in args:
 i=args.index('-wp-why3-config')
 if Path(args[i+1]).resolve()!=HERE/'why3.conf': raise SystemExit('Wrong model config')
 del args[i:i+2]
if '-wp-share' in args:
 i=args.index('-wp-share')
 if Path(args[i+1]).resolve()!=HERE/'.build/wp-share': raise SystemExit('Wrong model share')
else: args+=['-wp-share',str(HERE/'.build/wp-share')]
install=Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/environment-recovery-local/.build/install')
fma=Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/model-fma/fma.driver')
drivers=[str(fma),str(HERE/'fabs.driver')]
kept=[];i=0
while i<len(args):
 if args[i]=='-wp-driver': drivers+=args[i+1].split(',');i+=2
 else:kept.append(args[i]);i+=1
command=[str(install/'bin/frama-c'),*config,*kept,'-cpp-command','gcc -E -C -I'+str(HERE/'libc')+' -I.','-cpp-frama-c-compliant','-wp-driver',','.join(drivers)]
env=dict(os.environ,OCAMLPATH=str(install/'lib'))
print('# Independent fabsf-contract-v2 invocation: '+json.dumps(command),flush=True)
os.execve(command[0],command,env)
