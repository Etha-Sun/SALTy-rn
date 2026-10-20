#!/usr/bin/env python3
"""Reorder existing Why3 flags before prover detection; change only WP parallelism."""
from pathlib import Path
import os,sys
root=Path(__file__).resolve().parents[4]
base=root/'experiments/kernel-wave3/conversion/model-typed-plus-v2/frama-c.py'
args=list(sys.argv[1:])
for flag in ['-wp-why3-config']:
    if flag in args:
        i=args.index(flag);value=args[i+1];del args[i:i+2];args[0:0]=[flag,value]
if '-wp-par' in args:args[args.index('-wp-par')+1]='32'
args+=['-wp-msg-key','shell']
os.execv(sys.executable,[sys.executable,str(base),*args])
