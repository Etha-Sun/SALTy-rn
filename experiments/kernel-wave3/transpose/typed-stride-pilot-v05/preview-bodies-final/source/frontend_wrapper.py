#!/usr/bin/env python3
"""Existing original Typed frontend, config ordering and WP64 only."""
import os,sys
args=list(sys.argv[1:])
if '-wp-why3-config' in args:
    i=args.index('-wp-why3-config'); value=args[i+1]; del args[i:i+2]; args[0:0]=['-wp-why3-config',value]
if '-wp' in args and '-wp-auto-depth' not in args: args += ['-wp-auto-depth','32']
if '-wp-par' in args: args[args.index('-wp-par')+1]='64'
os.execv(sys.executable,[sys.executable,'/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/handoff-model-front/frama-c.py',*args])
