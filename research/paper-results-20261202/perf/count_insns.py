#!/usr/bin/env python3
"""Parse a QEMU log (-one-insn-per-tb -d in_asm,exec,nochain); count executed
instructions whose PC lies in [lo,hi) (the kernel function). Usage: count_insns.py log lo hi"""
import re,sys,collections
log,lo,hi=sys.argv[1],int(sys.argv[2],0),int(sys.argv[3],0)
asm={}; cnt=collections.Counter(); cur=None
rin=re.compile(r'^0x([0-9a-f]+):\s+[0-9a-f]+\s+(\S+)')
rtr=re.compile(r'^Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/')
for l in open(log):
    m=rin.match(l)
    if m: asm.setdefault(int(m.group(1),16),m.group(2)); continue
    m=rtr.match(l)
    if m:
        pc=int(m.group(1),16)
        if lo<=pc<hi: cnt[asm.get(pc,'?')]+=1
tot=sum(cnt.values()); vec=sum(v for k,v in cnt.items() if k.startswith('v') and not k.startswith('vset'))
vset=sum(v for k,v in cnt.items() if k.startswith('vset'))
print(tot,vec,vset,';'.join(f'{k}={v}' for k,v in sorted(cnt.items())))
