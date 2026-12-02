#!/usr/bin/env python3
"""Print sha256 of the bytes of function test_rvv in a RISC-V ELF (via readelf output given as args: elf)."""
import subprocess,sys,hashlib
e=sys.argv[1]
sec=subprocess.check_output(['readelf','-SW',e],text=True)
sym=subprocess.check_output(['readelf','-sW',e],text=True)
for l in sym.splitlines():
    p=l.split()
    if len(p)>=8 and p[7]=='test_rvv': a=int(p[1],16); n=int(p[2])
for l in sec.splitlines():
    if '.text' in l:
        p=l.replace('[',' ').replace(']',' ').split(); i=p.index('.text'); va=int(p[i+2],16); off=int(p[i+3],16); break
b=open(e,'rb').read()[off+a-va:off+a-va+n]
print(hashlib.sha256(b).hexdigest()[:16],n)
