#!/usr/bin/env python3
"""Original-kernel C/QEMU reproduction. No QCP, Coq, source rewriting or shim.
Usage: python3 difftest/run.py --jobs 32 --run-dir EMPTY [--record-expected]
The explicit recording switch is for phase 2a only. Default mode byte-compares
cex/expected.json; the phase 2b final gate must not use the recording switch.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, pathlib, struct, subprocess, sys, time

WORK=pathlib.Path(__file__).resolve().parents[1]
ENVIRONMENT=json.loads((WORK/"environment.json").read_text())
for _tool_name, _tool_path in ENVIRONMENT["native_tools"].items():
    globals()[_tool_name]=pathlib.Path(_tool_path)
SOURCE_SHA={
 'f32-gemm-minmax.A-neon.c':'b8f827cb5936e5333a0144d793e541730bf3e33ca538d46d42c92f86b9751c61',
 'f32-gemm-minmax.Bopt-rvv.c':'e1287e7debab605b7b07e1cafb79e5f7e07f31e808b216280c5c42b63ae2afa0',
 'f32-igemm-minmax.A-neon.c':'e7a1cb0fa88abfc4588d289781c03daf29832466fbdcc88861fc3f6cf2683b6a',
 'f32-igemm-minmax.Bopt-rvv.c':'f467a594734604e23e8d101c0c0bdb6b4a2a2cd3e6a592e19f011e4bbd13c84b'}
def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def dump(obj): return (json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
def fb(x): return struct.unpack('<I',struct.pack('<f',x))[0]
def case(name,kind='control',mr=1,n=1,k=1,e=1,off=0,nr=8,**kw):
    # Always create four GEMM rows or E IGEMM windows; selected below.
    a=[fb(((i*7+3)%11-5)/4) for i in range(max(4,e)*(k+off))]
    bias=[fb((j%5-2)/8) for j in range(n)]
    weights=[fb(((p*13+j*3)%17-8)/8) for p in range(e*k) for j in range(n)]
    c=dict(name=name,kind=kind,mr=mr,n=n,k=k,e=e,off=off,nr=nr,cn=nr,gap=3,
           lo=fb(-1000),hi=fb(1000),a=a,zero=[0]*(k+off),pad=[0]*e,bias=bias,weights=weights)
    c.update(kw); return c
def cex_cases(indirect):
    out=[]
    for name,updates in [
      ('qnan_input',dict(a=[0x7fc12345]*4)),
      ('snan_input',dict(a=[0x7f812345]*4)),
      ('qnan_bias',dict(bias=[0x7fc12345])),
      ('nan_lower_bound',dict(lo=0x7fc12345)),
      ('nan_upper_bound',dict(hi=0x7fc12345)),
      ('generated_nan_0_inf',dict(a=[0]*4,weights=[0x7f800000])),
      ('generated_nan_inf_cancel',dict(a=[0x7f800000]*4,bias=[0xff800000])),
    ]:
        base=dict(a=[fb(1)]*4,bias=[0],weights=[fb(1)],lo=fb(-1),hi=fb(1))
        base.update(updates); out.append(case(name,kind='difference',**base))
    out.append(case('fused_rounding',a=[0x3f800001]*4,bias=[fb(-1)],weights=[0x3f7ffffe],lo=fb(-1),hi=fb(1)))
    out.append(case('sequential_cancellation',k=4,a=[fb(1)]*16,bias=[0],
                    weights=[fb(2**24),fb(1),fb(-2**24),fb(1)]))
    wide=65 if indirect else 33
    rows=1 if indirect else 4
    out.append(case('fused_rounding_main_and_tail',mr=rows,n=wide,a=[0x3f800001]*4,
                    bias=[fb(-1)]*wide,weights=[0x3f7ffffe]*wide,lo=fb(-1),hi=fb(1)))
    out.append(case('sequential_cancellation_main_and_tail',mr=rows,n=wide,k=4,a=[fb(1)]*16,
                    bias=[0]*wide,weights=[fb(x) for x in (2**24,1,-2**24,1) for _ in range(wide)]))
    if indirect:
        out.append(case('zero_pointer_inf_weight',kind='difference',pad=[1],zero=[0],bias=[0],weights=[0x7f800000],lo=fb(-1),hi=fb(1)))
        out.append(case('zero_pointer_nan_weight',kind='difference',pad=[1],zero=[0],bias=[0],weights=[0x7fc12345],lo=fb(-1),hi=fb(1)))
        out.append(case('nonzero_zero_buffer',kind='difference',pad=[1],zero=[fb(1)],bias=[0],weights=[fb(1)],lo=fb(-2),hi=fb(2)))
        out.append(case('zero_pointer_finite_control',pad=[1],zero=[0],bias=[0],weights=[fb(1)],lo=fb(-1),hi=fb(1)))
        out.append(case('layout_nr8_control',n=19,k=3,e=2,off=2))
        for nr in (16,32,64): out.append(case('layout_vlmax_'+str(nr),kind='layout_diagnostic',n=19,k=3,e=2,off=2,nr=nr))
    return out
def regression(indirect):
    out=[]
    for mr in ((1,) if indirect else (1,2,3,4)):
      for n in (1,2,3,4,7,8,9,15,16,17,31,32,33,63,64,65):
       for k in (1,2,3,4,5,7,8,9):
        for mode in (0,1):
          e=(3 if mode else 1) if indirect else 1
          off=2 if mode else 0
          c=case(f'finite_m{mr}_n{n}_k{k}_mode{mode}',mr=mr,n=n,k=k,e=e,off=off)
          if indirect and mode: c['pad']=[0,1,0]
          # Second mode has a tight clamp window, to exercise both clamps.
          if mode: c.update(lo=fb(-0.5),hi=fb(0.5))
          out.append(c)
    return out
def packed(c):
    n,k,e,nr=c['n'],c['k'],c['e'],c['nr']; w=[]
    for base in range(0,n,nr):
      w.extend(c['bias'][base+j] if base+j<n else 0 for j in range(nr))
      for p in range(e*k): w.extend(c['weights'][p*n+base+j] if base+j<n else 0 for j in range(nr))
    return w
def write_input(path,cases,indirect):
    with path.open('wb') as f:
      f.write(struct.pack('<I',len(cases)))
      for c in cases:
        f.write(struct.pack('<10I',*(c[x] for x in ('mr','n','k','e','off','nr','cn','gap','lo','hi'))))
        an=(c['e'] if indirect else 4)*(c['k']+c['off'])
        for values in (c['a'][:an],c['zero'],packed(c),c['pad']): f.write(struct.pack('<%dI'%len(values),*values))
def related(a,b):
    x,y=int(a,16),int(b,16)
    if x&0x7fffffff==0 and y&0x7fffffff==0: return True
    if x&0x7f800000==0x7f800000 and x&0x7fffff and y&0x7f800000==0x7f800000 and y&0x7fffff: return True
    return x==y
def configs(binary,side):
    if side=='neon': return {'q7':[str(QA),str(binary)],'q11':[str(QA11),str(binary)]}
    out={}
    for v in (128,256,512):
      cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
      out[f'q7_v{v}']=[str(QR),'-cpu',cpu,str(binary)]
      out[f'q7_v{v}_tail1']=[str(QR),'-cpu',cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true',str(binary)]
      out[f'q11_v{v}']=[str(QR11),'-cpu',cpu,str(binary)]
    return out
