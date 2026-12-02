from environment import repo_root
"""Regenerate Coq comparisons with fresh raw ORIGINAL-kernel QEMU results."""
import pathlib,struct,concurrent.futures,subprocess,json
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
def run(hardware,coq,jobs=32):
 hardware=pathlib.Path(hardware);coq=pathlib.Path(coq).resolve()
 aa=[l.split() for l in (hardware/'neon.out').read_text().splitlines() if l.startswith('grid ')]
 bb=[l.split() for l in (hardware/'rvv128.out').read_text().splitlines() if l.startswith('grid ')]
 assert len(aa)==len(bb)==20
 scales=[struct.unpack('<I',struct.pack('<f',x))[0] for x in [0.5,0.02,2**-16,255.0]]
 zps=[1,-1,0,127,-128]
 coords=[(-128,-128),(-128,127),(-1,-1),(-1,1),(0,0),(1,1),(1,3),(3,3),(7,9),(-2,3),(127,127),(127,-128),(16,16),(1,127),(5,-11),(-128,0)]
 chunks=[[] for _ in range(8)];n=0
 for row,(a,b) in enumerate(zip(aa,bb)):
  si,zi=map(int,a[1:3]);assert a[:3]==b[:3]
  for x,y in coords:
   pos=(x+128)*256+(y+128)+3;av=int(a[pos]);bv=int(b[pos]);sb=scales[si];zp=zps[zi]
   statement=f'neon_byte ({x}) ({y}) 0 0 (NeonLib.of32 {sb}) ({zp}) (-128) 127 = ({av}) /\\ rvv_byte ({x}) ({y}) 0 0 (NeonLib.of32 {sb}) ({zp}) (-128) 127 = ({bv})'
   chunks[n%8].append(f'Example dt_{n} : {statement}.\nProof. vm_compute. split; reflexivity. Qed.\nPrint Assumptions dt_{n}.\n');n+=1
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 def one(pair):
  i,proofs=pair;path=coq/'Project'/f'ModelDiff{i}.v'
  path.write_text('From Coq Require Import ZArith.\nFrom SimpleC.SL Require Import FloatLib.\nFrom NeonLib Require Import NeonLib.\nFrom Qs8Model Require Import KernelModel.\nOpen Scope Z_scope.\n'+''.join(proofs))
  cmd=['prlimit','--as=34359738368:34359738368','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(coq/'Project'),'Qs8Model',str(path)]
  q=subprocess.run(cmd,cwd=coq,capture_output=True,timeout=630);(coq/f'ModelDiff{i}.log').write_bytes(q.stdout+q.stderr)
  if q.returncode:raise RuntimeError((q.stdout+q.stderr).decode(errors='replace')[-1800:])
  return {'command':cmd,'rc':q.returncode,'count':len(proofs)}
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:rec=list(pool.map(one,enumerate(chunks)))
 (coq/'model-dt-status.json').write_text(json.dumps({'jobs':jobs,'cases':n,'equalities':2*n,'records':rec},indent=2));return rec
if __name__=='__main__':
 import sys
 run(sys.argv[1],sys.argv[2])
