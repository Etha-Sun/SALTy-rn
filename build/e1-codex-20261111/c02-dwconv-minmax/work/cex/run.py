#!/usr/bin/env python3
"""Rebuild unchanged A/Bopt, replay all raw bits against sealed expected.json.
--record is an explicit baseline creation step, never used by a future proof gate.
"""
import argparse, concurrent.futures, hashlib, json, os, pathlib, subprocess, time
W=pathlib.Path(__file__).resolve().parents[1]
R=W.parents[3]
T=R/'research/sol-pipeline-comparison-20261030/tools'
p=argparse.ArgumentParser(); p.add_argument('--run-dir',required=True); p.add_argument('--jobs',type=int,default=32); p.add_argument('--record',action='store_true'); a=p.parse_args()
rd=pathlib.Path(a.run_dir).resolve(); rd.mkdir(parents=True,exist_ok=True)
if any(rd.iterdir()): raise SystemExit('run-dir must be empty')
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
st={'argv':__import__('sys').argv,'cwd':str(pathlib.Path.cwd()),'jobs':a.jobs,'partial':True,'passed':False,'scope':'stage-2a original C/QEMU only; no proof','commands':[],'hashes':{}}
def sha(f): return hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
def run(cmd,tag,stdin=None):
 start=time.time(); q=subprocess.run(list(map(str,cmd)),input=stdin,capture_output=True,env=env,timeout=600)
 (rd/(tag+'.stdout')).write_bytes(q.stdout); (rd/(tag+'.stderr')).write_bytes(q.stderr)
 st['commands'].append({'argv':list(map(str,cmd)),'rc':q.returncode,'seconds':time.time()-start,'stdout':tag+'.stdout','stderr':tag+'.stderr'})
 if q.returncode == -11 and 'qemu' in str(cmd[0]) and not tag.endswith('-retry'):
  return run(cmd,tag+'-retry',stdin)
 if q.returncode: raise RuntimeError(tag+': '+q.stderr.decode(errors='replace')[-2000:])
 return q.stdout
cases=[{'id':i,'mode':i,'n':1 if i==1 else 4,'width':1,'offset':0,'pixelstep':0,'gap':0,'sentinel':0} for i in range(1,6)]
for mode in [0,6]:
 for n in [1,2,3,4,5,7,8,15,16,17,31,32,33,63,64,65]:
  for width in [1,2,3]:
   cases.append(dict(id=len(cases)+1,mode=mode,n=n,width=width,offset=2,pixelstep=1,gap=2,sentinel=1))
stdin=''.join(' '.join(str(c[k]) for k in ['id','mode','n','width','offset','pixelstep','gap','sentinel'])+'\n' for c in cases).encode()
(rd/'cases.txt').write_bytes(stdin)
try:
 for pinned,digest in json.loads((W/'cex/pins.json').read_text()).items():
  assert sha(pinned)==digest,'pinned source/tool changed: '+pinned
 for f in [W/'cex/harness.c',W/'cex/run.py',*sorted((W/'impl').glob('*.c')),T/'ziglang/zig',T/'qemu-aarch64-static',T/'qemu-riscv64-static']:
  st['hashes'][str(f)]=sha(f)
 for arch,target,extra in [('A','aarch64-linux-musl',['-DISA_NEON']),('B','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
  run([T/'ziglang/zig','cc','-target',target,*extra,'-O2','-static','-ffp-contract=off','-fno-fast-math',W/'cex/harness.c','-o',rd/(arch+'.elf')],'compile-'+arch)
  st['hashes'][arch+'.elf']=sha(rd/(arch+'.elf'))
 tasks=[('A-qemu7',[T/'qemu-aarch64-static',rd/'A.elf'])]
 tasks += [(f'B-qemu7-vlen{v}',[T/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',rd/'B.elf']) for v in [128,256,512]]
 q11=T/'qemu-11.1.3-dl/x/usr/bin'
 for arch in ['aarch64','riscv64']: st['hashes'][str(q11/('qemu-'+arch))]=sha(q11/('qemu-'+arch))
 tasks += [('A-qemu11',[q11/'qemu-aarch64',rd/'A.elf'])]
 tasks += [(f'B-qemu11-vlen{v}',[q11/'qemu-riscv64','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',rd/'B.elf']) for v in [128,256,512]]
 outputs={}
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  fs={pool.submit(run,cmd,name,stdin):name for name,cmd in tasks}
  for f in concurrent.futures.as_completed(fs): outputs[fs[f]]=f.result().decode()
 # Independent numeric witnesses and geometry controls, beyond golden replay.
 for key,value in outputs.items():
  lines=[[int(x,16) for x in line.split()[1:]] for line in value.splitlines()]
  assert len(lines)==len(cases)
  wanted=[0x40000000,0,0x7fc00000,0x7fc00000,0x7fc00000] if key.startswith('A-') else [0,0x3f800000,0xcc000000,0,0]
  for i,w in enumerate(wanted): assert all(x==w for x in lines[i])
  for c,line in zip(cases,lines):
   assert len(line)==c['width']*(c['n']+c['gap'])
   for pixel in range(c['width']):
    start=pixel*(c['n']+c['gap'])
    assert all(x==0x4f123456 for x in line[start+c['n']:start+c['n']+c['gap']])
    if c['mode']==0: assert all(x==0 for x in line[start:start+c['n']])
 result={'cases':cases,'outputs':dict(sorted(outputs.items()))}
 payload=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode(); (rd/'results.json').write_bytes(payload)
 expected=W/'cex/expected.json'
 if a.record:
  if expected.exists(): raise RuntimeError('refusing to overwrite expected.json')
  expected.write_bytes(payload)
 else:
  assert payload==expected.read_bytes(),'byte comparison against expected.json failed'
 st.update(partial=True,passed=False,stage_2a_passed=True,rc=3,expected_sha256=sha(expected))
except Exception as e:
 st.update(error=str(e),rc=1); raise
finally:
 (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
print('stage-2a C replay PASS; whole-kernel proof remains incomplete')
raise SystemExit(3)  # partial experiment: never a whole-kernel proof success
