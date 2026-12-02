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
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True)
    ap.add_argument('--record-expected',action='store_true'); args=ap.parse_args()
    if args.jobs!=32: ap.error('new batches must configure --jobs 32')
    rd=args.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()): ap.error('run directory must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    status={'schema':'c03-phase2a-v1','argv':[sys.executable,*sys.argv],'cwd':os.getcwd(),'jobs':32,
            'scope':'C/QEMU only; formal proof not run','formal_complete':False,'commands':[],'passed':False}
    start=time.time()
    def command(cmd,label,env=None,limit=120):
      t=time.time(); r=subprocess.run(cmd,capture_output=True,env=env,timeout=limit)
      (rd/(label+'.stdout')).write_bytes(r.stdout);(rd/(label+'.stderr')).write_bytes(r.stderr)
      status['commands'].append(dict(argv=cmd,rc=r.returncode,seconds=round(time.time()-t,3),timeout_seconds=limit,log=label))
      if r.returncode: raise RuntimeError(f'{label}: rc={r.returncode}; see {rd/(label+".stderr")}')
      return r.stdout
    try:
      for f,s in SOURCE_SHA.items(): assert sha(WORK/'impl'/f)==s,f
      pins={n:sha(pathlib.Path(p)) for n,p in ENVIRONMENT['native_tools'].items()}
      pins.update({n:sha(WORK/n) for n in ['difftest/original_kernel.c','difftest/original_replay.py']})
      pinfile=WORK/'difftest/tool-pins.json'
      if pinfile.exists(): assert json.loads(pinfile.read_text())==pins,'tool/harness hashes changed'
      elif args.record_expected: pinfile.write_bytes(dump(pins))
      else: raise RuntimeError('missing tool-pins.json')
      status['sha256']=pins;status['sources']=SOURCE_SHA
      datasets={}
      for kernel,ind in [('gemm',False),('igemm',True)]:
        cs=cex_cases(ind)+regression(ind);datasets[kernel]=cs
        (rd/(kernel+'.cases.json')).write_bytes(dump(cs));write_input(rd/(kernel+'.in'),cs,ind)
      def build(task):
        kernel,side,opt=task; label=f'{kernel}_{side}_{opt}'
        cache=rd/(label+'_cache');env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(cache),ZIG_LOCAL_CACHE_DIR=str(cache))
        cmd=[str(ZIG),'cc','-target','riscv64-linux-musl' if side=='rvv' else 'aarch64-linux-musl']
        if side=='rvv': cmd+=['-mcpu=baseline_rv64+v','-DSIDE_RVV']
        if kernel=='igemm': cmd+=['-DINDIRECT']
        cmd+=['-'+opt,'-ffp-contract=off','-fno-fast-math','-fno-strict-aliasing','-static',str(WORK/'difftest/original_kernel.c'),'-o',str(rd/label),'-lm']
        command(cmd,'build_'+label,env,limit=120)
        return task,rd/label
      tasks=[(k,s,o) for k in datasets for s in ('neon','rvv') for o in ('O0','O2')]
      with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool: binaries=list(pool.map(build,tasks))
      runtasks=[]
      for (k,s,o),binary in binaries:
        for config,cmd in configs(binary,s).items(): runtasks.append((k,s,o,config,cmd))
      def run(task):
        k,s,o,config,cmd=task;label=f'run_{k}_{s}_{o}_{config}'
        output=command(cmd+[str(rd/(k+'.in'))],label,limit=90)
        rows=[json.loads(line) for line in output.splitlines()]; cs=datasets[k]
        assert len(rows)==len(cs),(label,len(rows),len(cs))
        mism=[];diag=[]
        for i,(c,row) in enumerate(zip(cs,rows)):
          assert row['index']==i and row['guards'] and row['inputs'] and row['pack'],(label,c['name'],'memory check')
          eq=all(related(a,b) for a,b in zip(row['bits'],row['oracle']))
          assert len(row['bits'])==c['mr']*c['n'] and len(row['oracle'])==len(row['bits'])
          if c['kind']=='control': assert eq,(label,c['name'],'oracle mismatch')
          elif c['kind']=='layout_diagnostic':
            assert not eq,(label,c['name'],'negative control unexpectedly passed');diag.append(c['name'])
          elif not eq: mism.append(c['name'])
        return k,s,o,config,rows,mism,diag
      with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool: results=list(pool.map(run,runtasks))
      expected={'schema':'c03-original-kernel-cex-v1','observation':'numeric equality or both NaN; signed zeros equal',
                'sources':SOURCE_SHA,'cases':{k:cex_cases(k=='igemm') for k in datasets},'results':{}}
      status['runs']=[]
      for k,s,o,config,rows,mism,diag in results:
        key=f'{k}_{s}_{o}_{config}';ncx=len(cex_cases(k=='igemm'))
        expected['results'][key]=rows[:ncx]
        status['runs'].append(dict(config=key,cases=len(rows),outputs=sum(len(x['bits']) for x in rows),oracle_mismatches=mism,layout_diagnostics=diag))
      # Every numerical difference candidate must differ between A and all B profiles.
      for k in datasets:
        for opt in ('O0','O2'):
          a=expected['results'][f'{k}_neon_{opt}_q7']
          for config in configs(pathlib.Path('unused'),'rvv'):
            b=expected['results'][f'{k}_rvv_{opt}_{config}']
            for i,c in enumerate(expected['cases'][k]):
              if c['kind']=='difference': assert any(not related(x,y) for x,y in zip(a[i]['bits'],b[i]['bits'])),(k,opt,config,c['name'])
      actual=dump(expected);(rd/'actual-cex.json').write_bytes(actual)
      dest=WORK/'cex/expected.json'
      if args.record_expected:
        if dest.exists(): raise RuntimeError('refusing to overwrite existing expected.json')
        dest.parent.mkdir(exist_ok=True);dest.write_bytes(actual)
      else: assert dest.read_bytes()==actual,'cex/expected.json differs byte-for-byte'
      status['expected_sha256']=sha(dest);status['passed']=True;status['rc']=0
      print(f'PASS C/QEMU only: {len(results)} configurations; '+', '.join(f'{k} {len(v)} cases/config' for k,v in datasets.items()))
      return 0
    except Exception as exc:
      status['error']=repr(exc);status['rc']=1;print(repr(exc),file=sys.stderr);return 1
    finally:
      status['seconds']=round(time.time()-start,3);(rd/'status.json').write_bytes(dump(status))
if __name__=='__main__': sys.exit(main())
