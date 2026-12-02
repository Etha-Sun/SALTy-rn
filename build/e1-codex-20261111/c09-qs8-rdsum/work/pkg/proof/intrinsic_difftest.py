#!/usr/bin/env python3
"""Rerun used v1.6 list models against real-instruction outputs, with negative controls.
The two published generators are reused; only their external inventory location and operation selection are configured.
"""
import atexit,argparse,concurrent.futures as cf,hashlib,json,os,re,subprocess,sys,time,types
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);W=R/'build/e2e3-workers-20261106';L=W/'intrinsics-v1.6.7';T=R/'research/sol-pipeline-comparison-20261030/tools'
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);records=[];sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
atexit.register(lambda: (D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,passed=False,partial=True,records=records),indent=2)+'\n') if not (D/'status.json').exists() else None)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(D/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(D/'zig-local'))
def run(label,cmd,cwd=None,limit=300,stdin=None):
 cmd=list(map(str,cmd));t=time.monotonic()
 try:
  r=subprocess.run(cmd,cwd=cwd,env=env,input=stdin,capture_output=True,text=True,timeout=limit);rc,so,se=r.returncode,r.stdout,r.stderr
 except subprocess.TimeoutExpired as e:rc,so,se=124,(e.stdout or b'').decode(),(e.stderr or b'').decode()
 (D/(label+'.log')).write_text(so+se);records.append(dict(label=label,command=cmd,cwd=str(cwd or Path.cwd()),rc=rc,seconds=time.monotonic()-t));return rc,so
def neon_observation(label,cmd):
 # Retry only a process exit with no observations; every attempt is retained.
 # A successful attempt still needs the complete published Coq comparison.
 for attempt in range(1,4):
  rc,out=run(label+'-attempt-'+str(attempt),cmd)
  if rc==0 or rc!=-11 or out:return rc,out
 return rc,out
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']
def coq(label,file,ns,folder):
 return run(label,['timeout','--kill-after=5s','300','prlimit','--as=17179869184','--',R/'.local/qcp/env-exec.sh',*flags,'-Q',folder,ns,Path(file).name],cwd=folder,limit=310)[0]
def code(path):return re.sub(r'/\*.*?\*/|//[^\n]*','',path.read_text(),flags=re.S)
nn=sorted(set(re.findall(r'\b(v\w+)\s*\(',code(P/'impl/qs8-rdsum.A-neon.c'))))
rnames=sorted(set(re.findall(r'\b(__riscv_\w+)\s*\(',code(P/'impl/qs8-rdsum.Bopt-rvv.c'))))
rn=[n if 'vsetvl' in n else 'qcp_p_'+n.removeprefix('__riscv_')for n in rnames]
# Import the exact published RVV generator while supplying its separately shipped inventory.
gp=L/'rvv/difftest/gen_difftest.py';inventory=W/'w32-intr-rvv-hvx/work/inventory.json';source=gp.read_text();old="SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))";assert source.count(old)==1;source=source.replace(old,'SIGS = load_sigs('+repr(str(inventory))+')')
G=types.ModuleType('gen_difftest');G.__file__=str(gp);sys.modules['gen_difftest']=G;exec(compile(source,str(gp),'exec'),G.__dict__)
# Keep generator tables intact: the selected cases are filtered only after generation.
cp=L/'rvv/difftest/gen_coq.py';C=types.ModuleType('gen_coq');C.__file__=str(cp);exec(compile(cp.read_text(),str(cp),'exec'),C.__dict__)
rd=D/'rvv';rd.mkdir();(rd/'rvv_dt.c').write_text(G.gen_c())
base=[T/'ziglang/zig','cc','-O2','-static','-ffp-contract=off']
rc,_=run('rvv-build',base+['-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v+zvfh',rd/'rvv_dt.c','-o',rd/'dt'],limit=300)
checks=[];bad=bool(rc);case_counts={}
if not bad:
 for v in (128,256,512):
  vd=rd/str(v);vd.mkdir();(vd/'coq').mkdir();cd=vd/'coq'
  for f in ('RvvModel.v','DiffLib.v'):(cd/f).write_bytes((L/'rvv'/f).read_bytes())
  cases=[x for x in G.make_cases(v,20261110) if x['op'] in rn];assert set(x['op'] for x in cases)==set(rn)
  inp='\n'.join(G.case_line(x) for x in cases)+'\n';(vd/'cases.txt').write_text(inp)
  outs=[]
  for tag,suffix in [('default',''),('ones',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
   r,out=run(f'rvv-{v}-{tag}',[T/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'+suffix,rd/'dt'],stdin=inp);bad|=bool(r);outs.append([line.split() for line in out.splitlines()])
  assert all(len(o)==len(cases) for o in outs)
  for f in ('RvvModel.v','DiffLib.v'):bad|=bool(coq(f'rvv-{v}-{f}',cd/f,'VektoRvv',cd))
  for name in rn:
   selected=[(c,o) for c,o in zip(cases,outs[0]) if c['op']==name];cs=[c for c,o in selected];os_=[[int(x) for x in o[1:]] for c,o in selected]
   if G.OPS[name]['shape']=='vsetvl':os_=[[o[1]] for o in os_]
   f='Dt_'+name.replace('__riscv_','rv_')+'.v';text,count=C.op_file(name,v,cs,os_);(cd/f).write_text(text);checks.append((f'rvv-{v}-{name}',cd/f,'VektoRvv',cd,False));case_counts[f'{v}:{name}']=count
   # Same inputs, one observed active bit flipped; the model checker must reject it.
   neg=[list(o) for o in os_];i=next(i for i,(c,o) in enumerate(zip(cs,neg)) if o and (c.get('vl',1)>0 or G.OPS[name]['shape']=='vsetvl'));neg[i][0]^=1
   text,_=C.op_file(name,v,cs,neg);nf='Neg_'+f;(cd/nf).write_text(text);checks.append((f'negative-rvv-{v}-{name}',cd/nf,'VektoRvv',cd,True))
  for c,x,y in zip(cases,outs[0],outs[1]):
   if G.OPS[c['op']]['shape']=='vsetvl':assert x==y
   else:assert x[:1+c['vl']]==y[:1+c['vl']]
# NEON uses the exact published C harness, and its published Coq data generator.
nd=D/'neon';nd.mkdir();(nd/'NeonLib.v').write_bytes((L/'neon/NeonLib.v').read_bytes())
ngp=W/'w31-intr-neon/work/gen/gen_chk.py';sys.path.insert(0,str(ngp.parent));ngsrc=ngp.read_text();assert ngsrc.endswith('main(*sys.argv[1:4])\n');ng={'__file__':str(ngp),'__name__':'neon_checker_config'};exec(compile(ngsrc.rsplit('main(*sys.argv[1:4])',1)[0],str(ngp),'exec'),ng);ng['OPS']=[o for o in ng['OPS'] if o['name'] in nn];assert set(o['name'] for o in ng['OPS'])==set(nn)
for opt in ('O0','O2'):
 r,_=run('neon-build-'+opt,[T/'ziglang/zig','cc','-target','aarch64-linux-musl','-'+opt,'-static','-ffp-contract=off',L/'neon/difftest/neon_dt.c','-o',nd/('dt_'+opt)],limit=300);bad|=bool(r)
 out_all='FPCR 0\n'
 for name in nn:
  r,out=neon_observation('neon-'+opt+'-'+name,[T/'qemu-aarch64-static',nd/('dt_'+opt),'700',name]);bad|=bool(r);assert out.startswith('FPCR 0\n');out_all+=out.split('\n',1)[1]
 (nd/('dt_'+opt+'.out')).write_text(out_all)
ng['main'](str(nd/'dt_O0.out'),str(nd/'dt_O2.out'),str(nd))
bad|=bool(coq('neon-model',nd/'NeonLib.v','NeonLib',nd))
for f in sorted(nd.glob('Chk_*.v')):
 checks.append((f.stem,f,'NeonLib',nd,False));text=f.read_text();# Mutation of the checker conclusion is a rejection control.
 nf=nd/('Neg_'+f.name);nf.write_text(text.replace('forallb chk dt = true.','forallb chk dt = false.'));checks.append(('negative-'+f.stem,nf,'NeonLib',nd,True))
def check(entry):
 label,f,ns,folder,negative=entry;rc=coq(label,f,ns,folder);ok=(rc==1 if negative else rc==0);print(label,rc,flush=True);return ok
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:passed=list(ex.map(check,checks))
bad|=not all(passed)
status=dict(jobs=args.jobs,passed=not bad,qemu_empty_output_retry=dict(max_attempts=3,returncode=-11,requires_empty_stdout=True,all_attempts_recorded=True),scope='Used v1.6 intrinsic models versus freshly executed real intrinsics; not whole kernel equivalence',case_counts=case_counts,records=records,source_sha256={str(p):sha(p) for p in [gp,cp,inventory,ngp,ngp.parent/'neon_table.py',L/'rvv/RvvModel.v',L/'neon/NeonLib.v',L/'neon/difftest/neon_dt.c']})
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');raise SystemExit(1 if bad else 0)
