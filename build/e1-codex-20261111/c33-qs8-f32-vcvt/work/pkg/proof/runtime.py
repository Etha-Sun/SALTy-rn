"""Finite command execution and fresh-run accounting."""
from paths import PKG,QCP,TOOLS,LIB
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,time,resource,threading,os,json,shlex
class Runner:
 def __init__(self,rd,jobs):
  self.rd=Path(rd).resolve();self.jobs=jobs;self.lock=threading.Lock();self.t0=time.monotonic()
  self.state=dict(passed=False,partial=True,whole_kernel_verified=False,started_at=time.time(),jobs=jobs,commands=[],gates={})
  self.flags=json.loads((QCP/'runtime/coq-flags.json').read_text())['flags']
  self.base=['-Q',self.rd/'coq/rvv','VektoRvv','-Q',self.rd/'coq/neon','NeonLib','-Q',self.rd/'coq/own','C33','-Q',self.rd/'coq/strategies','C33Strategies']
  (self.rd/'logs').mkdir(parents=True,exist_ok=True)
 def save(self):
  with self.lock:
   self.state['wall_seconds']=time.time()-self.state.get('started_at',time.time()-self.t0)
   r=resource.getrusage(resource.RUSAGE_CHILDREN)
   self.state['resource_children_aggregate']=dict(user_seconds=r.ru_utime,system_seconds=r.ru_stime,maxrss_kib=r.ru_maxrss)
   (self.rd/'status.json').write_text(json.dumps(self.state,indent=2)+'\n')
 def run(self,label,cmd,mem=32,seconds=600,expected=0):
  cmd=['timeout',str(seconds),'prlimit','--as='+str(mem*2**30),'--',*map(str,cmd)]
  log=self.rd/'logs'/(label+'.log');log.parent.mkdir(parents=True,exist_ok=True);t=time.monotonic()
  env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',ZIG_GLOBAL_CACHE_DIR=str(self.rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(self.rd/'zig-local'))
  with log.open('w') as f:p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,cwd=self.rd,env=env)
  record=dict(label=label,argv=cmd,command_line=shlex.join(cmd),cwd=str(self.rd),rc=p.returncode,wall_seconds=time.monotonic()-t,memory_gib=mem,timeout_seconds=seconds,log=str(log.relative_to(self.rd)))
  log.with_suffix('.command.json').write_text(json.dumps(record,indent=2)+'\n')
  with self.lock:self.state['commands'].append(record)
  if expected is not None and p.returncode!=expected:raise RuntimeError(f'{label}: rc={p.returncode}, expected {expected}; see {log}')
  return p.returncode,log.read_text()
 def coq(self,label,file,extra=(),expected=0,seconds=600):
  return self.run(label,[QCP/'env-exec.sh',*self.flags,*self.base,*extra,file],expected=expected,seconds=seconds)
 def pool(self,fn,items):
  with ThreadPoolExecutor(max_workers=self.jobs) as ex:return list(ex.map(fn,items))
