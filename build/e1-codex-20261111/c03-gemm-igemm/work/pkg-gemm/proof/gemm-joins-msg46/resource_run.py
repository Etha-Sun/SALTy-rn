"""Resource accounting for a single supervisor QCP process, without /usr/bin/time."""
from pathlib import Path
import hashlib,json,os,re,resource,signal,subprocess,time
D=Path(__file__).resolve().parent;P=D.parents[1]
def command(source,directory,vlen):
 env=json.loads((P/'environment.json').read_text());d=Path(directory).resolve()
 return [env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(Path(source).resolve()),'--coq-output-dir='+str(d/'goal'),'--coq-logic-path=C03Msg46Rvv'+str(vlen),'-slp',str(P/'proof/strategies'),'C03Memory','-slp',str(P/'vendor/intrinsics-v1.6.6/neon/strategies'),'neon_array']
def run(source,directory,seconds,memory_gib,vlen):
 assert 0<seconds<=172800 and memory_gib in [64,192]
 d=Path(directory).resolve();d.mkdir(parents=True,exist_ok=False);argv=command(source,d,vlen)
 st=dict(argv=argv,seconds_limit=seconds,memory_bytes=memory_gib*1024**3,source_sha256=hashlib.sha256(Path(source).read_bytes()).hexdigest(),partial=True,formal_complete=False)
 (d/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 read_fd,write_fd=os.pipe()
 def limits():
  os.setsid();resource.setrlimit(resource.RLIMIT_AS,(memory_gib*1024**3,memory_gib*1024**3))
  os.write(write_fd,json.dumps(resource.getrlimit(resource.RLIMIT_AS)).encode());os.close(write_fd)
 start=time.monotonic();timed=False
 with (d/'qcp.stdout').open('wb')as out,(d/'qcp.stderr').open('wb')as err:
  process=subprocess.Popen(argv,stdout=out,stderr=err,preexec_fn=limits,pass_fds=(write_fd,))
  os.close(write_fd);st['effective_child_rlimit_as']=json.loads(os.read(read_fd,256));os.close(read_fd)
  def send(sig):
   try:os.killpg(process.pid,sig)
   except ProcessLookupError:pass
  try:
   while True:
    pid,status,usage=os.wait4(process.pid,os.WNOHANG)
    if pid:break
    elapsed=time.monotonic()-start
    if elapsed>=seconds and not timed:timed=True;send(signal.SIGTERM)
    if elapsed>=seconds+10:send(signal.SIGKILL);_,status,usage=os.wait4(process.pid,0);break
    time.sleep(.25)
  except BaseException as error:
   send(signal.SIGKILL);_,status,usage=os.wait4(process.pid,0);st['controller_exception']=repr(error)
  process.returncode=os.waitstatus_to_exitcode(status)
 goals=list((d/'goal').glob('*_goal.v'));raw='\n'.join(p.read_text()for p in goals);interface=raw.split('Module Type VC_Correct',1)[-1]if'Module Type VC_Correct'in raw else''
 st.update(qcp_rc=124 if timed else process.returncode,process_rc=process.returncode,seconds=time.monotonic()-start,peak_rss_kib=usage.ru_maxrss,user_seconds=usage.ru_utime,system_seconds=usage.ru_stime,attempt_finished=True,raw_goals={str(p.relative_to(d)):hashlib.sha256(p.read_bytes()).hexdigest()for p in goals},native_fields=re.findall(r'^\s*(?:Axiom|Parameter)\s+(\w+)\s*:',interface,re.M));(d/'status.json').write_text(json.dumps(st,indent=2)+'\n');return st
