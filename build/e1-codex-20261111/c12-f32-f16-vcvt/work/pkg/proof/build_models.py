#!/usr/bin/env python3
"""Compile the shared model/lemma closure into fresh, private directories."""
import argparse,pathlib,json,subprocess,concurrent.futures,resource,shutil,time,sys,hashlib
from assumptions import audit
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def build(rd,jobs=32):
 rd=pathlib.Path(rd).resolve();assert jobs==32;assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
 L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[]
 for d in ['neon','rvv','spec']:(rd/d).mkdir()
 maps=['-Q',str(rd/'neon'),'NeonLib','-Q',str(rd/'rvv'),'VektoRvv','-Q',str(rd/'spec'),'C12']
 def limits():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 def cc(p):
  cmd=[str(ROOT/'.local/qcp/env-exec.sh')]+flags+maps+[str(p)];start=time.time();r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=600,preexec_fn=limits);(rd/(p.stem+'.log')).write_text(r.stdout+r.stderr);records.append(dict(argv=cmd,rc=r.returncode,seconds=time.time()-start));assert r.returncode==0,(p.name,r.stderr[-1800:]);return r.stdout
 status=dict(jobs=jobs,argv=[sys.executable]+sys.argv,partial=True,whole_kernel_verified=False,passed=False,rc=1,commands=records)
 try:
  for isa,f in [('neon','NeonLib.v'),('neon','NeonLibFacts.v'),('rvv','RvvModel.v')]:shutil.copy2(L/isa/f,rd/isa/f)
  with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:list(pool.map(cc,[rd/'neon/NeonLib.v',rd/'rvv/RvvModel.v']))
  cc(rd/'neon/NeonLibFacts.v')
  for f in ['BlockModels.v','KernelModel.v','Literals.v','Numeric.v','BitFacts.v','NanBridge.v','NumericBridge.v','NeonPacket.v','NeonPayload.v','NeonPayload8.v','NeonPayloadRaw.v','Packet.v','NeonBridge.v','NeonEight.v','NeonTail.v','NeonSerialization.v','BitArithmetic.v','BlockEquality.v','KernelFacts.v','PacketBridge.v','SpecMemory.v','SpecWitness.v']:
   shutil.copy2(P/'spec'/f,rd/'spec'/f);out=cc(rd/'spec'/f)
   expected=sum(line.startswith('Print Assumptions ')for line in (rd/'spec'/f).read_text().splitlines())
   names=audit(out,expected);status.setdefault('assumptions',{})[f]=names
  status.update(passed=True,rc=3);print('Shared model closure compiled from source')
 except Exception as e:status['error']=repr(e);print(repr(e),file=sys.stderr)
 finally:(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 return status
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);x=a.parse_args();sys.exit(build(x.run_dir,x.jobs)['rc'])
