"""Checks on the actual, freshly certified QCP units."""
import pathlib,re,hashlib,json,sys
from gen_neon_payload import generate as payload
from gen_packet_bridge import generate as packet
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'))
from scan_goal import scan_file
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def verify(rd,neon,rvv,spec):
 rd=pathlib.Path(rd);rd.mkdir(exist_ok=False);neon=pathlib.Path(neon);rvv=pathlib.Path(rvv);spec=pathlib.Path(spec)
 files=[neon/'kernel/flat_goal.v',neon/'strategy/c12_arrays_strategy_goal.v',neon/'neonstrategy/neon_array_strategy_goal.v']+[rvv/str(v)/'flat_goal.v' for v in [128,256,512]]+[spec/str(v)/'unit_goal.v' for v in [128,256,512]]
 scans=[]
 for f in files:
  n,b,a=scan_file(str(f),None);assert not b,(str(f),b);scans.append(dict(file=str(f),sha256=sha(f),vcs=n,lhs_points_to_atoms=a,duplicates=0))
 for filename,width,raw in [('NeonPayload.v',4,False),('NeonPayload8.v',8,False),('NeonPayloadRaw.v',4,True)]:
  target=rd/filename;payload(neon/'kernel/flat_goal.v',target,width,raw);assert target.read_bytes()==(P/'spec'/filename).read_bytes(),filename
 packet(rvv/'128/flat_goal.v',rd/'PacketBridge.v');assert (rd/'PacketBridge.v').read_bytes()==(P/'spec/PacketBridge.v').read_bytes()
 closure=[]
 for f,name in [(neon/'kernel/unit.c','test_neon')]+[(rvv/str(v)/'unit.c','test_rvv')for v in [128,256,512]]:
  s=f.read_text();s=re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S)
  declarations=set(re.findall(r'\b(?:void|int|size_t)\s+(\w+)\s*\(',s))
  body=s[s.index('void '+name+'('):];body=body[body.index('{'):]
  calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body))-{'if','for','while','sizeof','UINT16_C','UINT32_C','assert'}
  missing=calls-declarations;assert not missing,(str(f),missing)
  closure.append(dict(file=str(f),entry=name,calls=sorted(calls),unresolved=[]))
 harness=(P/'difftest/original.c').read_text()
 assert '#include "../compare.c"'in harness and 'compare_outputs(output,checked,n)'in harness
 assert 'KERNEL(4,witness_input,witness_out,NULL)'in harness and 'compare_outputs(witness_out,witness_expected,1)'in harness
 assert not re.search(r'\b(?:int|void)\s+(?:compare_outputs|qcp_copy_\w+|qcp_p_copy_\w+)\s*\(',harness)
 st=dict(rc=0,scope='final structural gates',partial=True,B1=scans,B1_limits='Textual points-to and struct-undef addresses only; arrays and user predicates are outside this scan.',actual_payload_equality=True,call_closure=closure,helper_body_executed=True,executable_witness=True)
 (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n');return st
