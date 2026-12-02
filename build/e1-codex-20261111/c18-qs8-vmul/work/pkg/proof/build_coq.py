from environment import repo_root
import concurrent.futures,hashlib,json,pathlib,shutil,subprocess
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
def run(rd,jobs=32):
 rd=pathlib.Path(rd).resolve();rd.mkdir(parents=True,exist_ok=True)
 for name,src in [*[(n+'.v',P/'proof/coq'/(n+'.v')) for n in ['MemoryModel','BorrowWindow','ByteViews','FpCompute','NeonConstants','RvvFacts','ReadFacts','VectorViews','ByteRecover','FloatComm','NeonNumbers','NeonVectorFacts','NeonPipeline','NeonRead','NeonStores','PublicDomain','CommonAuto','ComparatorModel','ComparatorArray','KernelCounterexample','QuantizationBounds','MagicBits','RvvRound','ReadWitness','RoundBounds','NumericOps','CentralRound','FloatEncoding','SaturationRound','ScalarViews','ModelTolerance','IntervalFacts','ToleranceWitness']],('KernelModel.v',P/'proof/coq/KernelModel.v'),('ToleranceStructure.v',P/'proof/coq/ToleranceStructure.v'),('observation.v',P/'spec/observation.v'),('NeonLib.v',L/'neon/NeonLib.v'),('NeonLibFacts.v',L/'neon/NeonLibFacts.v'),('RvvModel.v',L/'rvv/RvvModel.v'),('Counterexample.v',P/'proof/coq/Counterexample.v')]:
  sub='NeonLib' if name in ['NeonLib.v','NeonLibFacts.v'] else 'VektoRvv' if name=='RvvModel.v' else 'Project'
  (rd/sub).mkdir(exist_ok=True);shutil.copyfile(src,rd/sub/name)
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 def compile(name):
  cmd=['prlimit','--as=34359738368:34359738368','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(rd/'Project'),'Qs8Model','-Q',str(rd/'NeonLib'),'NeonLib','-Q',str(rd/'VektoRvv'),'VektoRvv',str(rd/('NeonLib' if name in ['NeonLib','NeonLibFacts'] else 'VektoRvv' if name=='RvvModel' else 'Project')/(name+'.v'))]
  p=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=630)
  (rd/(name+'.log')).write_bytes(p.stdout+p.stderr)
  if p.returncode:raise RuntimeError(name+': '+(p.stdout+p.stderr).decode(errors='replace')[-2000:])
  return {'module':name,'command':cmd,'rc':p.returncode}
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:rec=list(pool.map(compile,['NeonLib','RvvModel']))
 rec.append(compile('NeonLibFacts'))
 rec.append(compile('Counterexample'));rec.append(compile('observation'));rec.append(compile('ToleranceStructure'));rec.append(compile('KernelModel'));rec.append(compile('MemoryModel'))
 for name in ['BorrowWindow','ByteViews','FpCompute','NeonConstants','RvvFacts','ReadFacts','VectorViews','ByteRecover','FloatComm','NeonNumbers','NeonVectorFacts','NeonPipeline','NeonRead','NeonStores','PublicDomain','CommonAuto','ComparatorModel','ComparatorArray','KernelCounterexample','QuantizationBounds','MagicBits','RvvRound','ReadWitness','RoundBounds','NumericOps','CentralRound','FloatEncoding','SaturationRound','ScalarViews','ModelTolerance','IntervalFacts','ToleranceWitness']:rec.append(compile(name))
 (rd/'coq-status.json').write_text(json.dumps({'jobs':jobs,'records':rec},indent=2));return rec
if __name__=='__main__':
 import sys
 print(json.dumps(run(sys.argv[1]),indent=2))
