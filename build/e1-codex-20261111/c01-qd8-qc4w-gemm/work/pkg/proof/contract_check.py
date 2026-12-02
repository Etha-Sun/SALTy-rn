#!/usr/bin/env python3
"""Exact public contract closure and negative mutation controls.
Parser/normalisation reused from the approved W22 contract-equality gate.
Only whitespace and the front end's restrict qualifier are normalised.
"""
import argparse,hashlib,json,pathlib,sys
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'))
from contract_eq import extract,equal,mutants,whitespace_variant
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--neon-generation',type=pathlib.Path,required=True);ap.add_argument('--rvv-generation',type=pathlib.Path,required=True);ap.add_argument('--caller-unit',type=pathlib.Path,required=True);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();r=a.run_dir.resolve();r.mkdir(parents=True)
 st=dict(argv=[sys.executable]+sys.argv,passed=False,scope='public kernel contracts and mutation controls only',records=[],pins={'spec':sha(P/'spec.c'),'parser':sha(P/'proof/lib/contract_eq.py')})
 try:
  spec=(P/'spec.c').read_text();units=[('NEON',a.neon_generation/'unit.i','test_neon')]+[('RVV'+str(v),a.rvv_generation/str(v)/'unit.i','test_rvv') for v in [128,256,512]]+[('caller-NEON',a.caller_unit,'test_neon'),('caller-RVV',a.caller_unit,'test_rvv'),('caller-equivalent',a.caller_unit,'equivalent')]
  for label,f,name in units:
   text=f.read_text();want=extract(spec,name)[0];got,term=extract(text,name);assert equal(want,got,modulo_restrict=True),label
   assert equal(got,extract(whitespace_variant(text,name),name)[0],modulo_restrict=True)
   neg=[]
   for desc,mutant in mutants(text,name):
    try:bad=extract(mutant,name)[0];rejected=not equal(want,bad,modulo_restrict=True)
    except ValueError:rejected=True
    assert rejected,(label,desc);neg.append(desc)
   st['records'].append(dict(unit=label,path=str(f.resolve()),sha256=sha(f),contract_sha256=hashlib.sha256(got.encode()).hexdigest(),terminator=term,mutations_rejected=neg,whitespace_accepted=True))
  st['passed']=True;print('PASS seven public contracts, 49 rejected mutants, whitespace controls')
 finally:(r/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':main()
