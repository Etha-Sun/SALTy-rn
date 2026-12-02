"""Fresh main-body replay and complete VC_Correct interfaces, all target profiles."""
from pathlib import Path
import json,subprocess,time,sys,hashlib

def run(pkg,rd,ledger,prepared,model,jobs=32):
    pkg,rd,prepared,model=map(Path,[pkg,rd,prepared,model]);assert jobs==32 and(not rd.exists()or not any(rd.iterdir()));rd.mkdir(parents=True,exist_ok=True)
    s=dict(target='approved A_fixed(size_t plus signed alpha) versus original Bopt, C017/C018/C031 domain',partial=True,whole_kernel_verified=False,jobs=32,commands=[],profiles=[],main_bodies_verified=False)
    py=ledger['pinned_tools']['python']['path']
    try:
        for isa,v in [('neon',128)]+[('rvv',v)for v in [128,256,512]]:
            label=isa+str(v);d=rd/label;cmd=[py,str(pkg/'proof'/('kernel_'+isa+'_dev.py')),'--jobs','32','--vlen',str(v),'--prepare-run',str(prepared),'--model-run',str(model),'--close-interface','--run-dir',str(d)];t=time.monotonic()
            with(rd/(label+'.stdout')).open('w')as out,(rd/(label+'.stderr')).open('w')as err:
                try:rc=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=1800).returncode
                except subprocess.TimeoutExpired:rc=124
            s['commands'].append(dict(argv=cmd,cwd=str(rd),returncode=rc,expected_returncode=3,timeout_seconds=1800,seconds=time.monotonic()-t));assert rc==3,label
            ps=json.loads((d/'status.json').read_text());count=385 if isa=='neon'else 82
            assert ps['VC_fields']==count and len(ps['proved'])==count and not ps['failed']and ps['complete_VC_Correct_instantiated']and ps['written_proof_assumptions_checked']and ps['core_proof_assumptions_checked']
            assert not any(k in ps for k in ['foundation_reused_development_only','bootstrap_compiled_foundation_reused_development_only'])
            ns='KernelNeon'if isa=='neon'else'KernelRvv'
            for src in(pkg/'proof'/ns/'Obligations').glob('*.v'):assert src.read_bytes()==(d/ns/src.name).read_bytes()
            for src in(pkg/'proof'/ns).glob('*.v'):assert src.read_bytes()==(d/ns/src.name).read_bytes()
            s['profiles'].append(dict(isa=isa,VLEN=v,kernel_body_vc_verified=True,VC_fields=count,complete_VC_Correct_instantiated=True,all_assumptions_checked=True))
        s['main_bodies_verified']=True;return s
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
