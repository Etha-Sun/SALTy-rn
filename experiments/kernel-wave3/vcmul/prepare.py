from pathlib import Path
import hashlib,json,sys
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
OLD=ROOT.parent/'shim-c'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
base=ROOT/'experiments/integration-wave2/vcmul-memory/v03/attempts/0001'
d=json.loads((base/'frozen.json').read_text())
model=OLD/'experiments/shim-c-v2/handoff-model-front'
lock=json.loads((model/'float_model_lock.json').read_text())
lock['files']={str(OLD/p if not Path(p).is_absolute() else Path(p)):h for p,h in lock['files'].items()}
lock['share']=str(model/'wp-share');lock['why3_config']=str(model/'why3.conf')
lock['relocation_scope']='Only absolute path resolution against preserved installed local handoff model; no theory edit.'
(HERE/'model-lock.json').write_text(json.dumps(lock,indent=2)+'\n')
(HERE/'proof.patch').write_bytes((base/'proof.patch').read_bytes())
d['files']['float_model_lock.json']={'path':str((HERE/'model-lock.json').relative_to(ROOT)),'sha256':sha(HERE/'model-lock.json')}
d['proof_patches']=[str((HERE/'proof.patch').relative_to(ROOT))]
d['wp_share']=lock['share'];d['wp_why3_config']=lock['why3_config']
d['wave3']={'seed':str(base.relative_to(ROOT)),'source_commit':'1b5c46253105caee4f22dd003f1b6e49bd955978','old_results_inherited':False}
(HERE/'frozen.json').write_text(json.dumps(d,indent=2)+'\n')
sys.path.insert(0,str(ROOT/'tools'))
import shim_c_campaign_private as campaign
_,report=campaign.prepare(HERE,sha(HERE/'frozen.json'),'seed01')
(HERE/'sourceguard01.json').write_text(json.dumps(report,indent=2)+'\n')
a=Path(report['annotated'])
command=[str(model/'frama-c.py'),'-wp-why3-config',str(model/'why3.conf'),'-machdep','gcc_x86_64','-inline-calls','test_neon,test_rvv','-inline-stmt-contracts','-remove-inlined','test_neon,test_rvv','-wp','-wp-rte','-wp-model','Typed+raw+float','-warn-special-float','none','-wp-share',str(model/'wp-share'),'-wp-no-why3-detect','-wp-prover','none','-wp-fct','equivalent','-wp-prop','memory_a_entry_valid,memory_b_entry_valid,memory_o_entry_valid','-wp-print','-wp-driver',str(a/'complex_fp.driver'),str(a/'unit.c')]
(HERE/'print01-command.json').write_text(json.dumps(command,indent=2)+'\n')
print(json.dumps({'guard':report['passed'],'tokens':report['tokens'],'proof_sha256':sha(HERE/'proof.patch')}))
