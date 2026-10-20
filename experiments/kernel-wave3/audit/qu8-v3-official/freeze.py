from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[4]
HERE=Path(__file__).resolve().parent
OLD=ROOT.parent/'shim-c'
MODEL=ROOT/'experiments/kernel-wave3/conversion/model-typed-plus-v2'
CANDIDATE=ROOT/'experiments/kernel-wave3/conversion/qu8-f32-vcvt-v3'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
seed=ROOT/'experiments/shim-c-v2/integer-array-v3/qu8-f32-vcvt/frozen.json'
d=json.loads(seed.read_text())
old_lock=OLD/'experiments/shim-c-v2/handoff-model-front/float_model_lock.json'
files={str(Path(p) if Path(p).is_absolute() else OLD/p):h for p,h in json.loads(old_lock.read_text())['files'].items()}
files.update(json.loads((MODEL/'model-lock.json').read_text())['files'])
files[str(old_lock)]=sha(old_lock)
files[str(HERE/'frama_c.py')]=sha(HERE/'frama_c.py')
files[str(MODEL/'model-lock.json')]=sha(MODEL/'model-lock.json')
lock={'version':'wave3-qu8-typed-plus-official01','loadpaths':[],'share':str(MODEL/'.build/wp-share'),'why3_config':str(MODEL/'why3.conf'),'files':files,'scope':'No theory edit: separately restored original Typed+plus. Aggregates actual installed environment plus overlay and ordering launcher.'}
(HERE/'model-lock.json').write_text(json.dumps(lock,indent=2)+'\n')
(HERE/'proof.patch').write_bytes((CANDIDATE/'proof.patch').read_bytes())
d['files']['float_model_lock.json']={'path':str((HERE/'model-lock.json').relative_to(ROOT)),'sha256':sha(HERE/'model-lock.json')}
d['files']['frontend_wrapper.py']={'path':str((HERE/'frama_c.py').relative_to(ROOT)),'sha256':sha(HERE/'frama_c.py')}
d['proof_patches']=[str((HERE/'proof.patch').relative_to(ROOT))]
d['wp_share']=lock['share'];d['wp_why3_config']=lock['why3_config'];d['wp_budget']=1800;d['wp_timeout']=30;d['wp_provers']='tip,cvc5,z3'
d['wave3']={'source_commit':'1b5c46253105caee4f22dd003f1b6e49bd955978','seed_manifest':str(seed.relative_to(ROOT)),'seed_sha256':sha(seed),'proof_sha256':sha(HERE/'proof.patch'),'all_implementation_and_public_spec_hashes_preserved':True,'old_results_inherited':False,'only_environment_paths_and_resource_schedule_changed':True}
(HERE/'frozen.json').write_text(json.dumps(d,indent=2)+'\n')
print(sha(HERE/'frozen.json'))
