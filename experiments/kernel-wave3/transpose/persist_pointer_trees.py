"""Persist exact proof script bytes outside ignored proof-session caches."""
from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parents[3];BASE=Path(__file__).resolve().parent/'rvv-address-pilot-v03'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
report_path=BASE/'pointer-review.json';review=json.loads(report_path.read_text())
assert len(review['proofs'])==18
rows=[]
for tree in review['proofs']:
 source=ROOT/tree['script_path'];dest=BASE/'evidence/pointer-trees'/tree['run']/source.name
 dest.parent.mkdir(parents=True,exist_ok=True)
 assert sha(source)==tree['script_sha256']
 if dest.exists():assert dest.read_bytes()==source.read_bytes()
 else:shutil.copyfile(source,dest)
 assert sha(dest)==tree['script_sha256']
 tree['persistent_script_path']=str(dest.relative_to(ROOT));tree['persistent_script_sha256']=sha(dest)
 rows.append({'goal':tree['goal'],'run':tree['run'],'path':tree['persistent_script_path'],'sha256':sha(dest),'same_bytes_as_actual_session_script':True})
index={'trees':rows,'tree_count':18,'all_sha256_match_actual_script':True,'scope':'Exact actual script bytes copied from two independently run sessions; no reconstruction from strategy patterns.','auditor_sha256':sha(Path(__file__))}
index_path=BASE/'evidence/pointer-trees/index.json';index_path.write_text(json.dumps(index,indent=2)+'\n')
review['persistent_proof_tree_index']={'path':str(index_path.relative_to(ROOT)),'sha256':sha(index_path),'tree_count':18,'scope':'Actual script text persisted outside all session/.session/.build paths.'}
report_path.write_text(json.dumps(review,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'trees':18,'review_sha256':sha(report_path),'index':str(index_path.relative_to(ROOT))}))
