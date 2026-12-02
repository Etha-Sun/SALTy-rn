"""Check fresh successful proof logs against the unchanged standard allowlist."""
import argparse, hashlib, json, re
from pathlib import Path
from paths import REPO
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('logs',nargs='+');a=p.parse_args()
provider=REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
allowed={line.split('#')[0].strip().split()[0] for line in provider.read_text().splitlines() if line.split('#')[0].strip()}
short={x.rsplit('.',1)[-1] for x in allowed};records=[]
for name in a.logs:
 f=Path(name);text=f.read_text();names=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',text,re.M))-{'Axioms','Warning'}
 bad=sorted(names-allowed-short)
 if 'addr_of_arrow_field_inv' in text:bad.append('forbidden inverse axiom')
 assert 'Axioms:' in text or 'Closed under the global context' in text,name
 records.append(dict(file=str(f),sha256=hashlib.sha256(f.read_bytes()).hexdigest(),assumptions=sorted(names),unexpected=bad))
passed=not any(x['unexpected'] for x in records)
Path(a.out).write_text(json.dumps(dict(passed=passed,allowlist_sha256=hashlib.sha256(provider.read_bytes()).hexdigest(),records=records),indent=2)+'\n')
raise SystemExit(0 if passed else 1)
