"""Fresh concrete pure-call witness (W22 structure), plus existing actual C allocations."""
from pathlib import Path
import hashlib,json,re,subprocess,time,shutil

def run(pkg,rd,ledger,model):
    pkg,rd,model=Path(pkg),Path(rd),Path(model);assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    p=ledger['pinned_tools'];src=rd/'SpecWitness.v';shutil.copyfile(pkg/'proof/bridge/SpecWitness.v',src)
    assert not re.search(r'\b(?:Admitted|admit|Axiom|Abort|timeout)\b',src.read_text())
    flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']
    for n in ['NeonLib','VektoRvv','MaxPool']:flags+=['-Q',str(model/n),n]
    cmd=[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,src];t=time.monotonic()
    s=dict(partial=True,whole_kernel_verified=False,jobs=32,source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),nonempty_pure_call_geometry=False,scope='concrete geometry/word/params/C031/result witness, as in W22; actual allocated native calls checked separately',commands=[])
    try:
        with(rd/'compile.stdout').open('w')as out,(rd/'compile.stderr').open('w')as err:
            try:rc=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120).returncode
            except subprocess.TimeoutExpired:rc=124
        s['commands'].append(dict(argv=list(map(str,cmd)),cwd=str(rd),returncode=rc,timeout_seconds=120,seconds=time.monotonic()-t));assert rc==0
        log=(rd/'compile.stdout').read_text();assert 'addr_of_arrow_field_inv'not in log
        allow=[x.split('#')[0].strip()for x in(pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
        assert not[n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
        s['nonempty_pure_call_geometry']=True;s['assumptions_checked']=True;return s
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
