"""Fresh C-031 positive address slices; two actual generated VC fields."""
from pathlib import Path
import json
import hashlib
import re
import shutil
import subprocess
import time


def run(pkg, rd, ledger, model_run):
    pkg, rd, model_run = Path(pkg), Path(rd), Path(model_run)
    assert not rd.exists() or not any(rd.iterdir()); rd.mkdir(parents=True, exist_ok=True)
    p = ledger['pinned_tools']
    s = dict(scope='C031_address_arithmetic_slices_only', partial=True,
             whole_kernel_verified=False, address_slices_verified=False, commands=[])
    def execute(label, cmd):
        cmd=list(map(str,cmd)); t=time.monotonic()
        with (rd/(label+'.stdout')).open('w') as out, (rd/(label+'.stderr')).open('w') as err:
            try: q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120); rc=q.returncode
            except subprocess.TimeoutExpired: rc=124
        s['commands'].append(dict(label=label,argv=cmd,cwd=str(rd),returncode=rc,
            timeout_seconds=120,seconds=time.monotonic()-t))
        assert rc==0,label+': '+(rd/(label+'.stderr')).read_text()[-1500:]
    try:
        for item in p.values():
            assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
        d=rd/'AddressC031'; d.mkdir()
        shutil.copyfile(pkg/'proof/address_c031.c',rd/'address_c031.c')
        execute('qcp',[p['env_exec']['path'],'qcp','--arch=64','--endian=little',
            '--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'address_c031.c'),
            '--coq-output-dir='+str(d),'--coq-logic-path=AddressC031'])
        flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']
        for n in ['NeonLib','VektoRvv','MaxPool']: flags+=['-Q',str(model_run/n),n]
        flags+=['-Q',str(d),'AddressC031']
        shutil.copyfile(pkg/'proof/Address/C031Checked.v',d/'C031Checked.v')
        for n in ['address_c031_goal','C031Checked']:
            execute(n,[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,d/(n+'.v')])
        fields=re.findall(r'Axiom (proof_of_\w+) : (\w+)\.',(d/'address_c031_goal.v').read_text().split('Module Type VC_Correct.',1)[1])
        proved=re.findall(r'Lemma (proof_of_\w+) : (\w+)\.',(d/'C031Checked.v').read_text())
        assert fields==proved and len(fields)==2
        log=(rd/'C031Checked.stdout').read_text(); assert 'addr_of_arrow_field_inv' not in log
        allow=[x.split('#')[0].strip() for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
        assert not [n for n in axioms if not any(a and (n==a or a.endswith('.'+n)) for a in allow)]
        s.update(address_slices_verified=True,VC_fields=2,assumptions=sorted(axioms),
            domain='VEKTO-C-031 common defined C calls; only flat-address consequences checked here')
        return s
    finally: (rd/'status.json').write_text(json.dumps(s,ensure_ascii=False,indent=2)+'\n')
