#!/usr/bin/env python3
"""Fresh dependency-ordered replay of reused state mathematics and new facts.
No historical .vo is copied. No source-level VC credit is assigned here.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
from pathlib import Path
import re
import shutil
import sys

PKG = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'difftest'))
import run as dt


def run(rd, jobs=32):
    rd=Path(rd).resolve();rd.mkdir(parents=True,exist_ok=False)
    lib=dt.ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'
    for sub,name in [('rvv','RvvModel.v'),('neon','NeonLib.v')]:
        (rd/sub).mkdir();shutil.copy2(lib/sub/name,rd/sub/name)
    shutil.copy2(lib/'rvv/RvvArray.v',rd/'rvv/RvvArray.v')
    for name in ('NeonLibFacts.v','NeonLibV161Facts.v'):
        shutil.copy2(lib/'neon'/name,rd/'neon'/name)
    shutil.copytree(PKG/'spec/X32Packw',rd/'X32Packw')
    (rd/'C17Packw').mkdir()
    for src in [PKG/'proof/PaddingFacts.v',PKG/'proof/ProgramCounterexamples.v',*sorted((PKG/'spec').glob('*.v'))]:
        shutil.copy2(src,rd/'C17Packw'/src.name)
    strategy_dir=rd/'strategy';strategy_dir.mkdir()
    dt.execute([dt.ROOT/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little',
                '--no-exec-info','--input-file='+str(PKG/'proof/strategies/packw.strategies'),
                '--coq-output-dir='+str(strategy_dir),'--coq-logic-path=C17Packw'],rd,'StrategyCheck',timeout=600)
    shutil.copy2(strategy_dir/'packw_strategy_goal.v',rd/'C17Packw/packw_strategy_goal.v')
    shutil.copy2(PKG/'proof/strategies/packw_strategy_proof.v',rd/'C17Packw/packw_strategy_proof.v')
    flags=json.loads((dt.ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    base=[dt.ROOT/'.local/qcp/env-exec.sh',*flags,
          '-Q',rd/'rvv','VektoRvv','-Q',rd/'neon','NeonLib',
          '-Q',rd/'X32Packw','X32Packw','-Q',rd/'C17Packw','C17Packw']
    modules={}
    for sub,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('X32Packw','X32Packw'),('C17Packw','C17Packw')]:
        for p in (rd/sub).glob('*.v'):modules[logical+'.'+p.stem]=p
    deps={}
    for name,p in modules.items():
        names=[]
        for m in re.finditer(r'From (\w+) Require (?:Import|Export)\s+([\w\s]+)\.',p.read_text()):
            names.extend(m[1]+'.'+x for x in m[2].split())
        for m in re.finditer(r'Require (?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)',p.read_text()):
            names.extend(x.strip('.') for x in m[1].split() if '.' in x)
        deps[name]=set(names)&modules.keys()
    done=set();pending=set(modules);active={};records={}
    def compile_one(name):
        source=modules[name].read_text()
        source=re.sub(r'\(\*.*?\*\)', '', source, flags=re.S)
        if name!='C17Packw.packw_strategy_goal':
            assert not re.search(r'\b(?:Admitted|Axiom|Parameter)\b|\btimeout\s+\d+',source),name
        record=dt.execute([*base,modules[name]],rd,name,timeout=600)
        return record
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            for name in sorted(pending):
                if deps[name] <= done:
                    active[pool.submit(compile_one,name)]=name
                    pending.remove(name)
            if not active:raise RuntimeError('Coq dependency cycle: '+str(pending))
            finished,_=wait(active,return_when=FIRST_COMPLETED)
            for future in finished:
                name=active.pop(future);records[name]=future.result();done.add(name)
                print('COQ',name,flush=True)
    allow=set()
    for line in (dt.ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines():
        entry=line.split('#',1)[0].strip()
        if entry:allow.add(entry)
    observed=set()
    for name in modules:
        text=(rd/(name+'.stdout')).read_text()
        for block in text.split('Axioms:')[1:]:
            block=block.split('Closed under the global context')[0]
            for ident in re.findall(r'^([A-Za-z_][\w.]*)\s*:',block,re.M):
                assert ident.split('.')[-1]!='addr_of_arrow_field_inv'
                assert ident in allow or ('.' not in ident and any(a.split('.')[-1]==ident for a in allow)),ident
                observed.add(ident)
    report=dict(jobs=jobs,compiled=records,assumptions=sorted(observed),
                strategies_checked=len(re.findall(r'^id\s*:',(PKG/'proof/strategies/packw.strategies').read_text(),re.M)),source_kernel_proof=False)
    (rd/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__=='__main__':
    run(sys.argv[1],jobs=32)
