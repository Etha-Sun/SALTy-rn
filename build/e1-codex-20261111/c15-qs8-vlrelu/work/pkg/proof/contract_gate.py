"""Exact callee contracts, intrinsic library text, and mutation controls."""
from pathlib import Path
import json
import re
import contract_eq as C


def mutants(text,name):
    start,end,_=C._locate(text,name);part=text[start:end];items=[]
    def change(label,pos,new,width=1):items.append((label,text[:start]+part[:pos]+new+part[pos+width:]+text[end:]))
    r=part.index('Require');m=re.search(r'\d',part[r:]);change('require digit',r+m.start(),str((int(m[0])+1)%10))
    m=re.search('<=',part[r:]);change('comparison',r+m.start(),'<',2)
    n=part.index(name);change('callee name',n+len(name)-1,'x')
    e=part.index('Ensure');m=re.search(r'qlr_values',part[e:]);change('result model',e+m.start(),'x')
    q=part.index('const int8_t*');change('input const',q,'',6)
    w=part.index('With')+4;m=re.search(r'\bA\b',part[w:]);change('quantified variable',w+m.start(),'B')
    assert len(items)==6
    return items


def contracts(generation,spec_generation,ledger,out):
    generation=Path(generation);spec_generation=Path(spec_generation)
    lib=Path(ledger['library']['manifest']['path']).parent;records=[]
    neon=(generation/'neon/unit.i').read_text()
    # These prefixes are byte-for-byte library headers before preprocessing.
    assert (generation/'neon/unit.c').read_text().startswith((lib/'neon/neon_contracts.h').read_text())
    for v in (128,256,512):
        rvv=(generation/f'rvv{v}/unit.i').read_text()
        assert (generation/f'rvv{v}/unit.c').read_text().startswith((lib/f'rvv/rvv_contracts_vlen{v}.h').read_text())
        spec=(spec_generation/f'spec{v}/unit.i').read_text()
        for name,kernel in [('test_neon',neon),('test_rvv',rvv)]:
            a,ta=C.extract(kernel,name);b,tb=C.extract(spec,name)
            assert ta=='{' and tb==';' and C.equal(a,b)
            count=0
            for side,source,other in [('spec',spec,a),('kernel',kernel,b)]:
                for label,mut in mutants(source,name):
                    try:ok=not C.equal(C.extract(mut,name)[0],other)
                    except ValueError:ok=True
                    assert ok,(v,name,side,label)
                    count+=1
            ws=C.whitespace_variant(spec,name)
            assert C.equal(a,C.extract(ws,name)[0])
            records.append(dict(vlen=v,callee=name,equal=True,mutants_rejected=count,whitespace_control=True))
    Path(out).write_text(json.dumps(records,indent=2)+'\n')
    return dict(passed=True,callee_pairs=len(records),mutants_rejected=sum(x['mutants_rejected']for x in records))
