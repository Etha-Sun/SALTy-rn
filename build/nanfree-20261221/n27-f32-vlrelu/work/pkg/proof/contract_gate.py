#!/usr/bin/env python3
"""Check actual called contracts against pinned providers and reject mutations."""
from pathlib import Path
import argparse
import json
import re

PKG=Path(__file__).resolve().parents[1]
def annotation(text,name):
    m=re.search(r'\b(?:void|size_t)\s+'+re.escape(name)+r'\s*\(',text)
    assert m, 'declaration not found: '+name
    i=text.index('/*@',m.end());j=text.index('*/',i)+2
    return text[i:j]
def declaration(text,name):
    m=re.search(r'\bvoid\s+'+re.escape(name)+r'\s*\(',text)
    assert m
    return text[m.start():text.index('*/',text.index('/*@',m.end()))+2]
def equal(actual,expected):
    if actual!=expected:raise ValueError('contract mismatch')
def calls(text,name):
    m=re.search(r'\b(?:void|int)\s+'+re.escape(name)+r'\s*\(',text);assert m,name
    t=text[m.start():];t=t[t.index('{'):]
    t=re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S)
    return set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',t))-{'if','for','while','sizeof','switch'}
def tokens(text):
    return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S))
def main():
    p=argparse.ArgumentParser();p.add_argument('--run-dir',type=Path,required=True);a=p.parse_args();rd=a.run_dir.resolve()
    result={'intrinsics':[],'kernels':[],'call_closure':{},'mutation_rejections':0}
    for side,ns in [('neon','neon'),('rvv128','rvv'),('rvv256','rvv'),('rvv512','rvv')]:
        unit=(rd/side/'flat/kernel.c').read_text();fn='test_neon' if side=='neon' else 'test_rvv'
        canonical=(PKG/'contracts/neon/neon_contracts.h' if ns=='neon' else PKG/f'contracts/rvv/rvv_contracts_vlen{side[3:]}.h').read_text()
        found=calls(unit,fn);result['call_closure'][side]=sorted(found)
        for name in sorted(found):
            if name=='qcp_assert':
                assert tokens(annotation(unit,name))==tokens('/*@ Require c != 0 && emp Ensure emp */')
                continue
            got=annotation(unit,name);expected=annotation(canonical,name);equal(got,expected)
            mutant=got.replace('Require','Require false &&',1)
            assert mutant!=got
            try:equal(mutant,expected)
            except ValueError:result['mutation_rejections']+=1
            else:raise AssertionError('mutation accepted: '+name)
            result['intrinsics'].append({'unit':side,'name':name,'verbatim_equal':True,'mutation_rejected':True})
    neon=(rd/'neon/flat/kernel.c').read_text()
    for v in [128,256,512]:
        rvv=(rd/f'rvv{v}/flat/kernel.c').read_text();spec=(rd/f'spec{v}/flat/kernel.c').read_text()
        assert calls(spec,'equivalent')=={'test_neon','test_rvv','compare_outputs'}
        # the comparator is a function with a verified C body in the same unit: it must be defined (not only declared) there
        assert re.search(r'\bint\s+compare_outputs\s*\([^)]*\)\s*/\*@.*?\*/\s*\{',spec,re.S),'compare_outputs body missing'
        assert 'return compare_outputs(out_neon, out_rvv, batch / 4);' in re.sub(r'\s+',' ',spec)
        for name,body in [('test_neon',neon),('test_rvv',rvv)]:
            equal(tokens(declaration(spec,name)),tokens(declaration(body,name)))
            actual=annotation(spec,name);expected=annotation(body,name);equal(actual,expected)
            try:equal(actual.replace('Require','Require false &&',1),expected)
            except ValueError:result['mutation_rejections']+=1
            else:raise AssertionError('callee mutation accepted')
            result['kernels'].append({'vlen':v,'callee':name,'verbatim_equal':True,'mutation_rejected':True})
    result['passed']=True
    (rd/'contract-equality.json').write_text(json.dumps(result,indent=2)+'\n')
    print('called intrinsic contracts and kernel contracts match; mutations rejected')
if __name__=='__main__':main()
