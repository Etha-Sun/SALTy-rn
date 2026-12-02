#!/usr/bin/env python3
"""Inventory actual source-unit calls; missing body proofs remain explicit."""
from pathlib import Path
import hashlib, json, re
import audit_contracts

PKG = Path(__file__).resolve().parents[1]
CONTROL = {'if', 'for', 'while', 'switch', 'sizeof', '_Alignof'}

def body(text, name):
    text = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
    matches = list(re.finditer(r'\b(?:void|int|uint32_t)\s+'+re.escape(name)+r'\s*\([^;{}]*\)\s*\{', text))
    assert len(matches) == 1, (name, 'body count', len(matches))
    start = matches[0].end()
    depth = 1
    for index in range(start, len(text)):
        depth += (text[index] == '{') - (text[index] == '}')
        if depth == 0:
            return text[start:index]
    raise AssertionError('unterminated body: '+name)

def classify(text, name, headers, source_functions):
    names = sorted(set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', body(text, name))) - CONTROL)
    records, unknown = [], []
    for callee in names:
        providers = [p for p in headers if audit_contracts.declarations(p.read_text(), callee)]
        if providers:
            records.append(dict(callee=callee, kind='reviewed-library',
                                providers=[str(p.relative_to(audit_contracts.LIB)) for p in providers]))
        elif callee in source_functions:
            records.append(dict(callee=callee, kind='source-body', proof_status=source_functions[callee]))
        else:
            unknown.append(callee)
    return records, unknown

def run(a_unit, b_root, spec_root, out, proof_root=None):
    records = []
    registry = {'test_neon': 'not linked', 'test_rvv': 'UNPROVED', 'pw_read_output': 'not linked'}
    linked = []
    if proof_root is not None:
        proof_root = Path(proof_root)
        a = proof_root/'source-neon'
        c = proof_root/'source-comparator'
        sa = json.loads((a/'status.json').read_text())
        sc = json.loads((c/'status.json').read_text())
        assert sa['neon_source_VC_Correct'] and sa['compiled_fields'] == 228 and sa['strategies_checked'] == 18
        assert sc['comparator_VC_Correct'] and len(sc['profiles']) == 3
        command = json.loads((a/'qcp.command.json').read_text())['argv']
        actual = Path(next(x.split('=', 1)[1] for x in command if x.startswith('--input-file=')))
        assert actual.read_bytes() == Path(a_unit).read_bytes()
        linked.append(dict(function='test_neon', checked_source_sha256=hashlib.sha256(actual.read_bytes()).hexdigest()))
        for v in (128, 256, 512):
            actual = c/f'C17Spec{v}/spec.c'
            assert actual.read_bytes() == (Path(spec_root)/f'v{v}/spec.c').read_bytes()
            goal = (c/f'C17Spec{v}/spec_goal.v').read_text()
            assert len(re.findall(r'^Axiom proof_of_pw_read_output_\w+\s*:', goal, re.M)) == 2
            linked.append(dict(function='pw_read_output', vlen=v,
                               checked_source_sha256=hashlib.sha256(actual.read_bytes()).hexdigest()))
        rb=proof_root/'source-rvv'
        sb=json.loads((rb/'status.json').read_text())
        assert sb['rvv_source_VC_Correct'] and len(sb['profiles'])==3
        for v in (128,256,512):
            actual=rb/f'qcp-full/v{v}/kernel.c'
            assert actual.read_bytes()==(Path(b_root)/f'v{v}/kernel.c').read_bytes()
            assert any(p['vlen']==v and p['compiled_fields']==265 and p['VC_Correct'] for p in sb['profiles'])
            linked.append(dict(function='test_rvv',vlen=v,checked_source_sha256=hashlib.sha256(actual.read_bytes()).hexdigest()))
        registry['test_rvv']='checked source VC_Correct, exact input bytes linked'
        registry.update(test_neon='checked source VC_Correct, exact input bytes linked',
                        pw_read_output='both body VCs checked within comparator VC_Correct, exact input bytes linked')
    for v in (128, 256, 512):
        headers = [audit_contracts.LIB/'neon/neon_contracts.h', audit_contracts.LIB/f'rvv/rvv_contracts_vlen{v}.h',audit_contracts.LIB/f'rvv/rvv_sparse_contracts_vlen{v}.h']
        units = [('A', Path(a_unit), 'test_neon'),
                 ('B_fixed', Path(b_root)/f'v{v}/kernel.c', 'test_rvv'),
                 ('observer', Path(spec_root)/f'v{v}/spec.c', 'pw_read_output'),
                 ('comparator', Path(spec_root)/f'v{v}/spec.c', 'test_equivalence')]
        for side, path, name in units:
            text = path.read_text()
            calls, unknown = classify(text, name, headers, registry)
            assert not unknown, (side, v, unknown)
            # Reject an unclassified helper inserted into this same function.
            clean = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
            mutant = clean.replace(body(clean, name), body(clean, name)+'\n c17_unknown_helper();\n', 1)
            _, rejected = classify(mutant, name, headers, {})
            assert 'c17_unknown_helper' in rejected
            records.append(dict(side=side, vlen=v, function=name, calls=calls,
                                source_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    result = dict(partial=not bool(linked), whole_kernel_proved=bool(linked), full_call_closure=bool(linked),
                  mutation_rejections=len(records), records=records,
                  checked_source_links=linked,
                  unresolved=[] if linked else ['link all checked source proofs'],
                  limits='Syntactic call inventory for these direct-call units; declaration identity is audited separately.')
    Path(out).write_text(json.dumps(result, indent=2)+'\n')
    return result

if __name__ == '__main__':
    import sys
    result = run(*sys.argv[1:])
    print('inventoried', len(result['records']), 'units; full_call_closure=false')
    raise SystemExit(3)
